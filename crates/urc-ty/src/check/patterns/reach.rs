//! The patterns that match nothing, because those before them have it all. Only the linter wants to
//! know.

use super::*;

/// What has to hold for none of the rows to be reached by what a pattern takes.
type Patterns<'p> = Vec<&'p Pattern>;

/// Arms and alternatives that no value gets to.
pub fn unreachable(tcx: &TyCtxt<'_>, id: BodyId) -> Vec<PatId> {
    let results = tcx.typeck(id);
    if results.tainted_by_errors {
        return Vec::new();
    }
    let body = tcx.hir.body(id);
    let checker = Checker::new(tcx, body, &results);
    let mut found = Vec::new();
    for expr in &body.exprs {
        match &expr.kind {
            ExprKind::Match {
                scrutinee,
                arms,
                source: MatchSource::Normal,
            } => {
                checker.unreachable_arms(*scrutinee, arms, &mut found);
            }
            ExprKind::Let { pat, .. } => checker.unreachable_parts(&[], *pat, &mut found),
            ExprKind::Block(block, _) | ExprKind::Loop { body: block, .. } => {
                for stmt in &block.stmts {
                    if let hir::StmtKind::Let { pat, .. } = &stmt.kind {
                        checker.unreachable_parts(&[], *pat, &mut found);
                    }
                }
            }
            _ => {}
        }
    }
    found
}

impl<'a> Checker<'a, '_> {
    fn unreachable_arms(&self, scrutinee: ExprId, arms: &[hir::Arm], found: &mut Vec<PatId>) {
        let column = Column {
            ty: self.normalize(self.results.expr_ty_adjusted(scrutinee)),
            valid: self.is_valid(scrutinee),
            top: true,
        };
        let mut rows: Vec<(Pattern, bool)> = Vec::new();
        for arm in arms {
            let pattern = self.lower(arm.pat);
            if self.unknown.replace(false) || self.has_opaque(arm.pat) {
                return;
            }
            if self.is_covered(&rows, &pattern, column) {
                found.push(arm.pat);
            } else {
                self.unreachable_in(&rows, arm.pat, arm.guard.is_some(), column, found);
            }
            rows.push((pattern, arm.guard.is_some()));
        }
    }

    /// Whether constants are in it of which the value isn't known.
    fn has_opaque(&self, pat: PatId) -> bool {
        self.results.pat_consts.contains_key(&pat) && self.lower_unadjusted(pat).ctor == Ctor::Wild
            || self
                .body
                .pat_children(pat)
                .into_iter()
                .any(|pat| self.has_opaque(pat))
    }

    fn unreachable_parts(&self, rows: &[(Pattern, bool)], pat: PatId, found: &mut Vec<PatId>) {
        let ty = self.normalize(self.matched_ty(pat));
        if !self.has_opaque(pat) {
            self.unreachable_in(
                rows,
                pat,
                false,
                Column {
                    ty,
                    valid: true,
                    top: true,
                },
                found,
            );
        }
    }

    /// The alternatives inside of a pattern.
    fn unreachable_in(
        &self,
        rows: &[(Pattern, bool)],
        pat: PatId,
        guarded: bool,
        column: Column,
        found: &mut Vec<PatId>,
    ) {
        let mut left = vec![pat];
        while let Some(at) = left.pop() {
            let PatKind::Or(alts) = &self.body.pat(at).kind else {
                left.extend(self.body.pat_children(at));
                continue;
            };
            // Each is compared to all before it.
            if alts.len() > 64 {
                continue;
            }
            for (index, &alt) in alts.iter().enumerate() {
                self.only.borrow_mut().insert(at, 0..index);
                let before = (index > 0).then(|| self.lower(pat));
                self.only.borrow_mut().insert(at, index..index + 1);
                let pattern = self.lower(pat);
                self.only.borrow_mut().remove(&at);
                if self.unknown.replace(false) {
                    return;
                }
                let rows: Vec<(Pattern, bool)> = rows
                    .iter()
                    .cloned()
                    .chain(before.map(|before| (before, guarded)))
                    .collect();
                if self.is_covered(&rows, &pattern, column) {
                    found.push(alt);
                } else {
                    left.push(alt);
                }
            }
        }
    }

    fn is_covered(&self, rows: &[(Pattern, bool)], pattern: &Pattern, column: Column) -> bool {
        if column.ty.has_errors() || column.ty.has_infer() {
            return false;
        }
        self.fuel.set(FUEL / 16);
        let rows = (rows.iter())
            .filter(|(_, guarded)| !guarded)
            .map(|(pattern, _)| vec![pattern])
            .collect();
        let is_useful = self.is_useful(rows, vec![pattern], &mut vec![column]);
        !self.unknown.replace(false) && !is_useful
    }

    fn is_useful<'p>(
        &self,
        rows: Vec<Patterns<'p>>,
        wanted: Patterns<'p>,
        columns: &mut Vec<Column>,
    ) -> bool {
        let Some(&column) = columns.last() else {
            return rows.is_empty();
        };
        let cost = rows.len() as u64 + 1;
        if self.fuel.get() < cost || self.unknown.get() {
            self.unknown.set(true);
            return true;
        }
        self.fuel.set(self.fuel.get() - cost);
        let head = |row: &Patterns<'p>| row[row.len() - 1];
        let mut expanded = Vec::with_capacity(rows.len());
        rows.into_iter()
            .for_each(|row| alternatives(row, &mut expanded));
        let rows = expanded;
        if head(&wanted).ctor == Ctor::Or {
            let mut each = Vec::new();
            alternatives(wanted, &mut each);
            return (each.into_iter()).any(|wanted| self.is_useful(rows.clone(), wanted, columns));
        }
        columns.pop();
        let known = rows.iter().chain([&wanted]).find_map(|row| head(row).ty);
        let ty = match known {
            Some(known) if matches!(column.ty.kind(), TyKind::Alias(..) | TyKind::Param(..)) => {
                self.normalize(known)
            }
            _ => self.normalize(column.ty),
        };
        let heads: Vec<Ctor> = rows
            .iter()
            .chain([&wanted])
            .map(|row| head(row).ctor)
            .collect();
        let split = self.split(ty, column, heads.iter().copied());
        let depth = columns.len();
        let mut is_useful = false;
        for ctor in split.present {
            // Which one it is isn't known, so two needn't be the same.
            if ctor == Ctor::Opaque {
                continue;
            }
            let fields = self.field_types(ctor, ty);
            let count = fields.len();
            let Some(wanted) = self.specialize(&wanted, ctor, count) else {
                continue;
            };
            let valid = column.valid && !matches!(ty.kind(), TyKind::Ref(..));
            columns.extend(fields.into_iter().rev().map(|ty| Column {
                ty,
                valid,
                top: false,
            }));
            let rows = rows
                .iter()
                .filter_map(|row| self.specialize(row, ctor, count))
                .collect();
            is_useful = self.is_useful(rows, wanted, columns);
            columns.truncate(depth);
            if is_useful || self.unknown.get() {
                break;
            }
        }
        if !is_useful
            && ((split.unlisted || split.has_empty) && head(&wanted).ctor == Ctor::Wild
                || head(&wanted).ctor == Ctor::Opaque)
        {
            let rest = |row: &Patterns<'p>| row[..row.len() - 1].to_vec();
            let rows = rows
                .iter()
                .filter(|row| head(row).ctor == Ctor::Wild)
                .map(rest)
                .collect();
            is_useful = self.is_useful(rows, rest(&wanted), columns);
        }
        columns.push(column);
        is_useful
    }

    /// The alternatives of an or-pattern that are looked at now.
    pub(super) fn kept<'x>(&self, pat: PatId, alts: &'x [PatId]) -> &'x [PatId] {
        match self.only.borrow().get(&pat) {
            Some(range) => &alts[range.clone()],
            None => alts,
        }
    }
}

fn alternatives<'p>(row: Patterns<'p>, out: &mut Vec<Patterns<'p>>) {
    let last = row[row.len() - 1];
    if last.ctor != Ctor::Or {
        return out.push(row);
    }
    for alt in &last.fields {
        let mut row = row.clone();
        *row.last_mut().unwrap() = alt;
        alternatives(row, out);
    }
}
