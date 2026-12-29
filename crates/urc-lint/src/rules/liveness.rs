//! Variables and assignments that nothing reads. Follows rustc's `rustc_mir_transform::liveness`, but goes
//! backwards over the tree of a body.

use crate::cx::BodyCx;
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{self, Role, SpanExt};
use urc_hir::*;
use urc_span::{FxHashMap, FxHashSet};
use urc_ty::TyKind as Kind;
use urc_ty::typeck::{Adjust, CaptureKind};

pub fn check(cx: &BodyCx<'_>, dead: &FxHashSet<ExprId>) {
    let is_wanted = cx.wants(UNUSED_VARIABLES) || cx.wants(UNUSED_ASSIGNMENTS);
    if !is_wanted
        || cx.body.locals.is_empty()
        || !matches!(
            cx.body.kind,
            BodyKind::Fn | BodyKind::Const | BodyKind::Static | BodyKind::AnonConst
        )
    {
        return;
    }
    let is_strange = |e: &Expr| match &e.kind {
        ExprKind::Err => true,
        ExprKind::InlineAsm(asm) => asm.diverges(),
        _ => false,
    };
    if cx.body.exprs.iter().any(is_strange) {
        return;
    }
    let uses = Uses::new(cx, dead);
    variables(cx, &uses);
    if cx.wants(UNUSED_ASSIGNMENTS) {
        assignments(cx, &uses);
    }
}

/// How a variable is mentioned.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Read,
    /// `x = 1`
    Write,
    /// `x += 1`, which reads it for nothing else.
    Update,
    /// `x.a = 1`
    WriteIn,
}

fn use_of(cx: &BodyCx<'_>, e: ExprId) -> (Use, ExprId) {
    let mut at = e;
    let mut is_whole = true;
    while let Some(parent) = cx.parent(at) {
        if cx.types.adjustments.contains_key(&at) {
            break;
        }
        match (cx.kind(parent), cx.role(at)) {
            (ExprKind::Field(..), _) if !matches!(cx.ty(at).kind(), Kind::Adt(def, _) if cx.tcx.adt_def(*def).is_union()) =>
            {
                at = parent;
                is_whole = false;
            }
            (ExprKind::Assign(..), Role::Left) if is_whole => return (Use::Write, parent),
            (ExprKind::Assign(..), Role::Left) => return (Use::WriteIn, parent),
            (ExprKind::AssignOp(..), Role::Left) if !cx.types.overloaded.contains_key(&parent) => {
                return (if is_whole { Use::Update } else { Use::WriteIn }, parent);
            }
            _ => break,
        }
    }
    (Use::Read, e)
}

struct Uses {
    of: FxHashMap<ExprId, (LocalId, Use)>,
    read: FxHashSet<LocalId>,
    written: FxHashSet<LocalId>,
    /// Those that change in ways that aren't followed.
    unclear: FxHashSet<LocalId>,
    places: FxHashMap<LocalId, Vec<PatId>>,
}

impl Uses {
    fn new(cx: &BodyCx<'_>, dead: &FxHashSet<ExprId>) -> Uses {
        let mut uses = Uses {
            of: FxHashMap::default(),
            read: FxHashSet::default(),
            written: FxHashSet::default(),
            unclear: FxHashSet::default(),
            places: FxHashMap::default(),
        };
        let has_pointers = cx
            .types
            .expr_tys
            .iter()
            .any(|ty| matches!(ty.kind(), Kind::RawPtr(..)));
        for index in 0..cx.body.exprs.len() {
            let e = ExprId(index as u32);
            let Some(local) = cx.local(e) else { continue };
            let (kind, at) = use_of(cx, e);
            uses.of.insert(e, (local, kind));
            match kind {
                Use::Read if dead.contains(&e) => {
                    // It's no mistake in the variable that it isn't used yet.
                    uses.unclear.insert(local);
                    let init = cx
                        .let_with(cx.body.local(local).pat)
                        .and_then(|(init, _)| init);
                    if init.is_some_and(|init| cx.ty(init).is_never()) {
                        uses.read.insert(local);
                    }
                    false
                }
                Use::Read => uses.read.insert(local),
                _ => uses.written.insert(local),
            };
            let steps = cx.types.adjustments.get(&at).into_iter().flatten();
            let is_lent = steps
                .into_iter()
                .any(|step| matches!(step.kind, Adjust::Borrow(_) | Adjust::RawBorrow(_)))
                || cx.parent(e).is_some_and(|parent| {
                    matches!(cx.kind(parent), ExprKind::AddrOf(..) | ExprKind::Field(..))
                });
            if has_pointers && is_lent {
                uses.unclear.insert(local);
            }
        }
        for closure in cx.types.closures.iter().flatten() {
            for upvar in &closure.upvars {
                if upvar.kind == CaptureKind::ByRef(Mutability::Mut)
                    || uses.written.contains(&upvar.local)
                    || has_pointers
                {
                    uses.unclear.insert(upvar.local);
                }
            }
            uses.unclear.extend(
                closure
                    .mentioned
                    .iter()
                    .filter(|local| uses.written.contains(*local)),
            );
        }
        // What unreachable code binds isn't looked at.
        for &e in dead {
            match cx.kind(e) {
                ExprKind::Match { arms, .. } => arms
                    .iter()
                    .for_each(|arm| uses.read.extend(cx.bindings(arm.pat))),
                ExprKind::Let { pat, .. } => uses.read.extend(cx.bindings(*pat)),
                _ if cx.role(e) == Role::Init => {
                    uses.read.extend(
                        cx.let_of(e)
                            .into_iter()
                            .flat_map(|(pat, _)| cx.bindings(pat)),
                    );
                }
                _ => {}
            }
        }
        for index in 0..cx.body.pats.len() {
            let pat = PatId(index as u32);
            if let PatKind::Binding { local, .. } = cx.pat(pat) {
                uses.places.entry(*local).or_default().push(pat);
            }
        }
        uses
    }
}

fn is_named(name: &str) -> bool {
    !name.starts_with('_') && name != "self" && !name.is_empty()
}

fn variables(cx: &BodyCx<'_>, uses: &Uses) {
    for (index, local) in cx.body.locals.iter().enumerate() {
        let id = LocalId(index as u32);
        let name = local.name.as_str();
        if uses.read.contains(&id) || !is_named(name) {
            continue;
        }
        let Some(places) = uses.places.get(&id) else {
            continue;
        };
        // Of desugared code.
        if cx.snippet(local.name.span).trim_start_matches("r#") != name.trim_start_matches("r#") {
            continue;
        }
        if uses.written.contains(&id) {
            // It may be there for what happens when it's dropped.
            if cx.needs_drop(cx.types.local_tys[index])
                && uses
                    .of
                    .values()
                    .all(|&(local, kind)| local != id || kind != Use::Write)
            {
                continue;
            }
            let message = format!("variable `{name}` is assigned to, but never used");
            let finding = Finding::new(UNUSED_VARIABLES, local.name.span, message);
            cx.lint_pat(
                places[0],
                finding.note(format!("consider using `_{name}` instead")),
            );
            continue;
        }
        let mut finding = Finding::new(
            UNUSED_VARIABLES,
            local.name.span,
            format!("unused variable: `{name}`"),
        );
        let mut edits = Vec::new();
        let mut is_short = false;
        for (at, &pat) in places.iter().enumerate() {
            let span = cx.pat_span(pat);
            if at > 0 {
                finding = finding.also(span, "");
            }
            // The name is the end of `ref mut name`.
            let name_span = match cx.pat(pat) {
                PatKind::Binding { sub: None, .. } => {
                    span.with_lo(span.hi.saturating_sub(name.len() as u32))
                }
                _ => local.name.span,
            };
            if is_field(cx, pat) {
                is_short = true;
                edits.push((span, format!("{name}: _")));
            } else {
                edits.push((name_span, format!("_{name}")));
            }
        }
        if !local.name.span.from_expansion() {
            let help = match is_short {
                true => "try ignoring the field",
                false => "if this is intentional, prefix it with an underscore",
            };
            // The value may be missing by mistake.
            finding = finding.suggest_all(help, edits, Applicability::Maybe);
        }
        cx.lint_pat(places[0], finding);
    }
}

fn has_or(cx: &BodyCx<'_>, pat: PatId) -> bool {
    matches!(cx.pat(pat), PatKind::Or(_))
        || cx
            .body
            .pat_children(pat)
            .into_iter()
            .any(|pat| has_or(cx, pat))
}

/// Whether it's the `x` of `S { x }`.
fn is_field(cx: &BodyCx<'_>, pat: PatId) -> bool {
    cx.body.pats.iter().any(|around| match &around.kind {
        PatKind::Struct { fields, .. } => (fields.iter())
            .any(|field| field.pat == pat && cx.pat_span(pat).hi == field.name.span.hi),
        _ => false,
    })
}

// -------------------------------------------------------------------------------------------
// What is live where

#[derive(Clone, PartialEq, Eq)]
struct Set(Vec<u64>);

impl Set {
    fn new(len: usize) -> Set {
        Set(vec![0; len.div_ceil(64)])
    }

    fn clear(&mut self) {
        self.0.fill(0);
    }

    fn insert(&mut self, local: LocalId) {
        self.0[local.index() / 64] |= 1 << (local.index() % 64);
    }

    fn remove(&mut self, local: LocalId) {
        self.0[local.index() / 64] &= !(1 << (local.index() % 64));
    }

    fn contains(&self, local: LocalId) -> bool {
        self.0[local.index() / 64] >> (local.index() % 64) & 1 == 1
    }

    fn add(&mut self, other: &Set) {
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a |= b);
    }
}

fn assignments(cx: &BodyCx<'_>, uses: &Uses) {
    let is_followed = |local: &LocalId| {
        !uses.unclear.contains(local) && is_named(cx.body.local(*local).name.as_str())
    };
    if !uses.written.iter().any(is_followed) {
        return;
    }
    let empty = Set::new(cx.body.locals.len());
    let mut flow = Flow {
        cx,
        uses,
        live: empty.clone(),
        after: FxHashMap::default(),
        heads: FxHashMap::default(),
        is_final: true,
        found: Vec::new(),
        empty,
    };
    flow.expr(cx.body.value);
    for &param in &cx.body.params {
        flow.pattern(param, "passed to");
    }
    for (finding, at) in flow.found {
        match at {
            At::Expr(e) => cx.lint(e, finding),
            At::Pat(pat) => cx.lint_pat(pat, finding),
        }
    }
}

enum At {
    Expr(ExprId),
    Pat(PatId),
}

struct Flow<'a> {
    cx: &'a BodyCx<'a>,
    uses: &'a Uses,
    live: Set,
    /// What's live after the loops and labelled blocks around.
    after: FxHashMap<LoopId, Set>,
    /// What's live at the start of loops, as far as it's known.
    heads: FxHashMap<LoopId, Set>,
    /// Whether what's live is known: loops are gone over until it is.
    is_final: bool,
    found: Vec<(Finding, At)>,
    empty: Set,
}

impl Flow<'_> {
    fn is_dead(&self, local: LocalId) -> bool {
        self.is_final
            && !self.live.contains(local)
            && !self.uses.unclear.contains(&local)
            && is_named(self.cx.body.local(local).name.as_str())
    }

    fn report(&mut self, local: LocalId, how: &str, at: At) {
        let name = self.cx.body.local(local).name;
        let span = match at {
            At::Expr(e) => self.cx.span(e),
            At::Pat(_) => name.span,
        };
        let message = format!("value {how} `{}` is never read", name.as_str());
        let finding = Finding::new(UNUSED_ASSIGNMENTS, span, message);
        self.found.push((
            finding.help("maybe it is overwritten before being read?"),
            at,
        ));
    }

    /// What a pattern binds isn't live before it.
    fn pattern(&mut self, pat: PatId, how: &str) {
        let body = self.cx.body;
        tree::pattern_exprs(body, pat, &mut |e| self.expr(e));
        self.bind(pat, how);
    }

    fn bind(&mut self, pat: PatId, how: &str) {
        for child in self.cx.body.pat_children(pat) {
            self.bind(child, how);
        }
        if let PatKind::Binding { local, .. } = self.cx.pat(pat) {
            // Of the places of an or-pattern, one is enough.
            let is_first = self.uses.places[local][0] == pat;
            if is_first
                && !how.is_empty()
                && self.uses.read.contains(local)
                && self.uses.written.contains(local)
                && self.is_dead(*local)
            {
                self.report(*local, how, At::Pat(pat));
            }
        }
        if let PatKind::Binding { local, .. } = self.cx.pat(pat)
            && self.uses.places[local][0] == pat
        {
            self.live.remove(*local);
        }
    }

    fn block(&mut self, block: &Block) {
        if let Some(tail) = block.tail {
            self.expr(tail);
        }
        for stmt in block.stmts.iter().rev() {
            match &stmt.kind {
                StmtKind::Expr(e) => self.expr(*e),
                StmtKind::Let { pat, init, els, .. } => {
                    self.pattern(*pat, if init.is_some() { "assigned to" } else { "" });
                    if let Some(els) = els {
                        let bound = std::mem::replace(&mut self.live, self.empty.clone());
                        self.block(els);
                        self.live.add(&bound);
                    }
                    if let Some(init) = init {
                        self.expr(*init);
                    }
                }
            }
        }
    }

    /// Goes over a condition, with what's live if it holds, and leaves what's live before it.
    fn condition(&mut self, e: ExprId, holds: Set, fails: &Set) {
        match self.cx.kind(e) {
            ExprKind::Binary(BinOpKind::And, a, b) => {
                self.condition(*b, holds, fails);
                let holds = self.live.clone();
                self.condition(*a, holds, fails);
            }
            ExprKind::Let { pat, init } => {
                self.live = holds;
                self.pattern(*pat, "assigned to");
                self.live.add(fails);
                self.expr(*init);
            }
            _ => {
                self.live = holds;
                self.live.add(fails);
                self.expr(e);
            }
        }
    }

    fn jump(&mut self, target: &Option<LoopId>, is_break: bool) {
        self.live.clear();
        let targets = if is_break { &self.after } else { &self.heads };
        if let Some(set) = target.as_ref().and_then(|target| targets.get(target)) {
            self.live.add(set);
        }
    }

    fn expr(&mut self, e: ExprId) {
        let cx = self.cx;
        match cx.kind(e) {
            ExprKind::Path(_) => {
                if let Some(&(local, Use::Read)) = self.uses.of.get(&e) {
                    self.live.insert(local);
                }
            }
            ExprKind::Block(block, label) => {
                if let Some(label) = label {
                    self.after.insert(*label, self.live.clone());
                }
                self.block(block);
            }
            ExprKind::Loop { body, id, .. } => {
                self.after.insert(*id, self.live.clone());
                let was_final = std::mem::replace(&mut self.is_final, false);
                loop {
                    let head = self
                        .heads
                        .entry(*id)
                        .or_insert_with(|| self.empty.clone())
                        .clone();
                    self.live = head.clone();
                    self.block(body);
                    self.live.add(&head);
                    if self.live == head {
                        break;
                    }
                    self.heads.insert(*id, self.live.clone());
                }
                self.is_final = was_final;
                if was_final {
                    self.live = self.heads[id].clone();
                    self.block(body);
                }
            }
            ExprKind::If { cond, then, els } => {
                let after = self.live.clone();
                self.expr(*then);
                let holds = std::mem::replace(&mut self.live, after);
                if let Some(els) = els {
                    self.expr(*els);
                }
                let fails = self.live.clone();
                self.condition(*cond, holds, &fails);
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                let after = self.live.clone();
                let mut next = self.empty.clone();
                for arm in arms.iter().rev() {
                    self.live = after.clone();
                    self.expr(arm.body);
                    if let Some(guard) = arm.guard {
                        let holds = self.live.clone();
                        // It's tried again for the next pattern.
                        if has_or(cx, arm.pat) {
                            let was_final = std::mem::replace(&mut self.is_final, false);
                            self.condition(guard, holds.clone(), &next);
                            next.add(&self.live);
                            self.is_final = was_final;
                        }
                        self.condition(guard, holds, &next);
                    }
                    self.pattern(arm.pat, "assigned to");
                    self.live.add(&next);
                    next = self.live.clone();
                }
                self.live = next;
                self.expr(*scrutinee);
            }
            ExprKind::Binary(BinOpKind::And | BinOpKind::Or, a, b) => {
                let after = self.live.clone();
                self.expr(*b);
                self.live.add(&after);
                self.expr(*a);
            }
            ExprKind::Break { target, value } => {
                self.jump(target, true);
                value.iter().for_each(|&value| self.expr(value));
            }
            ExprKind::Continue { target } => self.jump(target, false),
            ExprKind::Return(value) => {
                self.live.clear();
                value.iter().for_each(|&value| self.expr(value));
            }
            ExprKind::Become(value) => {
                self.live.clear();
                self.expr(*value);
            }
            ExprKind::Assign(place, value) => self.assign(e, *place, *value),
            ExprKind::AssignOp(_, place, value) if !cx.types.overloaded.contains_key(&e) => {
                self.assign(e, *place, *value)
            }
            ExprKind::Closure(id) => self.closure(*id),
            _ => {
                if cx.ty(e).is_never() {
                    self.live.clear();
                }
                let mut inside = Vec::new();
                tree::children(cx.body, e, &mut |child, _| inside.push(child));
                inside.into_iter().rev().for_each(|child| self.expr(child));
            }
        }
    }

    fn assign(&mut self, e: ExprId, place: ExprId, value: ExprId) {
        let mut base = place;
        while let ExprKind::Field(inner, _) = self.cx.kind(base) {
            base = *inner;
        }
        match self.uses.of.get(&base) {
            Some(&(local, kind)) if kind != Use::Read => {
                let is_guard = kind == Use::WriteIn
                    && self.cx.needs_drop(self.cx.types.local_tys[local.index()]);
                if self.is_dead(local) && !is_guard {
                    self.report(local, "assigned to", At::Expr(e));
                }
                if kind == Use::Write {
                    self.live.remove(local);
                }
            }
            _ => self.expr(place),
        }
        self.expr(value);
    }

    fn closure(&mut self, id: ClosureId) {
        let closure = &self.cx.body.closures[id.index()];
        // It runs at some other time; loops around it don't matter.
        let live = std::mem::replace(&mut self.live, self.empty.clone());
        self.expr(closure.body);
        for &(param, _) in &closure.params {
            self.pattern(param, "passed to");
        }
        // What it reads of what's around it.
        self.live.add(&live);
        if let Some(Some(result)) = self.cx.types.closures.get(id.index()) {
            result
                .mentioned
                .iter()
                .for_each(|&local| self.live.insert(local));
            result
                .upvars
                .iter()
                .for_each(|upvar| self.live.insert(upvar.local));
        }
    }
}
