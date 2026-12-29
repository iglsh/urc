//! What `a @ pattern` gets wrong: two variables that both take the same value, or one that
//! borrows what the other takes or changes.

use super::Checker;
use crate::mir::StatementKind;
use urc_hir::{BindingMode, LocalId, PatId, PatKind};
use urc_span::{Diag, FxHashSet, Span};

/// How a variable gets at a value.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Taken {
    Copied,
    Moved,
    Borrowed { mutable: bool },
}

impl Checker<'_, '_> {
    pub(super) fn check_patterns(&mut self) {
        let tr = self.tcx.typeck(self.id);
        let mut assigned = None;
        for index in 0..self.hir.pats.len() {
            let pat = PatId(index as u32);
            let PatKind::Binding {
                sub: Some(sub),
                local,
                ..
            } = self.hir.pat(pat).kind
            else {
                continue;
            };
            // Those of closures, and in code that can't be reached, aren't.
            if !assigned
                .get_or_insert_with(|| self.assigned())
                .contains(&local)
            {
                continue;
            }
            let taken = |pat: PatId| match tr.binding_modes.get(&pat) {
                Some(&BindingMode::Ref { mutable }) => Taken::Borrowed { mutable },
                _ if self.moves(tr.pat_ty(pat)) => Taken::Moved,
                _ => Taken::Copied,
            };
            let whole = taken(pat);
            if whole == Taken::Copied {
                continue;
            }
            let mut inner = Vec::new();
            let mut stack = vec![sub];
            while let Some(pat) = stack.pop() {
                let children = self.hir.pat_children(pat);
                stack.extend(children.into_iter().rev());
                if let PatKind::Binding { .. } = self.hir.pat(pat).kind {
                    inner.push((pat, taken(pat)));
                }
            }
            let span = self.name_span(pat);
            let found = inner.into_iter().find_map(|(part, taken)| {
                conflict(whole, taken, part == sub).map(|diag| (diag, part))
            });
            if let Some(((code, message), part)) = found {
                let diag = Diag::error(message)
                    .code(code)
                    .span(span, "the value gets to this variable")
                    .label(self.name_span(part), "and to this one");
                self.diags.push(diag);
            }
        }
    }

    /// The variables that get a value somewhere in what can be reached of this body.
    fn assigned(&self) -> FxHashSet<LocalId> {
        let mut assigned = FxHashSet::default();
        for &block in &self.order {
            let count = self.flow[block].as_ref().map_or(0, |flow| flow.statements);
            for statement in &self.c.body.blocks[block].stmts[..count] {
                if let StatementKind::Assign(place, _) = &statement.kind {
                    let variable = self.c.variables.get(place.local.index());
                    assigned.extend(variable.copied().flatten());
                }
            }
        }
        assigned
    }

    fn name_span(&self, pat: PatId) -> Span {
        match self.hir.pat(pat).kind {
            PatKind::Binding { local, .. } => self.hir.local(local).name.span,
            _ => self.hir.pat(pat).span,
        }
    }
}

/// What's wrong if the variable for the whole value gets it like `whole`, and one for the same
/// or a part of it like `part`.
fn conflict(whole: Taken, part: Taken, same: bool) -> Option<(&'static str, &'static str)> {
    use Taken::{Borrowed, Copied, Moved};
    Some(match (whole, part) {
        (Copied, _) | (_, Copied) => return None,
        (Moved, Moved) if same => ("E0382", "use of moved value"),
        (Moved, Moved) => ("E0382", "use of partially moved value"),
        (Moved, Borrowed { .. }) => ("E0382", "borrow of moved value"),
        (Borrowed { .. }, Moved) => ("E0505", "cannot move out of value because it is borrowed"),
        (Borrowed { mutable: false }, Borrowed { mutable: false }) => return None,
        (Borrowed { mutable: true }, Borrowed { mutable: true }) => (
            "E0499",
            "cannot borrow value as mutable more than once at a time",
        ),
        (Borrowed { mutable: true }, _) => (
            "E0502",
            "cannot borrow value as mutable because it is also borrowed as immutable",
        ),
        (Borrowed { mutable: false }, _) => (
            "E0502",
            "cannot borrow value as immutable because it is also borrowed as mutable",
        ),
    })
}
