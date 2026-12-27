//! Whether patterns bind their variables once, and the same ones in all alternatives.

use super::LowerCtx;
use crate::hir::*;
use urc_span::Diag;

/// The variables a pattern binds, each with the pattern that does.
type Bindings = Vec<(LocalId, PatId)>;

impl LowerCtx<'_, '_> {
    /// Reports what's wrong with the bindings of whole patterns that are bound together, like
    /// the parameters of a function.
    pub(crate) fn check_bindings(&self, pats: &[PatId]) {
        if !self.validate {
            return;
        }
        let locals = &self.body_stack.last().unwrap().locals;
        let mut seen = Vec::new();
        for &pat in pats {
            let known = seen.len();
            for (local, pat) in self.bindings(pat) {
                let name = locals[local.index()].name;
                let key = (name.name, name.span.ctxt.normalize_to_macro_rules());
                if seen[..known].contains(&key) {
                    let message = format!(
                        "identifier `{name}` is bound more than once in this parameter list"
                    );
                    let span = self.pat(pat).span;
                    self.emit(
                        Diag::error(message)
                            .code("E0415")
                            .span(span, "used as parameter more than once"),
                    );
                }
                seen.push(key);
            }
        }
    }

    fn pat(&self, pat: PatId) -> &Pat {
        &self.body_stack.last().unwrap().pats[pat.index()]
    }

    fn bindings(&self, id: PatId) -> Bindings {
        let pat = self.pat(id);
        let mut out = Bindings::new();
        if let PatKind::Or(alts) = &pat.kind {
            // One that matches nothing doesn't have to bind anything.
            let alts: Vec<_> = (alts.iter())
                .filter(|&&alt| !self.is_never(alt))
                .map(|&alt| (alt, self.bindings(alt)))
                .collect();
            for (_, found) in &alts {
                for &(local, pat) in found {
                    if !out.iter().any(|(other, _)| *other == local) {
                        out.push((local, pat));
                    }
                }
            }
            for &(local, pat) in &out {
                self.check_alternatives(local, pat, &alts);
            }
            return out;
        }
        if let PatKind::Binding { local, .. } = pat.kind {
            out.push((local, id));
        }
        for child in pat.children() {
            for (local, pat) in self.bindings(child) {
                if out.iter().any(|(other, _)| *other == local) {
                    let name = self.body_stack.last().unwrap().locals[local.index()].name;
                    let message =
                        format!("identifier `{name}` is bound more than once in the same pattern");
                    let span = self.pat(pat).span;
                    self.emit(
                        Diag::error(message)
                            .code("E0416")
                            .span(span, "used in a pattern more than once"),
                    );
                } else {
                    out.push((local, pat));
                }
            }
        }
        out
    }

    fn is_never(&self, id: PatId) -> bool {
        let pat = self.pat(id);
        matches!(pat.kind, PatKind::Never | PatKind::Err)
            || pat.children().into_iter().any(|pat| self.is_never(pat))
    }

    fn check_alternatives(&self, local: LocalId, first: PatId, alts: &[(PatId, Bindings)]) {
        let name = self.body_stack.last().unwrap().locals[local.index()].name;
        let binding = |found: &Bindings| {
            (found.iter())
                .find(|(other, _)| *other == local)
                .map(|&(_, pat)| pat)
        };
        let mode = |pat: PatId| match self.pat(pat).kind {
            PatKind::Binding { mode, .. } => match mode {
                BindingMode::Value { .. } => None,
                BindingMode::Ref { mutable } => Some(mutable),
            },
            _ => None,
        };
        let mut missing: Option<Diag> = None;
        for (alt, found) in alts {
            match binding(found) {
                None => {
                    let span = self.pat(*alt).span;
                    let label = format!("pattern doesn't bind `{name}`");
                    missing = Some(match missing {
                        Some(diag) => diag.label(span, label),
                        None => {
                            Diag::error(format!("variable `{name}` is not bound in all patterns"))
                                .code("E0408")
                                .span(span, label)
                        }
                    });
                }
                Some(pat) if mode(pat) != mode(first) => {
                    let message = format!(
                        "variable `{name}` is bound inconsistently across alternatives separated by `|`"
                    );
                    self.emit(
                        Diag::error(message)
                            .code("E0409")
                            .span(self.pat(pat).span, "bound in different ways"),
                    );
                    return;
                }
                Some(_) => {}
            }
        }
        if let Some(diag) = missing {
            self.emit(diag.label(self.pat(first).span, "variable not in all patterns"));
        }
    }
}
