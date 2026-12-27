//! Whether a program has a `main` that it can start with.

use super::{Env, def_name, eval, type_name};
use crate::TyCtxt;
use crate::traits::Eval;
use crate::ty::*;
use urc_hir::{DefId, ItemKind};
use urc_span::{Diag, Span};

/// `end` is where a `main` that's missing could be.
pub fn check_entry(tcx: &TyCtxt<'_>, entry: Option<DefId>, crate_name: &str, end: Span) {
    let Some(main) = entry else {
        let message = format!("`main` function not found in crate `{crate_name}`");
        let label = "the main function must be defined at the crate level";
        tcx.emit(Diag::error(message).code("E0601").span(end, label));
        return;
    };
    // One of another crate was checked with that.
    let Some(item) = tcx.hir.get_item(main) else {
        return;
    };
    let ItemKind::Fn(f) = &item.kind else {
        return;
    };
    let refuse = |code: &'static str, message: &str, span: Span, label: &str| {
        let message = format!("`main` function {message}");
        tcx.emit(Diag::error(message).code(code).span(span, label));
    };
    let span = item.name_span;
    if !tcx.identity_args(main).is_empty() || !f.generics.lifetimes.is_empty() {
        let label = "`main` cannot have generic parameters";
        return refuse(
            "E0131",
            "is not allowed to have generic parameters",
            span,
            label,
        );
    }
    if !f.generics.predicates.is_empty() {
        let label = "`main` cannot have a `where` clause";
        return refuse(
            "E0646",
            "is not allowed to have a `where` clause",
            span,
            label,
        );
    }
    if f.sig.is_async {
        let label = "`main` function is not allowed to be `async`";
        return refuse("E0752", "is not allowed to be `async`", span, label);
    }
    let sig = tcx.fn_sig(main);
    let wrong = if !sig.inputs().is_empty() {
        Some("incorrect number of function parameters")
    } else if sig.unsafe_ {
        Some("expected safe fn, found unsafe fn")
    } else if sig.abi != Abi::Rust {
        Some("expected \"Rust\" fn")
    } else {
        None
    };
    let output = sig.output();
    if let (Some(termination), Some(written)) = (tcx.lang_item("termination"), &f.sig.output)
        && !output.has_errors()
    {
        let env = Env::of(tcx, main);
        let output = env.normalize(output);
        let goal = TraitRef::new(termination, Args::from_tys(&[output]));
        if eval(tcx, &env.env, Predicate::Trait(goal)) == Eval::Fails {
            let output = type_name(tcx, output);
            let trait_ = def_name(tcx, termination);
            let label = format!("`main` can only return types that implement `{trait_}`");
            let message = format!("`main` has invalid return type `{output}`");
            let diag = Diag::error(message).code("E0277").span(written.span, label);
            tcx.emit(diag.help("consider using `()`, or a `Result`"));
            return;
        }
    }
    if let Some(label) = wrong {
        refuse("E0580", "has wrong type", span, label);
    }
}
