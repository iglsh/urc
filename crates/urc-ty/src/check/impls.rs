//! Whether the items of an impl are those its trait asks for.

use super::{Env, def_name, eval, header_span, pred_name, type_name, unequal};
use crate::TyCtxt;
use crate::traits::{Eval, ParamEnv};
use crate::ty::*;
use urc_hir as hir;
use urc_hir::{DefId, DefKind, ItemKind};
use urc_span::{Diag, Span, Symbol};

fn plural(count: usize) -> &'static str {
    if count == 1 { "" } else { "s" }
}

/// What messages call an associated item.
fn kind_name(tcx: &TyCtxt<'_>, def: DefId) -> &'static str {
    match &tcx.hir.get_item(def).map(|item| &item.kind) {
        Some(ItemKind::Fn(f)) if f.sig.has_self => "method",
        Some(ItemKind::Fn(_)) => "associated function",
        Some(ItemKind::Const { .. }) => "associated constant",
        _ => "associated type",
    }
}

/// Whether a trait has an item for impls that don't.
fn is_provided(item: &hir::Item) -> bool {
    match &item.kind {
        ItemKind::Fn(f) => f.provided || item.attrs.rustc_intrinsic,
        ItemKind::Const { body, .. } => body.is_some(),
        ItemKind::TyAlias { ty, .. } => ty.is_some(),
        _ => true,
    }
}

pub(super) fn check(tcx: &TyCtxt<'_>, imp: DefId, header: &hir::ImplItem) {
    let Some(of_trait) = &header.of_trait else {
        return;
    };
    let hir::Res::Def(DefKind::Trait, trait_) = of_trait.path.res else {
        return;
    };
    let Some(trait_item) = tcx.hir.get_item(trait_) else {
        return;
    };
    let ItemKind::Trait(declared) = &trait_item.kind else {
        return;
    };
    let span = header_span(tcx, imp);
    if !header.negative {
        let diag = match (declared.is_unsafe, header.is_unsafe) {
            (true, false) => Some(
                Diag::error(format!(
                    "the trait `{}` requires an `unsafe impl` declaration",
                    def_name(tcx, trait_)
                ))
                .code("E0200"),
            ),
            (false, true) if !header.generics.may_dangle.is_empty() => None,
            (false, true) => Some(
                Diag::error(format!(
                    "implementing the trait `{}` is not unsafe",
                    def_name(tcx, trait_)
                ))
                .code("E0199"),
            ),
            _ => None,
        };
        if let Some(diag) = diag {
            tcx.emit(diag.span(span, ""));
        }
    } else {
        if let Some(&first) = header.items.first() {
            tcx.emit(
                Diag::error("negative impls cannot have any items")
                    .code("E0749")
                    .span(tcx.hir.span(first), ""),
            );
        }
        return;
    }
    let Some(tr) = tcx.impl_trait_ref(imp) else {
        return;
    };
    if tr.args.flags() & flags::HAS_ERROR != 0 {
        return;
    }
    let is_value = |def: DefId| {
        matches!(
            tcx.hir.def_kind(def),
            DefKind::AssocFn | DefKind::AssocConst
        )
    };
    for &def in &header.items {
        let Some(item) = tcx.hir.get_item(def) else {
            continue;
        };
        if matches!(item.kind, ItemKind::Other) {
            continue;
        }
        let same = tcx.assoc_item(trait_, item.name, is_value(def));
        match same {
            Some(declaration) if tcx.hir.def_kind(declaration) == tcx.hir.def_kind(def) => {
                compare(tcx, imp, tr, def, declaration);
            }
            _ => {
                let other = same.or_else(|| tcx.assoc_item(trait_, item.name, !is_value(def)));
                not_a_member(tcx, item, trait_, other);
            }
        }
    }
    // With specialization, another impl can have what's missing.
    let specialized = ["specialization", "min_specialization"]
        .iter()
        .any(|feature| tcx.hir.has_feature_for(imp, feature));
    if header.default || specialized {
        return;
    }
    let mut missing = Vec::new();
    for &def in &declared.items {
        let Some(item) = tcx.hir.get_item(def) else {
            continue;
        };
        let has = |&own: &DefId| {
            tcx.hir.name(own) == item.name && tcx.hir.def_kind(own) == tcx.hir.def_kind(def)
        };
        if !is_provided(item) && !header.items.iter().any(has) && !needs_no_item(tcx, imp, tr, def)
        {
            missing.push(item.name);
        }
    }
    // Macros can make items that aren't there because of an earlier error.
    let unexpanded = |&def: &DefId| {
        tcx.hir
            .get_item(def)
            .is_none_or(|item| matches!(item.kind, ItemKind::Other))
    };
    if !missing.is_empty() && !header.items.iter().any(unexpanded) {
        let names: Vec<String> = missing.iter().map(|name| format!("`{name}`")).collect();
        let names = names.join(", ");
        let mut diag = Diag::error(format!("not all trait items implemented, missing: {names}"))
            .code("E0046")
            .span(span, format!("missing {names} in implementation"));
        if tcx.hir.is_local(trait_) {
            for &def in &declared.items {
                let name = tcx.hir.name(def);
                if missing.contains(&name) {
                    diag = diag.label(item_span(tcx, def), format!("`{name}` from trait"));
                }
            }
        }
        tcx.emit(diag);
    }
}

/// Where an associated item is declared, without its body.
pub(super) fn item_span(tcx: &TyCtxt<'_>, def: DefId) -> Span {
    match tcx.hir.get_item(def) {
        Some(item) => match &item.kind {
            ItemKind::Fn(f) => f.sig_span,
            _ => item.span,
        },
        None => tcx.hir.span(def),
    }
}

/// A method that only sized types have isn't needed for others.
fn needs_no_item(tcx: &TyCtxt<'_>, imp: DefId, tr: TraitRef, def: DefId) -> bool {
    let Some(sized) = tcx.lang_item("sized") else {
        return true;
    };
    let self_param = Ty::param(0, urc_span::kw::SelfUpper);
    let asks = Predicate::Trait(TraitRef::new(sized, Args::from_tys(&[self_param])));
    if !tcx.predicates_of(def).contains(&asks) {
        return false;
    }
    let goal = Predicate::Trait(TraitRef::new(sized, Args::from_tys(&[tr.self_ty()])));
    eval(tcx, &ParamEnv::for_item(tcx, imp), goal) != Eval::Holds
}

fn not_a_member(tcx: &TyCtxt<'_>, item: &hir::Item, trait_: DefId, other: Option<DefId>) {
    let trait_name = def_name(tcx, trait_);
    let name = item.name;
    let (code, kind, other_code, other_kind) = match &item.kind {
        ItemKind::Fn(_) => ("E0407", "method", "E0324", "an associated method"),
        ItemKind::Const { .. } => ("E0438", "const", "E0323", "an associated const"),
        _ => ("E0437", "type", "E0325", "an associated type"),
    };
    let diag = if other.is_some() {
        Diag::error(format!(
            "item `{name}` is {other_kind}, which doesn't match its trait `{trait_name}`"
        ))
        .code(other_code)
        .span(item.span, "does not match trait")
    } else {
        Diag::error(format!(
            "{kind} `{name}` is not a member of trait `{trait_name}`"
        ))
        .code(code)
        .span(item.span, format!("not a member of trait `{trait_name}`"))
    };
    tcx.emit(diag);
}

/// Compares an item with its declaration in the trait.
fn compare(tcx: &TyCtxt<'_>, imp: DefId, tr: TraitRef, def: DefId, declaration: DefId) {
    let (item, declared) = (tcx.hir.item(def), tcx.hir.item(declaration));
    match (&item.kind, &declared.kind) {
        (ItemKind::Fn(own), ItemKind::Fn(expected)) => {
            if !same_self(tcx, imp, item, own, expected)
                || !same_generics(tcx, def, declaration, &own.generics, &expected.generics)
                || !same_count(tcx, def, declaration, own, expected)
            {
                return;
            }
            compare_signatures(tcx, tr, def, declaration, own, expected);
            check_requirements(tcx, imp, tr, def, declaration, &own.generics);
        }
        (
            ItemKind::Const { generics, ty, .. },
            ItemKind::Const {
                generics: expected_generics,
                ..
            },
        ) => {
            if !same_generics(tcx, def, declaration, generics, expected_generics) {
                return;
            }
            let args = declaration_args(tcx, tr, def, declaration);
            let env = Env::of(tcx, def);
            let own = env.normalize(tcx.type_of(def));
            let expected = env.normalize(tcx.type_of(declaration).subst(args));
            if unequal(own, expected) {
                let trait_name = def_name(tcx, tr.def);
                let label = expected_found(tcx, expected, own);
                tcx.emit(
                    Diag::error(format!(
                        "implemented const `{}` has an incompatible type for trait",
                        item.name
                    ))
                    .code("E0326")
                    .span(ty.span, label)
                    .note(format!("the type is declared in trait `{trait_name}`")),
                );
            }
        }
        (
            ItemKind::TyAlias { generics, .. },
            ItemKind::TyAlias {
                generics: expected, ..
            },
        ) => {
            if same_generics(tcx, def, declaration, generics, expected)
                && generics.lifetimes.len() != expected.lifetimes.len()
            {
                lifetimes_differ(tcx, item, generics);
            }
        }
        _ => {}
    }
}

fn lifetimes_differ(tcx: &TyCtxt<'_>, item: &hir::Item, generics: &hir::Generics) {
    let message = format!(
        "lifetime parameters or bounds on {} `{}` do not match the trait declaration",
        kind_name(tcx, item.def),
        item.name
    );
    tcx.emit(Diag::error(message).code("E0195").span(
        if generics.span.is_dummy() {
            item.span
        } else {
            generics.span
        },
        "lifetimes do not match",
    ));
}

/// `&self`, `self: Rc<Self>`, …, as written.
fn self_name(tcx: &TyCtxt<'_>, def: DefId, self_ty: Ty) -> String {
    let Some(&receiver) = tcx.fn_sig(def).inputs().first() else {
        return "self".to_owned();
    };
    match *receiver.kind() {
        _ if receiver == self_ty => "self".to_owned(),
        TyKind::Ref(inner, mutability) if inner == self_ty => match mutability {
            hir::Mutability::Mut => "&mut self".to_owned(),
            hir::Mutability::Not => "&self".to_owned(),
        },
        _ => format!("self: {}", type_name(tcx, receiver)),
    }
}

/// Both have a receiver, or neither.
fn same_self(
    tcx: &TyCtxt<'_>,
    imp: DefId,
    item: &hir::Item,
    own: &hir::FnItem,
    expected: &hir::FnItem,
) -> bool {
    let name = item.name;
    let diag = match (own.sig.has_self, expected.sig.has_self) {
        (true, false) => {
            let receiver = self_name(tcx, item.def, tcx.type_of(imp));
            Diag::error(format!(
                "method `{name}` has a `{receiver}` declaration in the impl, but not in the trait"
            ))
            .code("E0185")
            .span(own.sig_span, format!("`{receiver}` used in impl"))
        }
        (false, true) => {
            let trait_ = expected.container.unwrap_or(imp);
            let declaration = tcx.assoc_item(trait_, name, true).unwrap_or(item.def);
            let self_ty = Ty::param(0, urc_span::kw::SelfUpper);
            let receiver = self_name(tcx, declaration, self_ty);
            Diag::error(format!(
                "method `{name}` has a `{receiver}` declaration in the trait, but not in the impl"
            ))
            .code("E0186")
            .span(own.sig_span, format!("expected `{receiver}` in impl"))
        }
        _ => return true,
    };
    tcx.emit(diag);
    false
}

fn same_count(
    tcx: &TyCtxt<'_>,
    def: DefId,
    declaration: DefId,
    own: &hir::FnItem,
    expected: &hir::FnItem,
) -> bool {
    let (count, wanted) = (own.sig.inputs.len(), expected.sig.inputs.len());
    if count == wanted && own.sig.c_variadic == expected.sig.c_variadic {
        return true;
    }
    if count == wanted {
        return false;
    }
    let span = match own.sig.inputs.as_slice() {
        [first, .., last] if first.span.ctxt == last.span.ctxt => Span {
            lo: first.span.lo,
            ..last.span
        },
        [.., last] => last.span,
        [] => own.sig_span,
    };
    let plural = plural(wanted);
    let message = format!(
        "method `{}` has {count} parameter{} but the declaration in trait `{}` has {wanted}",
        tcx.hir.name(def),
        self::plural(count),
        def_name(tcx, declaration),
    );
    tcx.emit(Diag::error(message).code("E0050").span(
        span,
        format!("expected {wanted} parameter{plural}, found {count}"),
    ));
    false
}

/// Whether two items have the same kinds of parameters.
fn same_generics(
    tcx: &TyCtxt<'_>,
    def: DefId,
    declaration: DefId,
    own: &hir::Generics,
    expected: &hir::Generics,
) -> bool {
    let is_type =
        |param: &&hir::GenericParam| matches!(param.kind, hir::GenericParamKind::Type { .. });
    let kinds = |generics: &hir::Generics| -> Vec<bool> {
        generics
            .params
            .iter()
            .map(|param| is_type(&param))
            .collect()
    };
    let (own_kinds, expected_kinds) = (kinds(own), kinds(expected));
    if own_kinds == expected_kinds {
        return true;
    }
    let span = match own.params.first() {
        Some(param) => param.span,
        None if own.span.is_dummy() => item_span(tcx, def),
        None => own.span,
    };
    let what = kind_name(tcx, def);
    let name = tcx.hir.name(def);
    if own_kinds.len() == expected_kinds.len() {
        let trait_ = tcx.hir.parent(declaration).unwrap_or(declaration);
        let message = format!(
            "{what} `{name}` has an incompatible generic parameter for trait `{}`",
            def_name(tcx, trait_)
        );
        let different = own_kinds
            .iter()
            .zip(&expected_kinds)
            .position(|(a, b)| a != b);
        let span = different.map_or(span, |index| own.params[index].span);
        tcx.emit(Diag::error(message).code("E0053").span(span, ""));
        return false;
    }
    for (kind, types) in [("type", true), ("const", false)] {
        let count = |kinds: &[bool]| kinds.iter().filter(|&&is_type| is_type == types).count();
        let (count, wanted) = (count(&own_kinds), count(&expected_kinds));
        if count == wanted {
            continue;
        }
        let message = format!(
            "{what} `{name}` has {count} {kind} parameter{} but its trait declaration has \
             {wanted} {kind} parameter{}",
            plural(count),
            plural(wanted)
        );
        let label = format!(
            "found {count} {kind} parameter{}, expected {wanted}",
            plural(count)
        );
        tcx.emit(Diag::error(message).code("E0049").span(span, label));
    }
    false
}

/// The arguments for a trait's item that make it the one of an impl.
pub(super) fn declaration_args(
    tcx: &TyCtxt<'_>,
    tr: TraitRef,
    def: DefId,
    declaration: DefId,
) -> Args {
    let own = tcx.identity_args(def);
    let own = &own.as_slice()[tcx.generics_of(def).parent_count as usize..];
    let parent = tcx.generics_of(declaration).parent_count as usize;
    let mut args = tr.args.as_slice().to_vec();
    args.truncate(parent);
    args.extend_from_slice(own);
    Args::new(&args)
}

fn expected_found(tcx: &TyCtxt<'_>, expected: Ty, found: Ty) -> String {
    if let (TyKind::Ref(a, m), TyKind::Ref(b, n)) = (*expected.kind(), *found.kind())
        && a == b
        && m != n
    {
        return "types differ in mutability".to_owned();
    }
    format!(
        "expected `{}`, found `{}`",
        type_name(tcx, expected),
        type_name(tcx, found)
    )
}

fn compare_signatures(
    tcx: &TyCtxt<'_>,
    tr: TraitRef,
    def: DefId,
    declaration: DefId,
    own: &hir::FnItem,
    expected: &hir::FnItem,
) {
    let args = declaration_args(tcx, tr, def, declaration);
    let env = Env::of(tcx, def);
    let sig = tcx.fn_sig(def);
    let wanted = tcx.fn_sig(declaration).subst(args);
    let incompatible = |span: Span, label: String| {
        tcx.emit(
            Diag::error(format!(
                "method `{}` has an incompatible type for trait",
                tcx.hir.name(def)
            ))
            .code("E0053")
            .span(span, label)
            .note(format!(
                "expected signature `{}`",
                type_name(tcx, Ty::fn_ptr(wanted))
            ))
            .note(format!(
                "   found signature `{}`",
                type_name(tcx, Ty::fn_ptr(sig))
            )),
        );
    };
    if sig.abi != wanted.abi {
        return incompatible(own.sig_span, "functions differ in their ABI".to_owned());
    }
    if sig.unsafe_ && !wanted.unsafe_ && item_is_plain(tcx, def) {
        let label = "expected safe fn, found unsafe fn".to_owned();
        return incompatible(own.sig_span, label);
    }
    for (i, (&found, &expected)) in sig.inputs().iter().zip(wanted.inputs()).enumerate() {
        let (found, expected) = (env.normalize(found), env.normalize(expected));
        if unequal(found, expected) {
            let label = expected_found(tcx, expected, found);
            return incompatible(own.sig.inputs[i].span, label);
        }
    }
    // An `impl Trait` that the trait returns is whatever the impl does.
    if own.sig.is_async || expected.sig.is_async {
        return;
    }
    let (found, expected) = (env.normalize(sig.output()), env.normalize(wanted.output()));
    if unequal(found, expected) {
        let span = own.sig.output.as_ref().map_or(own.sig_span, |ty| ty.span);
        incompatible(span, expected_found(tcx, expected, found));
    }
}

/// Functions with target features are unsafe to name in other ways than by their signature.
fn item_is_plain(tcx: &TyCtxt<'_>, def: DefId) -> bool {
    tcx.hir.item(def).attrs.target_features.is_empty()
}

/// What an impl's method asks of its parameters, its declaration has to ask as well.
fn check_requirements(
    tcx: &TyCtxt<'_>,
    imp: DefId,
    tr: TraitRef,
    def: DefId,
    declaration: DefId,
    generics: &hir::Generics,
) {
    if generics.predicates.is_empty() && generics.params.is_empty() {
        return;
    }
    let inherited = tcx.predicates_of(imp);
    let own = tcx.predicates_of(def);
    let own = &own[inherited.len().min(own.len())..];
    let args = declaration_args(tcx, tr, def, declaration);
    // Not those of the trait: `Self: Trait` would hide what the impl's types are.
    let of_trait = tcx.predicates_of(tr.def).len();
    let expected: Vec<Predicate> = (tcx.predicates_of(declaration).iter())
        .skip(of_trait)
        .map(|predicate| predicate.subst(args))
        .collect();
    let is_new = |predicate: &&Predicate| {
        matches!(predicate, Predicate::Trait(tr) if tr.args.flags() & flags::HAS_ERROR == 0)
            && !expected.contains(predicate)
            && !inherited.contains(predicate)
    };
    let mut new = own.iter().filter(is_new).peekable();
    if new.peek().is_none() {
        return;
    }
    let known = inherited.iter().chain(&expected).copied().collect();
    let env = ParamEnv::of_predicates(tcx, Some(def), known);
    for &predicate in new {
        if eval(tcx, &env, predicate) != Eval::Fails {
            continue;
        }
        let name: Symbol = tcx.hir.name(def);
        let mut diag = Diag::error("impl has stricter requirements than trait")
            .code("E0276")
            .span(
                bound_span(generics, predicate).unwrap_or_else(|| item_span(tcx, def)),
                format!("impl has extra requirement `{}`", pred_name(tcx, predicate)),
            );
        if tcx.hir.is_local(declaration) {
            diag = diag.label(
                item_span(tcx, declaration),
                format!("definition of `{name}` from trait"),
            );
        }
        tcx.emit(diag);
        return;
    }
}

/// Where a bound was written.
pub(super) fn bound_span(generics: &hir::Generics, predicate: Predicate) -> Option<Span> {
    let Predicate::Trait(tr) = predicate else {
        return None;
    };
    let bounds = generics
        .predicates
        .iter()
        .filter_map(|written| match written {
            hir::WherePredicate::Bound { ty, bounds } => Some((ty, bounds)),
            hir::WherePredicate::Eq { .. } => None,
        });
    let mut found = None;
    for (ty, bounds) in bounds {
        for bound in bounds {
            let hir::GenericBound::Trait { trait_ref, .. } = bound else {
                continue;
            };
            if !matches!(trait_ref.path.res, hir::Res::Def(_, def) if def == tr.def) {
                continue;
            }
            let about_it = match (&ty.kind, tr.self_ty().kind()) {
                (hir::TyKind::Path(hir::QPath::Resolved(None, path)), TyKind::Param(index, _)) => {
                    matches!(path.res, hir::Res::TyParam { index: own, .. } if own == *index)
                }
                _ => false,
            };
            if about_it {
                return Some(trait_ref.span);
            }
            found = found.or(Some(trait_ref.span));
        }
    }
    found
}
