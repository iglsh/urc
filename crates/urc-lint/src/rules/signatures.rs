//! What items say about themselves: bounds that do nothing, and what's exported. Several of rustc's
//! lints.

use crate::cx::Cx;
use crate::diag::Finding;
use crate::lint::*;
use urc_hir::*;
use urc_ty::ty::Predicate;
use urc_ty::{Ty as Type, TyKind as Kind};

pub fn item(cx: &Cx<'_>, item: &Item) {
    match &item.kind {
        ItemKind::Fn(f) => {
            generics(cx, &f.generics);
            f.sig
                .inputs
                .iter()
                .chain(&f.sig.output)
                .for_each(|ty| objects(cx, ty));
            if f.sig.is_async && !f.foreign {
                async_in_trait(cx, item);
            }
        }
        ItemKind::Struct { data, generics: g } | ItemKind::Union { data, generics: g } => {
            generics(cx, g);
            data.fields.iter().for_each(|field| objects(cx, &field.ty));
        }
        ItemKind::Enum {
            variants,
            generics: g,
            ..
        } => {
            generics(cx, g);
            variants
                .iter()
                .flat_map(|variant| &variant.data.fields)
                .for_each(|field| objects(cx, &field.ty));
        }
        ItemKind::Trait(t) => {
            generics(cx, &t.generics);
            bounds(cx, &t.supertraits);
        }
        ItemKind::Impl(i) => {
            generics(cx, &i.generics);
            objects(cx, &i.self_ty);
        }
        ItemKind::TyAlias {
            ty: Some(ty),
            generics: g,
            ..
        } => {
            objects(cx, ty);
            alias(cx, item, ty, g);
        }
        ItemKind::Const { ty, .. } | ItemKind::Static { ty, .. } => objects(cx, ty),
        _ => {}
    }
    private(cx, item);
}

fn is_drop(cx: &Cx<'_>, bound: &GenericBound) -> Option<urc_span::Span> {
    match bound {
        GenericBound::Trait {
            trait_ref,
            maybe: false,
            ..
        } => {
            let def = trait_ref.path.res.def_id()?;
            (cx.std_name(def) == Some("Drop") || Some(def) == cx.std_trait("Drop"))
                .then_some(trait_ref.span)
        }
        _ => None,
    }
}

fn bounds(cx: &Cx<'_>, bounds: &[GenericBound]) {
    if !cx.wants(DROP_BOUNDS) {
        return;
    }
    for span in bounds.iter().filter_map(|bound| is_drop(cx, bound)) {
        let message = "bounds on `Drop` are most likely incorrect, consider instead using `std::mem::needs_drop` to detect whether a type can be trivially dropped";
        cx.emit(Finding::new(DROP_BOUNDS, span, message));
    }
}

fn generics(cx: &Cx<'_>, generics: &Generics) {
    for predicate in &generics.predicates {
        if let WherePredicate::Bound { bounds: all, .. } = predicate {
            bounds(cx, all);
        }
    }
}

/// `dyn Drop`
fn objects(cx: &Cx<'_>, ty: &Ty) {
    match &ty.kind {
        TyKind::TraitObject(bounds) => {
            for span in bounds.iter().filter_map(|bound| is_drop(cx, bound)) {
                let message = "types that do not implement `Drop` can still have drop glue, consider instead using `Any`";
                cx.emit(Finding::new(DYN_DROP, span, message));
            }
        }
        TyKind::Path(QPath::Resolved(_, path)) => {
            for arg in path
                .segments
                .iter()
                .flat_map(|segment| &segment.args)
                .flat_map(|args| &args.args)
            {
                if let GenericArg::Type(ty) = arg {
                    objects(cx, ty);
                }
            }
        }
        TyKind::Ref(_, _, ty) | TyKind::Ptr(_, ty) | TyKind::Slice(ty) | TyKind::Array(ty, _) => {
            objects(cx, ty)
        }
        TyKind::Tup(all) => all.iter().for_each(|ty| objects(cx, ty)),
        _ => {}
    }
}

fn async_in_trait(cx: &Cx<'_>, item: &Item) {
    let is_public_trait = (cx.hir.parent(item.def))
        .is_some_and(|def| cx.hir.def_kind(def) == DefKind::Trait && cx.is_exported(def));
    if !is_public_trait || !cx.wants(ASYNC_FN_IN_TRAIT) {
        return;
    }
    let text = cx.snippet(item.span);
    let Some(at) = text.find("async") else { return };
    let span = urc_span::Span {
        lo: item.span.lo + at as u32,
        hi: item.span.lo + at as u32 + 5,
        ..item.span
    };
    let message = "use of `async fn` in public traits is discouraged as auto trait bounds cannot be specified";
    let note = "you can suppress this lint if you plan to use the trait only in your own code, or do not care about auto traits like `Send` on the `Future`";
    cx.emit(Finding::new(ASYNC_FN_IN_TRAIT, span, message).note(note));
}

fn alias(cx: &Cx<'_>, item: &Item, ty: &Ty, generics: &Generics) {
    if cx.hir.def_kind(item.def) != DefKind::TyAlias
        || !cx.wants(TYPE_ALIAS_BOUNDS)
        || matches!(ty.kind, TyKind::Opaque { .. })
    {
        return;
    }
    // `T::Item` needs one.
    let is_written = |predicate: &&WherePredicate| match predicate {
        WherePredicate::Bound { bounds, .. } => bounds
            .iter()
            .any(|bound| !matches!(bound, GenericBound::Trait { maybe: true, .. })),
        _ => false,
    };
    let Some(WherePredicate::Bound { bounds, .. }) = generics.predicates.iter().find(is_written)
    else {
        return;
    };
    let span = bounds.iter().find_map(|bound| match bound {
        GenericBound::Trait { trait_ref, .. } => Some(trait_ref.span),
        _ => None,
    });
    let Some(span) = span else { return };
    let message = "bounds on generic parameters in type aliases are not enforced";
    cx.emit(Finding::new(TYPE_ALIAS_BOUNDS, span, message).help("remove this bound"));
}

/// Types that can't be named by those who can use the item.
fn private(cx: &Cx<'_>, item: &Item) {
    if !(cx.wants(PRIVATE_INTERFACES) || cx.wants(PRIVATE_BOUNDS)) || !cx.is_exported(item.def) {
        return;
    }
    let of_trait_impl =
        |def: DefId| matches!(cx.hir.def_kind(def), DefKind::Impl { of_trait: true });
    if of_trait_impl(item.def) || cx.hir.parent(item.def).is_some_and(of_trait_impl) {
        return;
    }
    let is_private = |def: DefId| {
        cx.is_local(def) && cx.inputs.resolver.def(def).vis != urc_resolve::Vis::Public
    };
    let check = |ty: Type, set, name: &str| {
        let mut found = None;
        ty.walk(&mut |ty| {
            let def = match *ty.kind() {
                Kind::Adt(def, _) => def,
                Kind::Dynamic(preds) => match preds.principal() {
                    Some((def, _)) => def,
                    None => return,
                },
                _ => return,
            };
            if is_private(def) {
                found = found.or(Some(def));
            }
        });
        if let Some(def) = found {
            let kind = if cx.hir.def_kind(def) == DefKind::Trait {
                "trait"
            } else {
                "type"
            };
            let message = format!(
                "{kind} `{}` is more private than the item `{name}`",
                cx.hir.name(def)
            );
            let mut finding = Finding::new(PRIVATE_INTERFACES, item.span, message);
            if let Some(of) = cx.hir.get_item(def) {
                finding = finding.note_at(
                    of.span,
                    format!("but {kind} `{}` is private", cx.hir.name(def)),
                );
            }
            cx.emit_at(set, finding);
        }
    };
    match &item.kind {
        ItemKind::Fn(_) => {
            let sig = cx.tcx.fn_sig(item.def);
            sig.inputs()
                .iter()
                .chain([&sig.output()])
                .for_each(|&ty| check(ty, cx.set, item.name.as_str()));
        }
        ItemKind::Const { .. } | ItemKind::Static { .. } => {
            check(cx.tcx.type_of(item.def), cx.set, item.name.as_str())
        }
        ItemKind::Struct { data, .. } | ItemKind::Union { data, .. } => {
            let adt = cx.tcx.adt_def(item.def);
            for (field, of) in adt.non_enum_variant().fields.iter().zip(&data.fields) {
                if of.vis == Vis::Public {
                    check(
                        field.ty,
                        cx.levels.of_node(of.span).unwrap_or(cx.set),
                        of.name.as_str(),
                    );
                }
            }
        }
        ItemKind::Enum { .. } => {
            for variant in &cx.tcx.adt_def(item.def).variants {
                for field in &variant.fields {
                    check(field.ty, cx.set, item.name.as_str());
                }
            }
        }
        _ => {}
    }
    if !cx.wants(PRIVATE_BOUNDS) || matches!(item.kind, ItemKind::Impl(_)) {
        return;
    }
    for predicate in cx.tcx.predicates_of(item.def).iter() {
        if let Predicate::Trait(bound) = predicate
            && is_private(bound.def)
        {
            let name = cx.hir.name(bound.def);
            let message = format!(
                "trait `{name}` is more private than the item `{}`",
                item.name
            );
            cx.emit(Finding::new(PRIVATE_BOUNDS, item.span, message));
        }
    }
}
