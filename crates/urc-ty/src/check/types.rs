//! What can be wrong with the declarations of types and of generic parameters.

use super::Env;
use crate::TyCtxt;
use crate::ty::*;
use urc_hir as hir;
use urc_hir::{DefId, ItemKind};
use urc_span::{Diag, FxHashMap, FxHashSet, Span, Symbol};

pub(super) fn check(tcx: &TyCtxt<'_>, item: &hir::Item) {
    match &item.kind {
        ItemKind::Struct { data, generics } | ItemKind::Union { data, generics } => {
            check_fields(tcx, data);
            check_unused(tcx, item.def, generics);
            check_size(tcx, item);
        }
        ItemKind::Enum { variants, generics } => {
            for variant in variants {
                check_fields(tcx, &variant.data);
            }
            check_discriminants(tcx, item, variants);
            check_unused(tcx, item.def, generics);
            check_size(tcx, item);
        }
        _ => {}
    }
    check_generics(tcx, item);
}

fn generics_of(item: &hir::Item) -> Option<&hir::Generics> {
    Some(match &item.kind {
        ItemKind::Fn(f) => &f.generics,
        ItemKind::Const { generics, .. }
        | ItemKind::Struct { generics, .. }
        | ItemKind::Union { generics, .. }
        | ItemKind::Enum { generics, .. }
        | ItemKind::TyAlias { generics, .. }
        | ItemKind::TraitAlias { generics, .. } => generics,
        ItemKind::Trait(item) => &item.generics,
        ItemKind::Impl(item) => &item.generics,
        _ => return None,
    })
}

/// Parameters of an item have different names, also from those around it.
fn check_generics(tcx: &TyCtxt<'_>, item: &hir::Item) {
    let Some(generics) = generics_of(item) else {
        return;
    };
    if generics.params.is_empty() {
        return;
    }
    let around = (generics.parent)
        .and_then(|parent| tcx.hir.get_item(parent))
        .and_then(generics_of);
    let mut known: Vec<&hir::GenericParam> =
        around.map_or_else(Vec::new, |around| around.params.iter().collect());
    for param in &generics.params {
        let same = |other: &&&hir::GenericParam| {
            other.name == param.name
                && other.span.ctxt == param.span.ctxt
                && !other.synthetic
                && !param.synthetic
        };
        if let Some(first) = known.iter().find(same) {
            let name = param.name;
            tcx.emit(
                Diag::error(format!(
                    "the name `{name}` is already used for a generic parameter in this item's \
                     generic parameters"
                ))
                .code("E0403")
                .span(param.span, "already used")
                .label(first.span, format!("first use of `{name}`")),
            );
        } else {
            known.push(param);
        }
    }
}

fn check_fields(tcx: &TyCtxt<'_>, data: &hir::VariantData) {
    if data.kind != hir::CtorShape::Struct || data.fields.len() < 2 {
        return;
    }
    let mut names: FxHashMap<Symbol, Span> = FxHashMap::default();
    for field in &data.fields {
        let name = field.name;
        match names.get(&name) {
            Some(first) if first.ctxt == field.span.ctxt => tcx.emit(
                Diag::error(format!("field `{name}` is already declared"))
                    .code("E0124")
                    .span(field.span, "field already declared")
                    .label(*first, format!("`{name}` first declared here")),
            ),
            Some(_) => {}
            None => {
                names.insert(name, field.span);
            }
        }
    }
}

/// How a type names a parameter of the type it's in.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Use {
    Never,
    /// Only as the same argument of the type itself.
    Recursive,
    Used,
}

fn usage(ty: Ty, adt: DefId, index: u32, found: &mut Use) {
    if *found == Use::Used {
        return;
    }
    let is_param = |arg: GenericArg| match arg {
        GenericArg::Ty(ty) => matches!(*ty.kind(), TyKind::Param(own, _) if own == index),
        GenericArg::Const(_) => false,
    };
    match *ty.kind() {
        TyKind::Param(own, _) if own == index => *found = Use::Used,
        TyKind::Adt(def, args) if def == adt => {
            for (i, &arg) in args.as_slice().iter().enumerate() {
                match arg {
                    _ if i as u32 == index && is_param(arg) => {
                        if *found == Use::Never {
                            *found = Use::Recursive;
                        }
                    }
                    GenericArg::Ty(ty) => usage(ty, adt, index, found),
                    GenericArg::Const(_) => {}
                }
            }
        }
        // An associated type can be anything for each argument.
        TyKind::Alias(..) => ty.walk(&mut |ty| {
            if is_param(GenericArg::Ty(ty)) {
                *found = Use::Used;
            }
        }),
        _ => ty.for_each_child(&mut |child| match child {
            GenericArg::Ty(ty) => usage(ty, adt, index, found),
            GenericArg::Const(value) => value.walk_tys(&mut |ty| {
                if is_param(GenericArg::Ty(ty)) {
                    *found = Use::Used;
                }
            }),
        }),
    }
}

/// Every type parameter has to say something about the fields.
fn check_unused(tcx: &TyCtxt<'_>, def: DefId, generics: &hir::Generics) {
    let types: Vec<&hir::GenericParam> = (generics.params.iter())
        .filter(|param| matches!(param.kind, hir::GenericParamKind::Type { .. }))
        .collect();
    if types.is_empty() || Some(def) == tcx.lang_item("phantom_data") {
        return;
    }
    let fields: Vec<Ty> = (super::coherence::fields(tcx, def).iter())
        .map(|&(field, _)| field)
        .collect();
    if fields.iter().any(|ty| ty.has_errors()) {
        return;
    }
    let mut uses: Vec<(&hir::GenericParam, Use)> = Vec::new();
    for param in types {
        let mut found = Use::Never;
        for &field in &fields {
            usage(field, def, param.index, &mut found);
        }
        uses.push((param, found));
    }
    if uses.iter().all(|&(_, found)| found == Use::Used) {
        return;
    }
    let determined = |index: u32| {
        tcx.predicates_of(def)
            .iter()
            .any(|predicate| match predicate {
                Predicate::Projection(_, ty) => {
                    let mut found = Use::Never;
                    usage(*ty, def, index, &mut found);
                    found == Use::Used
                }
                _ => false,
            })
    };
    let has_marker = tcx.lang_item("phantom_data").is_some();
    for (param, found) in uses {
        let name = param.name;
        let is_twice = generics
            .params
            .iter()
            .filter(|other| other.name == name)
            .count()
            > 1;
        if found == Use::Used || is_twice || determined(param.index) {
            continue;
        }
        let mut diag = if found == Use::Never {
            Diag::error(format!("type parameter `{name}` is never used"))
                .code("E0392")
                .span(param.span, "unused type parameter")
        } else {
            Diag::error(format!("type parameter `{name}` is only used recursively")).span(
                param.span,
                "type parameter must be used non-recursively in the definition",
            )
        };
        if has_marker {
            diag = diag.help(format!(
                "consider removing `{name}`, referring to it in a field, or using a marker such \
                 as `PhantomData`"
            ));
        }
        if found == Use::Never {
            diag = diag.help(format!(
                "if you intended `{name}` to be a const parameter, use `const {name}: /* Type */` \
                 instead"
            ));
        }
        tcx.emit(diag);
    }
}

fn check_discriminants(tcx: &TyCtxt<'_>, item: &hir::Item, variants: &[hir::Variant]) {
    let repr = item.attrs.repr.int;
    if variants.is_empty() {
        if repr.is_some() {
            tcx.emit(
                Diag::error("unsupported representation for zero-variant enum")
                    .code("E0084")
                    .span(super::header_span(tcx, item.def), "zero-variant enum"),
            );
        }
        return;
    }
    if variants.iter().all(|variant| variant.discr.is_none()) && variants.len() < 128 {
        return;
    }
    let has_data = (variants.iter()).any(|variant| variant.data.kind != hir::CtorShape::Unit);
    if repr.is_none() && has_data && variants.iter().any(|variant| variant.discr.is_some()) {
        tcx.emit(
            Diag::error(
                "`#[repr(inttype)]` must be specified for enums with explicit discriminants and \
                 non-unit variants",
            )
            .code("E0732")
            .span(super::header_span(tcx, item.def), ""),
        );
        return;
    }
    let ty = repr.map_or(Ty::ISIZE, crate::lower_ty::prim_ty);
    let Some(values) = tcx.discriminants(item.def, variants, ty) else {
        return;
    };
    let mut seen: FxHashMap<i128, usize> = FxHashMap::default();
    let mut repeated: Vec<(i128, Vec<usize>)> = Vec::new();
    for (index, value) in values.iter().enumerate() {
        let Some(value) = *value else {
            let previous = values[..index].iter().flatten().last().copied();
            let name = variants[index].name;
            tcx.emit(
                Diag::error("enum discriminant overflowed")
                    .code("E0370")
                    .span(
                        variants[index].span,
                        format!("overflowed on value after {}", previous.unwrap_or_default()),
                    )
                    .note(format!(
                        "explicitly set `{name} = {}` if that is desired outcome",
                        tcx.least_value(ty)
                    )),
            );
            return;
        };
        match seen.get(&value) {
            Some(&first) => match repeated.iter_mut().find(|(other, _)| *other == value) {
                Some((_, all)) => all.push(index),
                None => repeated.push((value, vec![first, index])),
            },
            None => {
                seen.insert(value, index);
            }
        }
    }
    for (value, all) in repeated {
        let mut diag = Diag::error(format!(
            "discriminant value `{value}` assigned more than once"
        ))
        .code("E0081")
        .span(super::header_span(tcx, item.def), "");
        for index in all {
            let variant = &variants[index];
            let span = variant.discr.map_or(variant.span, |body| {
                let body = tcx.hir.body(body);
                body.expr(body.value).span
            });
            diag = diag.label(span, format!("`{value}` assigned here"));
        }
        tcx.emit(diag);
    }
}

/// A type that contains itself has no size.
fn check_size(tcx: &TyCtxt<'_>, item: &hir::Item) {
    let mut search = Search {
        env: Env::of(tcx, item.def),
        root: item.def,
        path: vec![item.def],
        seen: FxHashSet::default(),
        steps: 2000,
    };
    for (field, span) in super::coherence::fields(tcx, item.def) {
        search.path.truncate(1);
        if !search.contains_root(field) {
            continue;
        }
        let mut cycle = search.path.clone();
        cycle.dedup();
        // One error for all types in the cycle.
        if cycle
            .iter()
            .any(|&def| def < item.def && tcx.hir.is_checked(def))
        {
            return;
        }
        cycle.retain(|&def| tcx.hir.is_checked(def));
        let names: Vec<String> = (cycle.iter())
            .map(|&def| format!("`{}`", tcx.hir.name(def)))
            .collect();
        let message = match &names[..] {
            [name] => format!("recursive type {name} has infinite size"),
            [names @ .., last] => format!(
                "recursive types {} and {last} have infinite size",
                names.join(", ")
            ),
            [] => return,
        };
        tcx.emit(
            Diag::error(message)
                .code("E0072")
                .span(super::header_span(tcx, item.def), "")
                .label(span, "recursive without indirection")
                .help("insert some indirection (e.g., a `Box`, `Rc`, or `&`) to break the cycle"),
        );
        return;
    }
}

struct Search<'a, 'h> {
    env: Env<'a, 'h>,
    root: DefId,
    path: Vec<DefId>,
    seen: FxHashSet<Ty>,
    steps: u32,
}

impl Search<'_, '_> {
    /// Whether a value of a type has one of the root's in it. Then the path leads there.
    fn contains_root(&mut self, ty: Ty) -> bool {
        if self.steps == 0 {
            return false;
        }
        self.steps -= 1;
        let tcx = self.env.tcx;
        match *ty.kind() {
            TyKind::Tuple(items) => items.as_slice().iter().any(|&ty| self.contains_root(ty)),
            TyKind::Array(item, len) => {
                !matches!(len.kind(), ConstKind::Value(0)) && self.contains_root(item)
            }
            TyKind::Adt(def, _) if def == self.root => true,
            TyKind::Adt(def, args) => {
                // Another crate's type only has one of this crate as an argument.
                if self.path.len() > 40
                    || !tcx.hir.is_checked(def) && args.is_empty()
                    || Some(def) == tcx.lang_item("phantom_data")
                    || !self.seen.insert(ty)
                {
                    return false;
                }
                self.path.push(def);
                let length = self.path.len();
                for (field, _) in super::coherence::fields(tcx, def) {
                    // It's no part of a cycle that goes through its argument.
                    self.path.truncate(length - usize::from(field.has_params()));
                    let mut field = field.subst(args);
                    if matches!(field.kind(), TyKind::Alias(..)) {
                        field = self.env.normalize(field);
                    }
                    if self.contains_root(field) {
                        return true;
                    }
                    self.path.truncate(length - 1);
                    self.path.push(def);
                }
                self.path.truncate(length - 1);
                false
            }
            _ => false,
        }
    }
}
