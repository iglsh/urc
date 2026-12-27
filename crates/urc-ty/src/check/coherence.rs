//! Which impls there can be: those that don't overlap, are for something of the crate, and
//! whose parameters all follow from what they're for.

use super::{Env, def_name, eval, header_span, may_differ, pred_name, type_name};
use crate::TyCtxt;
use crate::infer::InferCtxt;
use crate::traits::{Eval, NoClosures, ParamEnv, Solver};
use crate::ty::*;
use urc_hir as hir;
use urc_hir::{DefId, DefKind, ItemKind};
use urc_span::{Diag, FxHashMap, FxHashSet, Span, Symbol};

/// Whether something has a `#[rustc_…]`, `#[marker]` or `#[fundamental]` attribute.
fn has_attr(tcx: &TyCtxt<'_>, def: DefId, name: &str) -> bool {
    let name = Symbol::intern(name);
    (tcx.hir.get_item(def)).is_some_and(|item| item.attrs.rustc.contains(&name))
}

fn krate(tcx: &TyCtxt<'_>, def: DefId) -> u32 {
    tcx.hir.def_krates[def.0 as usize]
}

/// Whether an impl can be there, so that what's in it matters.
pub(super) fn check(tcx: &TyCtxt<'_>, imp: DefId, header: &hir::ImplItem) -> bool {
    let self_ty = tcx.type_of(imp);
    if self_ty.has_errors() {
        return true;
    }
    if header.of_trait.is_none() {
        check_inherent(tcx, imp, header, self_ty);
        check_parameters(tcx, imp, header, self_ty, None);
        return true;
    }
    let Some(tr) = tcx.impl_trait_ref(imp) else {
        return true;
    };
    if tr.args.flags() & flags::HAS_ERROR != 0 {
        return true;
    }
    check_parameters(tcx, imp, header, self_ty, Some(tr));
    let allowed = check_orphan(tcx, imp, header, tr);
    check_special(tcx, imp, header, tr);
    allowed && check_overlap(tcx, imp, header, tr)
}

/// The parameters that a type determines: not those only in projections.
fn constrained(ty: Ty, found: &mut FxHashSet<u32>) {
    match *ty.kind() {
        TyKind::Param(index, _) => {
            found.insert(index);
        }
        TyKind::Alias(..) => {}
        _ => ty.for_each_child(&mut |child| match child {
            GenericArg::Ty(ty) => constrained(ty, found),
            GenericArg::Const(value) => {
                if let ConstKind::Param(index, _) = value.kind() {
                    found.insert(index);
                }
            }
        }),
    }
}

/// Everything about an impl has to follow from what it's for.
fn check_parameters(
    tcx: &TyCtxt<'_>,
    imp: DefId,
    header: &hir::ImplItem,
    self_ty: Ty,
    tr: Option<TraitRef>,
) {
    if header.generics.params.is_empty() {
        return;
    }
    let mut found = FxHashSet::default();
    constrained(self_ty, &mut found);
    for arg in tr.iter().flat_map(|tr| tr.args.as_slice()) {
        match *arg {
            GenericArg::Ty(ty) => constrained(ty, &mut found),
            GenericArg::Const(value) => {
                if let ConstKind::Param(index, _) = value.kind() {
                    found.insert(index);
                }
            }
        }
    }
    let is_open =
        |param: &&hir::GenericParam, found: &FxHashSet<u32>| !found.contains(&param.index);
    if !header
        .generics
        .params
        .iter()
        .any(|param| is_open(&param, &found))
    {
        return;
    }
    // `T: Trait<Assoc = U>` determines `U` if `T` is.
    loop {
        let before = found.len();
        for predicate in tcx.predicates_of(imp).iter() {
            let Predicate::Projection(alias, ty) = predicate else {
                continue;
            };
            let known = alias.args.as_slice().iter().all(|arg| {
                let mut inputs = FxHashSet::default();
                match *arg {
                    GenericArg::Ty(ty) => all_params(ty, &mut inputs),
                    GenericArg::Const(value) => {
                        if let ConstKind::Param(index, _) = value.kind() {
                            inputs.insert(index);
                        }
                    }
                }
                inputs.is_subset(&found)
            });
            if known {
                constrained(*ty, &mut found);
            }
        }
        if found.len() == before {
            break;
        }
    }
    for param in &header.generics.params {
        if !is_open(&param, &found) {
            continue;
        }
        let kind = match param.kind {
            hir::GenericParamKind::Type { .. } => "type",
            hir::GenericParamKind::Const { .. } => "const",
        };
        let mut diag = Diag::error(format!(
            "the {kind} parameter `{}` is not constrained by the impl trait, self type, or \
             predicates",
            param.name
        ))
        .code("E0207")
        .span(param.span, format!("unconstrained {kind} parameter"));
        if kind == "const" {
            diag = diag
                .note("expressions using a const parameter must map each value to a distinct output value")
                .note("proving the result of expressions other than the parameter are unique is not supported");
        }
        tcx.emit(diag);
    }
}

fn all_params(ty: Ty, found: &mut FxHashSet<u32>) {
    if let TyKind::Param(index, _) = *ty.kind() {
        found.insert(index);
    }
    ty.for_each_child(&mut |child| match child {
        GenericArg::Ty(ty) => all_params(ty, found),
        GenericArg::Const(value) => {
            if let ConstKind::Param(index, _) = value.kind() {
                found.insert(index);
            }
        }
    });
}

/// An impl without a trait has to be for a type of the crate.
fn check_inherent(tcx: &TyCtxt<'_>, imp: DefId, header: &hir::ImplItem, self_ty: Ty) {
    // The standard library has impls for what's built in.
    if tcx.hir.has_feature_for(imp, "rustc_attrs") {
        return;
    }
    let of = match *self_ty.kind() {
        TyKind::Adt(def, _) | TyKind::Foreign(def) => Some(def),
        TyKind::Dynamic(object) => match object.principal() {
            Some((def, _)) => Some(def),
            None => {
                tcx.emit(
                    Diag::error("cannot define inherent `impl` for a dyn auto trait")
                        .code("E0785")
                        .span(
                            header.self_ty.span,
                            "impl requires at least one non-auto trait",
                        )
                        .note("define and implement a new trait or type instead"),
                );
                return;
            }
        },
        TyKind::Param(..) => {
            tcx.emit(
                Diag::error("no nominal type found for inherent implementation")
                    .code("E0118")
                    .span(header.self_ty.span, "impl requires a nominal type")
                    .note("either implement a trait on it or create a newtype to wrap it instead"),
            );
            return;
        }
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Str
        | TyKind::Array(..)
        | TyKind::Slice(_)
        | TyKind::RawPtr(..)
        | TyKind::Ref(..)
        | TyKind::Never
        | TyKind::FnPtr(_)
        | TyKind::Tuple(_) => {
            let mut diag = Diag::error("cannot define inherent `impl` for primitive types")
                .code("E0390")
                .span(header.self_ty.span, "");
            diag = match *self_ty.kind() {
                TyKind::Ref(inner, _) if matches!(inner.kind(), TyKind::Adt(..)) => {
                    diag.note(format!(
                        "you could also try moving the reference to uses of `{}` (such as `self`) \
                         within the implementation",
                        type_name(tcx, inner)
                    ))
                }
                _ => diag.help("consider using an extension trait instead"),
            };
            tcx.emit(diag);
            return;
        }
        _ => return,
    };
    if of.is_none_or(|def| krate(tcx, def) != krate(tcx, imp)) {
        tcx.emit(
            Diag::error(
                "cannot define inherent `impl` for a type outside of the crate where the type is \
                 defined",
            )
            .code("E0116")
            .span(
                header_span(tcx, imp),
                "impl for type defined outside of crate",
            )
            .note("define and implement a trait or new type instead"),
        );
    }
}

/// What's in a `&T`, `Box<T>` or `Pin<T>`: other crates can't rely on those having no impl.
fn fundamental(tcx: &TyCtxt<'_>, ty: Ty) -> Option<Ty> {
    match *ty.kind() {
        TyKind::Ref(inner, _) => Some(inner),
        TyKind::Adt(def, args) if has_attr(tcx, def, "fundamental") => {
            match args.as_slice().first() {
                Some(GenericArg::Ty(ty)) => Some(*ty),
                _ => None,
            }
        }
        _ => None,
    }
}

fn is_of_crate(tcx: &TyCtxt<'_>, ty: Ty, crate_: u32) -> bool {
    match *ty.kind() {
        TyKind::Adt(def, _) | TyKind::Foreign(def) => krate(tcx, def) == crate_,
        TyKind::Dynamic(object) => {
            (object.principal()).is_some_and(|(def, _)| krate(tcx, def) == crate_)
        }
        _ => false,
    }
}

/// Whether an impl for this can be in a crate for the types it has itself. For others, that's
/// whether one can be in a crate that uses this one and has types for what isn't known.
fn can_be_implemented(tcx: &TyCtxt<'_>, tr: TraitRef, crate_: Option<u32>) -> bool {
    for arg in tr.args.as_slice() {
        let GenericArg::Ty(mut ty) = *arg else {
            continue;
        };
        loop {
            match *ty.kind() {
                TyKind::Infer(InferTy::TyVar(_)) | TyKind::Param(..) => return crate_.is_none(),
                TyKind::Alias(..) if ty.has_infer() => return crate_.is_none(),
                _ => {}
            }
            if crate_.is_some_and(|crate_| is_of_crate(tcx, ty, crate_)) {
                return true;
            }
            match fundamental(tcx, ty) {
                Some(inner) => ty = inner,
                None => break,
            }
        }
    }
    false
}

/// Whether there being no impl now says that there won't be: neither do crates that use this
/// one add it for their types, nor can a later version of the trait's crate.
pub(crate) fn is_knowable(tcx: &TyCtxt<'_>, tr: TraitRef, crate_: u32) -> bool {
    if can_be_implemented(tcx, tr, None) {
        return false;
    }
    krate(tcx, tr.def) == crate_
        || has_attr(tcx, tr.def, "fundamental")
        || can_be_implemented(tcx, tr, Some(crate_))
}

/// Another crate's trait needs a type of this one in the impl.
fn check_orphan(tcx: &TyCtxt<'_>, imp: DefId, header: &hir::ImplItem, tr: TraitRef) -> bool {
    let crate_ = krate(tcx, imp);
    if krate(tcx, tr.def) == crate_ {
        return true;
    }
    let mut uncovered: Option<(u32, Symbol)> = None;
    for arg in tr.args.as_slice() {
        let GenericArg::Ty(mut ty) = *arg else {
            continue;
        };
        loop {
            if is_of_crate(tcx, ty, crate_) {
                let Some((index, name)) = uncovered else {
                    return true;
                };
                let local = type_name(tcx, ty);
                let message = format!(
                    "type parameter `{name}` must be covered by another type when it appears \
                     before the first local type (`{local}`)"
                );
                return uncovered_error(tcx, header, index, message.clone(), message);
            }
            match *ty.kind() {
                TyKind::Param(index, name) => {
                    uncovered = uncovered.or(Some((index, name)));
                    break;
                }
                // It could be anything.
                TyKind::Alias(..)
                | TyKind::Error
                | TyKind::Infer(_)
                | TyKind::Closure(..)
                | TyKind::Coroutine(..)
                | TyKind::FnDef(..) => return true,
                _ => match fundamental(tcx, ty) {
                    Some(inner) => ty = inner,
                    None => break,
                },
            }
        }
    }
    if let Some((index, name)) = uncovered {
        let label =
            format!("type parameter `{name}` must be used as an argument to some local type");
        let message = format!("{label} (e.g., `MyStruct<{name}>`)");
        return uncovered_error(tcx, header, index, message, label);
    }
    let what = match tr.self_ty().kind() {
        TyKind::Adt(..) | TyKind::Dynamic(_) | TyKind::Foreign(_) => {
            "types defined outside of the crate"
        }
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Str => "primitive types",
        _ => "arbitrary types",
    };
    tcx.emit(
        Diag::error(format!(
            "only traits defined in the current crate can be implemented for {what}"
        ))
        .code("E0117")
        .span(header_span(tcx, imp), "")
        .note("impl doesn't have any local type before any uncovered type parameters")
        .note(
            "for more information see https://doc.rust-lang.org/reference/items/implementations.html#orphan-rules",
        )
        .note("define and implement a trait or new type instead"),
    );
    false
}

fn uncovered_error(
    tcx: &TyCtxt<'_>,
    header: &hir::ImplItem,
    index: u32,
    message: String,
    label: String,
) -> bool {
    let param = header
        .generics
        .params
        .iter()
        .find(|param| param.index == index);
    let span = param.map_or(header.self_ty.span, |param| param.span);
    tcx.emit(
        Diag::error(message)
            .code("E0210")
            .span(span, label)
            .note(
                "implementing a foreign trait is only possible if at least one of the types for \
                 which it is implemented is local",
            )
            .note(
                "only traits defined in the current crate can be implemented for a type parameter",
            ),
    );
    false
}

/// Traits the compiler knows more about.
fn check_special(tcx: &TyCtxt<'_>, imp: DefId, header: &hir::ImplItem, tr: TraitRef) {
    if has_attr(tcx, tr.def, "rustc_deny_explicit_impl")
        && krate(tcx, tr.def) != krate(tcx, imp)
        && !tcx.hir.has_feature_for(imp, "rustc_attrs")
    {
        let name = tcx.hir.name(tr.def);
        let is_unsize = Some(tr.def) == tcx.lang_item("unsize");
        tcx.emit(
            Diag::error(format!(
                "explicit impls for the `{name}` trait are not permitted"
            ))
            .code(if is_unsize { "E0328" } else { "E0322" })
            .span(
                header_span(tcx, imp),
                format!("impl of `{name}` not allowed"),
            ),
        );
        return;
    }
    if header.negative {
        return;
    }
    if Some(tr.def) == tcx.lang_item("copy") {
        check_copy(tcx, imp, header, tr.self_ty());
    } else if Some(tr.def) == tcx.lang_item("drop") {
        check_drop(tcx, imp, header, tr.self_ty());
    }
}

fn check_copy(tcx: &TyCtxt<'_>, imp: DefId, header: &hir::ImplItem, self_ty: Ty) {
    let span = match *self_ty.kind() {
        // Derived.
        TyKind::Adt(def, _) if tcx.hir.item(imp).span.ctxt != tcx.hir.span(def).ctxt => tcx
            .hir
            .get_item(def)
            .map_or(header.self_ty.span, |item| item.name_span),
        _ => header.self_ty.span,
    };
    let refused = "the trait `Copy` cannot be implemented for this type";
    let TyKind::Adt(def, args) = *self_ty.kind() else {
        // Those of the standard library for simple types are in core itself.
        if krate(tcx, imp) != tcx.lang_item("copy").map_or(0, |copy| krate(tcx, copy)) {
            tcx.emit(
                Diag::error(refused)
                    .code("E0206")
                    .span(span, "type is not a structure or enumeration"),
            );
        }
        return;
    };
    if tcx.has_drop_impl(def) {
        tcx.emit(
            Diag::error(format!(
                "the trait `Copy` cannot be implemented for type `{}`; the type has a destructor",
                type_name(tcx, self_ty)
            ))
            .code("E0184")
            .span(span, "`Copy` not allowed on types with destructors"),
        );
        return;
    }
    let Some(copy) = tcx.lang_item("copy") else {
        return;
    };
    let env = Env::of(tcx, imp);
    let mut diag: Option<Diag> = None;
    for (field, declared) in fields(tcx, def) {
        let ty = env.normalize(field.subst(args));
        if ty.has_errors() || ty.has_infer() {
            continue;
        }
        let goal = Predicate::Trait(TraitRef::new(copy, Args::from_tys(&[ty])));
        if eval(tcx, &env.env, goal) == Eval::Fails {
            let base = diag.unwrap_or_else(|| Diag::error(refused).code("E0204").span(span, ""));
            diag = Some(base.label(declared, "this field does not implement `Copy`"));
        }
    }
    if let Some(diag) = diag {
        tcx.emit(diag);
    }
}

/// The fields of a type, with where they're declared.
pub(super) fn fields(tcx: &TyCtxt<'_>, def: DefId) -> Vec<(Ty, Span)> {
    let adt = tcx.adt_def(def);
    (adt.variants.iter())
        .flat_map(|variant| variant.fields.iter())
        .map(|field| (field.ty, field.span))
        .collect()
}

fn check_drop(tcx: &TyCtxt<'_>, imp: DefId, header: &hir::ImplItem, self_ty: Ty) {
    let TyKind::Adt(def, args) = *self_ty.kind() else {
        tcx.emit(
            Diag::error(
                "the `Drop` trait may only be implemented for local structs, enums, and unions",
            )
            .code("E0120")
            .span(
                header.self_ty.span,
                "must be a struct, enum, or union in the current crate",
            ),
        );
        return;
    };
    let what = match tcx.hir.def_kind(def) {
        DefKind::Enum => "enum",
        DefKind::Union => "union",
        _ => "struct",
    };
    // Each argument is another parameter of the impl.
    let identity = tcx.identity_args(def);
    let mut params: Vec<Option<GenericArg>> = Vec::new();
    for (arg, own) in args.as_slice().iter().zip(identity.as_slice()) {
        let index = match *arg {
            GenericArg::Ty(ty) => match *ty.kind() {
                TyKind::Param(index, _) => Some(index as usize),
                _ => None,
            },
            GenericArg::Const(value) => match value.kind() {
                ConstKind::Param(index, _) => Some(index as usize),
                ConstKind::Value(_) => None,
                _ => return,
            },
        };
        let free = index.filter(|&index| params.get(index).is_none_or(Option::is_none));
        let Some(index) = free else {
            let mut diag = Diag::error("`Drop` impls cannot be specialized")
                .code("E0366")
                .span(header_span(tcx, imp), "");
            diag = match index {
                Some(_) => diag.note(format!(
                    "`{}` is mentioned multiple times",
                    arg_name(tcx, *arg)
                )),
                None => diag.note(format!(
                    "`{}` is not a generic parameter",
                    arg_name(tcx, *arg)
                )),
            };
            tcx.emit(diag.label(
                header_span(tcx, def),
                format!(
                    "use the same sequence of generic lifetime, type and const parameters as the \
                     {what} definition"
                ),
            ));
            return;
        };
        if params.len() <= index {
            params.resize(index + 1, None);
        }
        params[index] = Some(*own);
    }
    let count = tcx.identity_args(imp).len();
    if params.len() != count || params.iter().any(Option::is_none) {
        return;
    }
    let params: Vec<GenericArg> = params.into_iter().flatten().collect();
    let params = Args::new(&params);
    let env = ParamEnv::for_item(tcx, def);
    for predicate in tcx.predicates_of(imp).iter() {
        let Predicate::Trait(_) = predicate else {
            continue;
        };
        if eval(tcx, &env, predicate.subst(params)) != Eval::Fails {
            continue;
        }
        let span = super::impls::bound_span(&header.generics, *predicate)
            .unwrap_or_else(|| header_span(tcx, imp));
        tcx.emit(
            Diag::error(format!(
                "`Drop` impl requires `{}` but the {what} it is implemented for does not",
                pred_name(tcx, *predicate)
            ))
            .code("E0367")
            .span(span, "")
            .label(
                header_span(tcx, def),
                "the implementor must specify the same requirement",
            ),
        );
        return;
    }
}

fn arg_name(tcx: &TyCtxt<'_>, arg: GenericArg) -> String {
    match arg {
        GenericArg::Ty(ty) => type_name(tcx, ty),
        GenericArg::Const(value) => crate::print::const_to_string(value),
    }
}

/// Whether a bound can hold for some lifetimes only: it names a reference or something with
/// lifetimes of its own.
fn has_lifetimes(ty: Ty) -> bool {
    let mut found = false;
    ty.walk(&mut |ty| {
        found |= matches!(
            ty.kind(),
            TyKind::Ref(..) | TyKind::FnPtr(_) | TyKind::Dynamic(_)
        );
    });
    found
}

/// Function pointers and trait objects can differ in lifetimes only, which aren't known here.
fn hides_lifetimes(ty: Ty) -> bool {
    let mut found = matches!(ty.kind(), TyKind::FnPtr(_) | TyKind::Dynamic(_));
    if !found {
        ty.for_each_child(&mut |child| {
            if let GenericArg::Ty(ty) = child {
                found = found || hides_lifetimes(ty);
            }
        });
    }
    found
}

fn args_hide_lifetimes(args: Args) -> bool {
    (args.as_slice().iter()).any(|arg| matches!(arg, GenericArg::Ty(ty) if hides_lifetimes(*ty)))
}

fn has_opaque(args: Args) -> bool {
    let mut found = false;
    args.walk_tys(&mut |ty| found |= matches!(ty.kind(), TyKind::Alias(AliasKind::Opaque, _)));
    found
}

/// Whether two impls are for the same types in some case, with the arguments of the first then.
fn overlap(tcx: &TyCtxt<'_>, a: (DefId, Args), b: (DefId, Args)) -> Option<Args> {
    if may_differ(a.1, b.1) || args_hide_lifetimes(a.1) && args_hide_lifetimes(b.1) {
        return None;
    }
    if [a.1, b.1]
        .iter()
        .any(|args| args.flags() & flags::HAS_ERROR != 0 || has_opaque(*args))
    {
        return None;
    }
    let env = ParamEnv::of_predicates(tcx, None, Vec::new());
    let infcx = InferCtxt::new(tcx);
    let mut solver = Solver::new(tcx, &infcx, &env, &NoClosures);
    // Negative impls say more there.
    if !tcx.hir.has_feature_for(a.0, "with_negative_coherence") {
        solver = solver.comparing(krate(tcx, a.0));
    }
    solver.limit(20_000);
    let (own, other) = (solver.fresh_args(a.0), solver.fresh_args(b.0));
    let mut pending = Vec::new();
    let mut header = |args: Args, fresh: Args| {
        let args: Vec<GenericArg> = (args.subst(fresh).as_slice().iter())
            .map(|arg| match *arg {
                GenericArg::Ty(ty) => GenericArg::Ty(solver.normalize(ty, &mut pending)),
                value => value,
            })
            .collect();
        Args::new(&args)
    };
    let (first, second) = (header(a.1, own), header(b.1, other));
    infcx.unify_args(first, second).ok()?;
    let bounds = |imp: DefId, args: Args| {
        (tcx.predicates_of(imp).iter())
            .filter(|predicate| {
                matches!(predicate, Predicate::Trait(_) | Predicate::Projection(..))
            })
            .map(|predicate| predicate.subst(args))
            .collect::<Vec<_>>()
    };
    let mut goals = pending;
    goals.extend(bounds(a.0, own));
    goals.extend(bounds(b.0, other));
    let is_special = args_hide_lifetimes(a.1) || args_hide_lifetimes(b.1);
    let depends_on_lifetimes = goals.iter().any(|goal| match *goal {
        Predicate::Trait(tr) if Some(tr.def) == tcx.common_lang.sized => false,
        Predicate::Trait(tr) => {
            is_special
                || (tr.args.as_slice().iter())
                    .any(|arg| matches!(arg, GenericArg::Ty(ty) if has_lifetimes(*ty)))
        }
        _ => is_special,
    });
    if depends_on_lifetimes {
        return None;
    }
    solver.solve_now(goals.clone());
    let excluded = |goal: Predicate| solver.evaluate(goal) == Eval::Fails;
    if goals.into_iter().any(excluded) || solver.is_exhausted() {
        return None;
    }
    let args: Vec<GenericArg> = (first.as_slice().iter())
        .map(|arg| match *arg {
            GenericArg::Ty(ty) => GenericArg::Ty(infcx.resolve_vars(ty)),
            value => value,
        })
        .collect();
    let args = Args::new(&args);
    (args.flags() & flags::HAS_ERROR == 0).then_some(args)
}

/// Whether no other impl is in the way.
fn check_overlap(tcx: &TyCtxt<'_>, imp: DefId, header: &hir::ImplItem, tr: TraitRef) -> bool {
    if has_attr(tcx, tr.def, "marker") || has_attr(tcx, imp, "rustc_reservation_impl") {
        return true;
    }
    let Some(table) = tcx.trait_impl_table(tr.def) else {
        return true;
    };
    let mut alone = true;
    if let TyKind::Dynamic(object) = tr.self_ty().kind()
        && (object.principal()).is_some_and(|(def, _)| def == tr.def)
    {
        let (object, name) = (type_name(tcx, tr.self_ty()), def_name(tcx, tr.def));
        tcx.emit(
            Diag::error(format!(
                "the object type `{object}` automatically implements the trait `{name}`"
            ))
            .code("E0371")
            .span(
                header_span(tcx, imp),
                format!("`{object}` automatically implements trait `{name}`"),
            ),
        );
        return false;
    }
    let specialized = |def: DefId| {
        // A macro's items can use features that the crate can't.
        tcx.hir.span(def).ctxt != urc_span::SyntaxContext::ROOT
            || ["specialization", "min_specialization"]
                .iter()
                .any(|feature| tcx.hir.has_feature_for(def, feature))
    };
    let has_alias = |args: Args| args.flags() & flags::HAS_ALIAS != 0;
    let mut check = |other: DefId| {
        // Of two impls being checked, the later one is wrong.
        if other == imp
            || tcx.is_validated(other) && other > imp
            || !tcx.hir.impl_visible_from(other, imp)
        {
            return;
        }
        let Some(other_ref) = tcx.impl_trait_ref(other) else {
            return;
        };
        if other_ref.args.len() != tr.args.len() || has_attr(tcx, other, "rustc_reservation_impl") {
            return;
        }
        let other_negative = matches!(
            tcx.hir.get_item(other).map(|item| &item.kind),
            Some(ItemKind::Impl(other)) if other.negative
        );
        if header.negative && other_negative {
            return;
        }
        let Some(args) = overlap(tcx, (imp, tr.args), (other, other_ref.args)) else {
            return;
        };
        // Those that are for the same types aren't more special than one another.
        let specializes = |a, b| tcx.impl_specializes(a, b) && !tcx.impl_specializes(b, a);
        if specialized(imp) && specializes(imp, other)
            || specialized(other) && specializes(other, imp)
            || (specialized(imp) || krate(tcx, other) == krate(tcx, imp) && specialized(other))
                && (has_alias(tr.args) || has_alias(other_ref.args))
        {
            return;
        }
        let shared = TraitRef::new(tr.def, args);
        let rest = pred_name(tcx, Predicate::Trait(shared));
        let self_ty = type_name(tcx, shared.self_ty());
        let name = rest
            .strip_prefix(&format!("{self_ty}: "))
            .unwrap_or(&rest)
            .to_owned();
        let of_type = if matches!(shared.self_ty().kind(), TyKind::Infer(_)) {
            String::new()
        } else {
            format!(" for type `{self_ty}`")
        };
        let mut diag = if header.negative != other_negative {
            Diag::error(format!(
                "found both positive and negative implementation of trait `{name}`{of_type}:"
            ))
            .code("E0751")
            .span(
                header_span(tcx, imp),
                if header.negative {
                    "negative implementation here"
                } else {
                    "positive implementation here"
                },
            )
        } else {
            let label = if of_type.is_empty() {
                "conflicting implementation".to_owned()
            } else {
                format!("conflicting implementation for `{self_ty}`")
            };
            Diag::error(format!(
                "conflicting implementations of trait `{name}`{of_type}"
            ))
            .code("E0119")
            .span(header_span(tcx, imp), label)
        };
        if tcx.hir.is_checked(other) {
            diag = diag.label(
                header_span(tcx, other),
                match (header.negative != other_negative, other_negative) {
                    (false, _) => "first implementation here",
                    (_, true) => "negative implementation here",
                    _ => "positive implementation here",
                },
            );
        } else {
            let crate_ = tcx.hir.def_path(other);
            let crate_ = crate_.split("::").next().unwrap_or_default();
            diag = diag.note(format!(
                "conflicting implementation in crate `{crate_}`:\n- impl {} for {};",
                pred_name(tcx, Predicate::Trait(other_ref))
                    .split_once(": ")
                    .map_or_else(String::new, |(_, name)| name.to_owned()),
                type_name(tcx, other_ref.self_ty())
            ));
        }
        alone = false;
        tcx.emit(diag);
    };
    match crate::collect::simplify(tr.self_ty()) {
        Some(shape) => {
            let same = table.non_blanket.get(&shape).into_iter().flatten();
            for &other in same.chain(&table.blanket) {
                check(other);
            }
        }
        None => {
            for &other in &table.all {
                check(other);
            }
        }
    }
    alone
}

/// Two impls of a type with an item of the same name.
pub(super) fn check_inherent_overlap(tcx: &TyCtxt<'_>, impls: &[DefId]) {
    let mut found: FxHashMap<(DefId, Symbol, bool), Vec<(DefId, DefId)>> = FxHashMap::default();
    for &imp in impls {
        let Some(ItemKind::Impl(header)) = tcx.hir.get_item(imp).map(|item| &item.kind) else {
            continue;
        };
        if header.of_trait.is_some() || !tcx.is_validated(imp) {
            continue;
        }
        let self_ty = tcx.type_of(imp);
        let TyKind::Adt(adt, _) = *self_ty.kind() else {
            continue;
        };
        for &item in &header.items {
            let kind = tcx.hir.def_kind(item);
            let value = match kind {
                DefKind::AssocFn | DefKind::AssocConst => true,
                DefKind::AssocTy => false,
                _ => continue,
            };
            let name = tcx.hir.name(item);
            if name.as_str() == "_" {
                continue;
            }
            let same = found.entry((adt, name, value)).or_default();
            for &(other_imp, other) in same.iter() {
                // Macros can name items the same without them being so.
                if tcx.hir.span(other).ctxt != tcx.hir.span(item).ctxt {
                    continue;
                }
                let args = |imp: DefId| Args::from_tys(&[tcx.type_of(imp)]);
                if other_imp != imp
                    && overlap(tcx, (imp, args(imp)), (other_imp, args(other_imp))).is_none()
                {
                    continue;
                }
                let (wrong, first) = if other_imp == imp {
                    (item, other)
                } else {
                    (other, item)
                };
                tcx.emit(
                    Diag::error(format!("duplicate definitions with name `{name}`"))
                        .code("E0592")
                        .span(
                            super::impls::item_span(tcx, wrong),
                            format!("duplicate definitions for `{name}`"),
                        )
                        .label(
                            super::impls::item_span(tcx, first),
                            format!("other definition for `{name}`"),
                        ),
                );
            }
            same.push((imp, item));
        }
    }
}
