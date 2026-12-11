//! Shared ordering of urc's trait-object method slots. This is an internal
//! ABI, used by both table construction and indirect method calls.
use urc_hir::{DefId, ItemKind};
use urc_ty::{Args, ExistentialPredicate, GenericArg, PredList, Predicate, TraitRef, Ty, TyCtxt};

pub const HEADER_WORDS: usize = 3;

/// Tables for supertrait upcasts follow the method slots. Keep their ordering
/// independent of the concrete implementor so erased pointers can find them.
pub fn upcasts(tcx: &TyCtxt<'_>, object: PredList) -> Vec<PredList> {
    let Some((principal, args)) = object.principal() else {
        return Vec::new();
    };
    let mut full = vec![GenericArg::Ty(Ty::new(urc_ty::TyKind::Dynamic(object)))];
    full.extend_from_slice(args.as_slice());
    let mut traits = vec![Predicate::Trait(TraitRef::new(principal, Args::new(&full)))];
    urc_ty::traits::elaborate(tcx, &mut traits);
    traits.into_iter().filter_map(|predicate| {
        let Predicate::Trait(tr) = predicate else { return None };
        if tr.def == principal
            || matches!(tcx.hir.get_item(tr.def).map(|item| &item.kind), Some(ItemKind::Trait(t)) if t.is_auto)
        {
            return None;
        }
        Some(PredList::new(&[ExistentialPredicate::Trait {
            def: tr.def,
            args: Args::new(&tr.args.as_slice()[1..]),
        }]))
    }).collect()
}

pub fn methods(tcx: &TyCtxt<'_>, self_ty: Ty, object: PredList) -> Vec<(DefId, Args)> {
    let mut traits = Vec::new();
    for p in object.as_slice() {
        if let ExistentialPredicate::Trait { def, args } = *p {
            let mut full = vec![GenericArg::Ty(self_ty)];
            full.extend_from_slice(args.as_slice());
            traits.push(Predicate::Trait(TraitRef::new(def, Args::new(&full))));
        }
    }
    urc_ty::traits::elaborate(tcx, &mut traits);
    let mut out = Vec::new();
    for predicate in traits {
        let Predicate::Trait(tr) = predicate else {
            continue;
        };
        for &def in tcx.assoc_items(tr.def) {
            let Some(item) = tcx.hir.get_item(def) else {
                continue;
            };
            let ItemKind::Fn(f) = &item.kind else {
                continue;
            };
            if !f.sig.has_self || tcx.generics_of(def).count() != tcx.generics_of(tr.def).count() {
                continue;
            }
            let sized_self = tcx.predicates_of(def).iter().any(|p| matches!(p,
                Predicate::Trait(bound) if Some(bound.def)==tcx.lang_item("sized") && matches!(bound.self_ty().kind(),urc_ty::TyKind::Param(0,_))));
            if !sized_self && !out.iter().any(|(d, _)| *d == def) {
                out.push((def, tr.args));
            }
        }
    }
    out
}
