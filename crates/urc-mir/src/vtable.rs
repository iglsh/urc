//! Shared ordering of urc's trait-object method slots. This is an internal
//! ABI, used by both table construction and indirect method calls.
use urc_hir::{DefId, ItemKind};
use urc_ty::{Args, ExistentialPredicate, GenericArg, PredList, Predicate, TraitRef, Ty, TyCtxt};

pub const HEADER_WORDS: usize = 3;

/// The traits of an object and their supertraits, about `self_ty`.
fn traits(tcx: &TyCtxt<'_>, self_ty: Ty, object: PredList) -> Vec<TraitRef> {
    let mut all = Vec::new();
    for predicate in object.as_slice() {
        if let ExistentialPredicate::Trait { def, args } = *predicate {
            let mut full = vec![GenericArg::Ty(self_ty)];
            full.extend_from_slice(args.as_slice());
            all.push(Predicate::Trait(TraitRef::new(def, Args::new(&full))));
        }
    }
    urc_ty::traits::elaborate(tcx, &mut all);
    let mut out: Vec<TraitRef> = Vec::new();
    for predicate in all {
        // `trait A: B<Item: C>` says something about another type, too.
        if let Predicate::Trait(tr) = predicate
            && tr.self_ty() == self_ty
        {
            // `trait A: B<()> + B<<() as C>::D>` can be one supertrait or two.
            let args: Vec<_> = (tr.args.as_slice().iter())
                .map(|&argument| match argument {
                    GenericArg::Ty(ty) if ty != self_ty => {
                        GenericArg::Ty(crate::normalize_erasing(tcx, ty))
                    }
                    _ => argument,
                })
                .collect();
            let tr = TraitRef::new(tr.def, Args::new(&args));
            if !out.contains(&tr) {
                out.push(tr);
            }
        }
    }
    out
}

/// Tables for supertrait upcasts follow the method slots. Keep their ordering
/// independent of the concrete implementor so erased pointers can find them.
pub fn upcasts(tcx: &TyCtxt<'_>, object: PredList) -> Vec<PredList> {
    let Some((principal, _)) = object.principal() else {
        return Vec::new();
    };
    let is_auto = |def| {
        let item = tcx.hir.get_item(def).map(|item| &item.kind);
        matches!(item, Some(ItemKind::Trait(t)) if t.is_auto)
    };
    let self_ty = Ty::new(urc_ty::TyKind::Dynamic(object));
    traits(tcx, self_ty, object)
        .into_iter()
        .filter(|tr| tr.def != principal && !is_auto(tr.def))
        .map(|tr| {
            PredList::new(&[ExistentialPredicate::Trait {
                def: tr.def,
                args: Args::new(&tr.args.as_slice()[1..]),
            }])
        })
        .collect()
}

/// The slot of a method: that of `def` for the trait's arguments in `args`.
pub fn slot(tcx: &TyCtxt<'_>, object: PredList, def: DefId, args: Args) -> Option<usize> {
    let methods = methods(tcx, args.ty(0), object);
    methods.iter().position(|(method, trait_args)| {
        *method == def && args.as_slice().starts_with(trait_args.as_slice())
    })
}

pub fn methods(tcx: &TyCtxt<'_>, self_ty: Ty, object: PredList) -> Vec<(DefId, Args)> {
    let mut out = Vec::new();
    for tr in traits(tcx, self_ty, object) {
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
            if !sized_self {
                out.push((def, tr.args));
            }
        }
    }
    out
}
