//! Whether types that items name can be: their bounds hold, what has to be sized is, and
//! trait objects are of traits that allow it.

use super::{Env, def_name, eval, pred_name, type_name};
use crate::TyCtxt;
use crate::infer::InferCtxt;
use crate::traits::{Eval, NoClosures, Solver};
use crate::ty::*;
use std::sync::RwLock;
use urc_hir as hir;
use urc_hir::{BodyId, DefId, DefKind, ItemKind};
use urc_span::{Diag, FxHashMap, FxHashSet, Span, kw};

/// What's known for all items.
#[derive(Default)]
pub(crate) struct Known {
    /// Predicates without parameters that hold.
    holds: RwLock<FxHashSet<Predicate>>,
    /// Why a trait has no trait objects, if it doesn't.
    objects: RwLock<FxHashMap<DefId, Option<Violation>>>,
}

#[derive(Clone)]
struct Violation {
    span: Span,
    why: String,
    of: DefId,
}

struct Checker<'a, 'h> {
    env: Env<'a, 'h>,
    /// What was looked at already.
    seen: FxHashSet<Predicate>,
    types: FxHashSet<Ty>,
    /// One error for a place is enough.
    reported: bool,
    /// The type being looked at, as written.
    written: Option<&'h hir::Ty>,
}

pub(super) fn check<'h>(tcx: &TyCtxt<'h>, item: &'h hir::Item) {
    let def = item.def;
    // A trait alias has no meaning of its own, nor does that of a type.
    if matches!(
        item.kind,
        ItemKind::Other
            | ItemKind::ForeignTy
            | ItemKind::TraitAlias { .. }
            | ItemKind::GlobalAsm(_)
    ) {
        return;
    }
    let mut checker = Checker::new(tcx, def);
    match &item.kind {
        ItemKind::Fn(f) => {
            let sig = tcx.fn_sig(def);
            let any_size = tcx.hir.has_feature_for(def, "unsized_fn_params");
            for (i, &ty) in sig.inputs().iter().enumerate() {
                let Some(written) = f.sig.inputs.get(i) else {
                    break;
                };
                checker.reported = false;
                checker.check_written(ty, written);
                if f.body.is_some() && !any_size {
                    checker.sized(ty, written.span, Place::Parameter);
                }
            }
            checker.reported = false;
            if let Some(written) = &f.sig.output {
                checker.check_written(sig.output(), written);
                if f.body.is_some() {
                    checker.sized(sig.output(), written.span, Place::Return);
                }
            }
            checker.bounds(&f.generics, def);
        }
        ItemKind::Const { ty, generics, body } => {
            let own = tcx.type_of(def);
            checker.check_written(own, ty);
            if body.is_some() {
                checker.sized(own, ty.span, Place::Other);
            }
            checker.bounds(generics, def);
        }
        ItemKind::Static {
            ty,
            mutable,
            foreign,
            ..
        } => {
            let own = tcx.type_of(def);
            checker.check_written(own, ty);
            if !foreign {
                checker.sized(own, ty.span, Place::Other);
            }
            if !mutable
                && !foreign
                && !item.attrs.thread_local
                && let Some(sync) = tcx.lang_item("sync")
            {
                let goal = Predicate::Trait(TraitRef::new(sync, Args::from_tys(&[own])));
                checker.require(goal, ty.span, || {
                    "shared static variables must have a type that implements `Sync`".to_owned()
                });
            }
        }
        ItemKind::Struct { data, generics } => {
            checker.fields(data, def, true);
            checker.bounds(generics, def);
        }
        ItemKind::Union { data, generics } => {
            checker.fields(data, def, false);
            checker.bounds(generics, def);
        }
        ItemKind::Enum { variants, generics } => {
            for variant in variants {
                checker.fields(&variant.data, def, false);
            }
            checker.bounds(generics, def);
        }
        ItemKind::Trait(item) => {
            checker.bounds(&item.generics, def);
            checker.supertraits(&item.supertraits, def);
        }
        ItemKind::Impl(header) => checker.header(def, header),
        ItemKind::TyAlias { ty: Some(ty), .. } if tcx.hir.def_kind(def) == DefKind::AssocTy => {
            checker.assoc_type(def, ty);
        }
        _ => {}
    }
}

/// What a type that has no size is of.
#[derive(Clone, Copy, PartialEq)]
enum Place {
    Parameter,
    Return,
    Field,
    Other,
}

impl<'a, 'h> Checker<'a, 'h> {
    fn new(tcx: &'a TyCtxt<'h>, def: DefId) -> Self {
        Checker {
            env: Env::of(tcx, def),
            seen: FxHashSet::default(),
            types: FxHashSet::default(),
            reported: false,
            written: None,
        }
    }

    /// Where the written type is one that `matches`, else all of it.
    fn place(&self, span: Span, matches: &dyn Fn(&hir::Ty) -> bool) -> Span {
        (self.written.filter(|written| written.span == span))
            .and_then(|written| find(written, matches))
            .unwrap_or(span)
    }

    /// Whether something isn't so for sure.
    fn fails(&mut self, goal: Predicate) -> bool {
        let tcx = self.env.tcx;
        if is_obvious(tcx, goal) || !self.seen.insert(goal) {
            return false;
        }
        let args = match goal {
            Predicate::Trait(tr) => tr.args,
            _ => return false,
        };
        if args.flags() & (flags::HAS_ERROR | flags::HAS_INFER) != 0 {
            return false;
        }
        let normal: Vec<GenericArg> = (args.as_slice().iter())
            .map(|arg| match *arg {
                GenericArg::Ty(ty) => GenericArg::Ty(self.env.normalize(ty)),
                value => value,
            })
            .collect();
        let normal = Args::new(&normal);
        if normal.flags() & (flags::HAS_ERROR | flags::HAS_INFER) != 0 {
            return false;
        }
        let goal = match goal {
            Predicate::Trait(tr) => Predicate::Trait(TraitRef::new(tr.def, normal)),
            goal => goal,
        };
        if is_obvious(tcx, goal) {
            return false;
        }
        // `fn(&())` can be another type for each lifetime, with implementations for one.
        if normal.flags() & flags::HAS_ALIAS != 0 && normal.flags() & flags::HAS_PARAMS == 0 {
            return false;
        }
        let closed = normal.flags() == 0;
        if closed && tcx.known.holds.read().unwrap().contains(&goal) {
            return false;
        }
        match eval(tcx, &self.env.env, goal) {
            Eval::Fails => true,
            Eval::Holds if closed && self.env.env.preds.is_empty() => {
                tcx.known.holds.write().unwrap().insert(goal);
                false
            }
            _ => false,
        }
    }

    /// Reports a bound that doesn't hold. The note is only written for an error: naming a
    /// definition looks through all others.
    fn require(&mut self, goal: Predicate, span: Span, note: impl FnOnce() -> String) {
        if self.reported || !self.fails(goal) {
            return;
        }
        let Predicate::Trait(tr) = goal else {
            return;
        };
        self.reported = true;
        let tr = TraitRef::new(
            tr.def,
            Args::new(
                &(tr.args.as_slice().iter())
                    .map(|arg| match *arg {
                        GenericArg::Ty(ty) => GenericArg::Ty(self.env.normalize(ty)),
                        value => value,
                    })
                    .collect::<Vec<_>>(),
            ),
        );
        let mut diag = unsatisfied(self.env.tcx, self.cause(tr), span);
        let note = note();
        if !note.is_empty() {
            diag = diag.note(note);
        }
        self.env.tcx.emit(diag);
    }

    /// The bound that an impl asks for and that is the reason for the failure.
    fn cause(&self, mut tr: TraitRef) -> TraitRef {
        let tcx = self.env.tcx;
        for _ in 0..8 {
            let mut only = None;
            let mut count = 0;
            tcx.for_each_relevant_impl(tr.def, tr.self_ty(), |imp| {
                let Some(header) = tcx.impl_trait_ref(imp) else {
                    return;
                };
                if matches!(header.self_ty().kind(), TyKind::Param(..))
                    || super::may_differ(header.args, tr.args)
                {
                    return;
                }
                count += 1;
                let infcx = InferCtxt::new(tcx);
                let solver = Solver::new(tcx, &infcx, &self.env.env, &NoClosures);
                let fresh = solver.fresh_args(imp);
                if infcx.unify_args(header.args.subst(fresh), tr.args).is_err() {
                    return;
                }
                only = tcx.predicates_of(imp).iter().find_map(|predicate| {
                    let Predicate::Trait(asked) = predicate.subst(fresh) else {
                        return None;
                    };
                    let asked = infcx.resolve_trait_ref(asked);
                    (!asked.args.has_infer()
                        && solver.evaluate(Predicate::Trait(asked)) == Eval::Fails)
                        .then_some(asked)
                });
            });
            match only {
                Some(next) if count == 1 => tr = next,
                _ => break,
            }
        }
        tr
    }

    fn sized(&mut self, ty: Ty, span: Span, what: Place) {
        let Some(sized) = self.env.tcx.lang_item("sized") else {
            return;
        };
        let note = match what {
            Place::Parameter => "all function arguments must have a statically known size",
            Place::Return => "the return type of a function must have a statically known size",
            Place::Field => "only the last field of a struct may have a dynamically sized type",
            Place::Other => "",
        };
        let goal = Predicate::Trait(TraitRef::new(sized, Args::from_tys(&[ty])));
        self.require(goal, span, || note.to_owned());
    }

    fn check_written(&mut self, ty: Ty, written: &'h hir::Ty) {
        self.written = Some(written);
        self.check(ty, written.span);
        self.written = None;
    }

    /// Whether everything in a type can be there.
    fn check(&mut self, ty: Ty, span: Span) {
        if self.reported || ty.has_errors() || !self.types.insert(ty) {
            return;
        }
        let tcx = self.env.tcx;
        match *ty.kind() {
            TyKind::Adt(def, args) => {
                self.check_args(args, span);
                let place = self.place(span, &|ty| names(ty, def));
                self.holds(def, args, place);
            }
            TyKind::Alias(AliasKind::Projection, alias) => {
                let Some(trait_) = tcx.assoc_container(alias.def) else {
                    return;
                };
                let count = tcx.generics_of(trait_).count() as usize;
                if alias.args.len() >= count {
                    let of = TraitRef::new(trait_, alias.args.truncate(count));
                    self.require(Predicate::Trait(of), span, String::new);
                }
                self.check_args(alias.args, span);
            }
            TyKind::Array(item, _) | TyKind::Slice(item) => {
                self.check(item, span);
                self.sized(item, span, Place::Other);
            }
            TyKind::Tuple(items) => {
                if let [first @ .., _] = items.as_slice() {
                    for &item in first {
                        self.sized(item, span, Place::Other);
                    }
                }
                for &item in items.as_slice() {
                    self.check(item, span);
                }
            }
            TyKind::Ref(inner, _) | TyKind::RawPtr(inner, _) => self.check(inner, span),
            TyKind::Dynamic(object) => {
                if let Some((trait_, _)) = object.principal() {
                    let is_object = |ty: &hir::Ty| {
                        matches!(&ty.kind, hir::TyKind::TraitObject(bounds) if bounds.iter().any(|bound| {
                            matches!(bound, hir::GenericBound::Trait { trait_ref, .. }
                                if trait_ref.path.res == hir::Res::Def(DefKind::Trait, trait_))
                        }))
                    };
                    self.object(trait_, self.place(span, &is_object));
                }
                for predicate in object.as_slice() {
                    match *predicate {
                        // Nothing says that these have the bounds of the trait's parameters.
                        ExistentialPredicate::Trait { args, .. } => self.check_args(args, span),
                        ExistentialPredicate::Projection { term, .. } => self.check(term, span),
                        _ => {}
                    }
                }
            }
            TyKind::FnPtr(sig) => {
                for &ty in sig.inputs_and_output.as_slice() {
                    self.check(ty, span);
                }
            }
            _ => {}
        }
    }

    fn check_args(&mut self, args: Args, span: Span) {
        for arg in args.as_slice() {
            if let GenericArg::Ty(ty) = *arg {
                self.check(ty, span);
            }
        }
    }

    /// The bounds of a definition's parameters.
    fn holds(&mut self, def: DefId, args: Args, span: Span) {
        if args.is_empty() {
            return;
        }
        let tcx = self.env.tcx;
        for predicate in tcx.predicates_of(def).iter() {
            if let Predicate::Trait(_) = predicate {
                let goal = predicate.subst(args);
                let note = || match *predicate {
                    Predicate::Trait(tr) if Some(tr.def) == tcx.lang_item("sized") => format!(
                        "required by an implicit `Sized` bound in `{}`",
                        def_name(tcx, def)
                    ),
                    _ => format!("required by a bound in `{}`", def_name(tcx, def)),
                };
                self.require(goal, span, note);
            }
        }
    }

    fn object(&mut self, trait_: DefId, span: Span) {
        let tcx = self.env.tcx;
        let Some(violation) = object_violation(tcx, trait_) else {
            return;
        };
        if self.reported {
            return;
        }
        self.reported = true;
        tcx.emit(not_object(tcx, trait_, &violation, span));
    }

    fn fields(&mut self, data: &'h hir::VariantData, def: DefId, last_unsized: bool) {
        let tcx = self.env.tcx;
        let adt = tcx.adt_def(def);
        let Some(variant) = (adt.variants.iter()).find(|variant| {
            variant.fields.len() == data.fields.len() && {
                (variant.fields.iter().zip(&data.fields)).all(|(a, b)| a.span == b.span)
            }
        }) else {
            return;
        };
        for (i, (field, written)) in variant.fields.iter().zip(&data.fields).enumerate() {
            self.reported = false;
            self.check_written(field.ty, &written.ty);
            if !(last_unsized && i + 1 == data.fields.len()) {
                self.sized(field.ty, written.ty.span, Place::Field);
            }
        }
    }

    /// The types in bounds, and bounds that can't be.
    fn bounds(&mut self, generics: &hir::Generics, def: DefId) {
        if generics.predicates.is_empty() {
            return;
        }
        let tcx = self.env.tcx;
        for predicate in &generics.predicates {
            if let hir::WherePredicate::Bound { bounds, .. } = predicate {
                for bound in bounds {
                    let hir::GenericBound::Trait { trait_ref, .. } = bound else {
                        continue;
                    };
                    self.reported = false;
                    let hir::Res::Def(DefKind::Trait, of) = trait_ref.path.res else {
                        continue;
                    };
                    for predicate in tcx.predicates_of(def).iter() {
                        if let Predicate::Trait(tr) = predicate
                            && tr.def == of
                            && super::impls::bound_span(generics, *predicate)
                                == Some(trait_ref.span)
                        {
                            self.check(tr.self_ty(), trait_ref.span);
                            if tr.args.len() > 1 {
                                self.trait_args(*tr, trait_ref.span);
                            }
                        }
                    }
                }
            }
        }
    }

    /// What supertraits ask of their parameters.
    fn supertraits(&mut self, written: &[hir::GenericBound], def: DefId) {
        for predicate in self.env.tcx.predicates_of(def).iter() {
            let Predicate::Trait(tr) = predicate else {
                continue;
            };
            let bound = written.iter().find_map(|bound| match bound {
                hir::GenericBound::Trait { trait_ref, .. } => (trait_ref.path.res
                    == hir::Res::Def(DefKind::Trait, tr.def))
                .then_some(trait_ref.span),
                _ => None,
            });
            if let Some(span) = bound
                && tr.args.len() > 1
                && matches!(tr.self_ty().kind(), TyKind::Param(0, _))
            {
                self.reported = false;
                self.trait_args(*tr, span);
            }
        }
    }

    /// What a trait asks of its own parameters.
    fn trait_args(&mut self, tr: TraitRef, span: Span) {
        let tcx = self.env.tcx;
        // What a function takes can depend on lifetimes of the bound.
        if tcx.fn_trait_kind(tr.def).is_some() {
            return;
        }
        for predicate in tcx.predicates_of(tr.def).iter() {
            let Predicate::Trait(asked) = predicate else {
                continue;
            };
            // Supertraits come with the bound.
            let about_self = matches!(asked.self_ty().kind(), TyKind::Param(0, _));
            if asked.def == tr.def || about_self {
                continue;
            }
            let note = || format!("required by a bound in `{}`", def_name(tcx, tr.def));
            self.require(predicate.subst(tr.args), span, note);
        }
        for arg in &tr.args.as_slice()[1..] {
            if let GenericArg::Ty(ty) = *arg {
                self.check(ty, span);
            }
        }
    }

    fn header(&mut self, def: DefId, header: &'h hir::ImplItem) {
        let tcx = self.env.tcx;
        if header.negative {
            return;
        }
        self.check_written(tcx.type_of(def), &header.self_ty);
        self.bounds(&header.generics, def);
        self.reported = false;
        let (Some(of_trait), Some(tr)) = (&header.of_trait, tcx.impl_trait_ref(def)) else {
            return;
        };
        // What supertraits ask for has to hold by itself: their implementation may rely on this
        // one.
        let mut all = vec![tr];
        let mut next = 0;
        while let Some(&tr) = all.get(next) {
            for predicate in tcx.predicates_of(tr.def).iter() {
                let Predicate::Trait(asked) = predicate else {
                    continue;
                };
                if asked.def == tr.def {
                    continue;
                }
                let note = || format!("required by a bound in `{}`", def_name(tcx, tr.def));
                // An impl's self type is where a missing supertrait shows.
                let about_self = matches!(asked.self_ty().kind(), TyKind::Param(0, _));
                let span = if about_self {
                    header.self_ty.span
                } else {
                    of_trait.span
                };
                let goal = predicate.subst(tr.args);
                self.require(goal, span, note);
                if let Predicate::Trait(asked) = goal
                    && about_self
                    && !all.iter().any(|known| known.def == asked.def)
                {
                    all.push(asked);
                }
            }
            next += 1;
        }
        for arg in &tr.args.as_slice()[1..] {
            if let GenericArg::Ty(ty) = *arg {
                self.check(ty, of_trait.span);
            }
        }
        self.derived_eq(def, tr);
    }

    /// `derive(Eq)` has no code that would need the fields to be `Eq` as well.
    fn derived_eq(&mut self, def: DefId, tr: TraitRef) {
        let tcx = self.env.tcx;
        let is_derived =
            (tcx.hir.get_item(def)).is_some_and(|item| item.attrs.automatically_derived);
        if !is_derived || tcx.hir.name(tr.def).as_str() != "Eq" || tcx.hir.is_local(tr.def) {
            return;
        }
        let TyKind::Adt(adt, args) = *tr.self_ty().kind() else {
            return;
        };
        for field in tcx.adt_def(adt).variants.iter().flat_map(|v| &v.fields) {
            self.reported = false;
            let goal = TraitRef::new(tr.def, Args::from_tys(&[field.ty.subst(args)]));
            self.require(Predicate::Trait(goal), field.span, String::new);
        }
    }

    /// An impl's type has to have the bounds the trait declares.
    fn assoc_type(&mut self, def: DefId, written: &'h hir::Ty) {
        let tcx = self.env.tcx;
        let Some(container) = tcx.assoc_container(def) else {
            return;
        };
        let DefKind::Impl { .. } = tcx.hir.def_kind(container) else {
            return;
        };
        let ty = tcx.type_of(def);
        self.check_written(ty, written);
        let Some(tr) = tcx.impl_trait_ref(container) else {
            return;
        };
        let Some(declared) = tcx.assoc_item(tr.def, tcx.hir.name(def), false) else {
            return;
        };
        if tcx.generics_of(declared).count() - tcx.generics_of(tr.def).count()
            != tcx.generics_of(def).count() - tcx.generics_of(container).count()
        {
            return;
        }
        let Some(ItemKind::TyAlias { bounds, .. }) = tcx.hir.get_item(declared).map(|i| &i.kind)
        else {
            return;
        };
        let args = super::impls::declaration_args(tcx, tr, def, declared);
        let own = Ty::new(TyKind::Alias(
            AliasKind::Projection,
            AliasTy {
                def: declared,
                args: tcx.identity_args(declared),
                index: 0,
            },
        ));
        if !tcx.relaxes_sized(bounds) {
            self.sized(ty, written.span, Place::Other);
        }
        for predicate in tcx.item_bounds(declared).iter() {
            let Predicate::Trait(asked) = predicate else {
                continue;
            };
            if asked.self_ty() != own {
                continue;
            }
            let mut all = vec![GenericArg::Ty(ty)];
            all.extend_from_slice(&asked.args.subst(args).as_slice()[1..]);
            let goal = Predicate::Trait(TraitRef::new(asked.def, Args::new(&all)));
            self.require(goal, written.span, || {
                format!("required by a bound in `{}`", def_name(tcx, declared))
            });
        }
    }
}

fn names(ty: &hir::Ty, def: DefId) -> bool {
    matches!(&ty.kind, hir::TyKind::Path(hir::QPath::Resolved(_, path))
        if matches!(path.res, hir::Res::Def(_, of) if of == def))
}

/// The first type in a type for which `matches` holds, from the inside.
fn find(ty: &hir::Ty, matches: &dyn Fn(&hir::Ty) -> bool) -> Option<Span> {
    let in_args = |args: &hir::GenericArgs| {
        args.args.iter().find_map(|arg| match arg {
            hir::GenericArg::Type(ty) => find(ty, matches),
            _ => None,
        })
    };
    let inner = match &ty.kind {
        hir::TyKind::Ref(_, _, ty)
        | hir::TyKind::Ptr(_, ty)
        | hir::TyKind::Slice(ty)
        | hir::TyKind::Array(ty, _) => find(ty, matches),
        hir::TyKind::Tup(items) => items.iter().find_map(|ty| find(ty, matches)),
        hir::TyKind::Path(hir::QPath::Resolved(_, path)) => {
            (path.segments.iter()).find_map(|segment| segment.args.as_deref().and_then(in_args))
        }
        _ => None,
    };
    inner.or_else(|| matches(ty).then_some(ty.span))
}

/// Simple types have a size.
fn is_obvious(tcx: &TyCtxt<'_>, goal: Predicate) -> bool {
    let Predicate::Trait(tr) = goal else {
        return true;
    };
    match tr.self_ty().kind() {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Ref(..)
        | TyKind::RawPtr(..)
        | TyKind::FnPtr(_)
        | TyKind::Never
        | TyKind::Array(..) => Some(tr.def) == tcx.common_lang.sized,
        _ => false,
    }
}

/// The error for a bound that doesn't hold.
pub(super) fn unsatisfied(tcx: &TyCtxt<'_>, tr: TraitRef, span: Span) -> Diag {
    let name = type_name(tcx, tr.self_ty());
    let trait_ = def_name(tcx, tr.def);
    let diag =
        |message: String, label: String| Diag::error(message).code("E0277").span(span, label);
    if Some(tr.def) == tcx.lang_item("sized") {
        return diag(
            format!("the size for values of type `{name}` cannot be known at compilation time"),
            "doesn't have a size known at compile-time".to_owned(),
        )
        .help(format!("the trait `Sized` is not implemented for `{name}`"));
    }
    if !tcx.hir.is_local(tr.def) {
        let how = match tcx.hir.name(tr.def).as_str() {
            "Send" => Some("sent"),
            "Sync" => Some("shared"),
            _ => None,
        };
        if let Some(how) = how {
            return diag(
                format!("`{name}` cannot be {how} between threads safely"),
                format!("`{name}` cannot be {how} between threads safely"),
            )
            .help(format!(
                "the trait `{trait_}` is not implemented for `{name}`"
            ));
        }
        match tcx.def_path(tr.def).as_str() {
            "core::fmt::Display" => {
                return diag(
                    format!("`{name}` doesn't implement `std::fmt::Display`"),
                    "unsatisfied trait bound".to_owned(),
                );
            }
            "core::fmt::Debug" => {
                return diag(
                    format!("`{name}` doesn't implement `Debug`"),
                    "unsatisfied trait bound".to_owned(),
                );
            }
            "core::iter::traits::iterator::Iterator" => {
                return diag(
                    format!("`{name}` is not an iterator"),
                    format!("`{name}` is not an iterator"),
                )
                .help(format!(
                    "the trait `Iterator` is not implemented for `{name}`"
                ));
            }
            _ => {}
        }
    }
    let bound = pred_name(tcx, Predicate::Trait(tr));
    let of = bound.strip_prefix(&format!("{name}: ")).unwrap_or(&trait_);
    let label = format!("the trait `{of}` is not implemented for `{name}`");
    diag(format!("the trait bound `{bound}` is not satisfied"), label)
}

fn not_object(tcx: &TyCtxt<'_>, trait_: DefId, violation: &Violation, span: Span) -> Diag {
    let name = def_name(tcx, trait_);
    let diag = Diag::error(format!("the trait `{name}` is not dyn compatible"))
        .code("E0038")
        .span(span, format!("`{name}` is not dyn compatible"))
        .note(
            "for a trait to be dyn compatible it needs to allow building a vtable\nfor more \
             information, visit <https://doc.rust-lang.org/reference/items/traits.html#dyn-compatibility>",
        );
    if tcx.hir.is_local(violation.of) {
        diag.label(
            violation.span,
            format!("this trait is not dyn compatible because {}", violation.why),
        )
    } else {
        diag.note(format!("it's not dyn compatible because {}", violation.why))
    }
}

/// Why there can't be objects of a trait.
fn object_violation(tcx: &TyCtxt<'_>, trait_: DefId) -> Option<Violation> {
    if let Some(known) = tcx.known.objects.read().unwrap().get(&trait_) {
        return known.clone();
    }
    // All supertraits count.
    let mut all = vec![trait_];
    let mut next = 0;
    let mut found = None;
    while let Some(&of) = all.get(next) {
        next += 1;
        found = found.or_else(|| own_violation(tcx, of));
        for predicate in tcx.predicates_of(of).iter() {
            if let Predicate::Trait(tr) = predicate
                && matches!(tr.self_ty().kind(), TyKind::Param(0, _))
                && !all.contains(&tr.def)
            {
                all.push(tr.def);
            }
        }
    }
    tcx.known
        .objects
        .write()
        .unwrap()
        .insert(trait_, found.clone());
    found
}

/// Whether a type names the implementing type, other than as `Self::Assoc`.
fn names_self(ty: Ty) -> bool {
    match *ty.kind() {
        TyKind::Param(0, name) => name == kw::SelfUpper,
        TyKind::Alias(AliasKind::Projection, alias) => {
            (alias.args.as_slice().iter().skip(1))
                .any(|arg| matches!(arg, GenericArg::Ty(ty) if names_self(*ty)))
                || matches!(alias.args.as_slice().first(), Some(GenericArg::Ty(ty))
                    if !matches!(ty.kind(), TyKind::Param(..)) && names_self(*ty))
        }
        _ => {
            let mut found = false;
            ty.for_each_child(&mut |child| {
                if let GenericArg::Ty(ty) = child {
                    found = found || names_self(ty);
                }
            });
            found
        }
    }
}

/// Whether what implements a trait is `Sized`.
fn is_sized_trait(tcx: &TyCtxt<'_>, trait_: DefId, seen: &mut Vec<DefId>) -> bool {
    if seen.contains(&trait_) {
        return false;
    }
    seen.push(trait_);
    let sized = tcx.lang_item("sized");
    (tcx.predicates_of(trait_).iter()).any(|predicate| match predicate {
        Predicate::Trait(tr) if matches!(tr.self_ty().kind(), TyKind::Param(0, _)) => {
            Some(tr.def) == sized || is_sized_trait(tcx, tr.def, seen)
        }
        _ => false,
    })
}

fn own_violation(tcx: &TyCtxt<'_>, trait_: DefId) -> Option<Violation> {
    let item = tcx.hir.get_item(trait_)?;
    let ItemKind::Trait(declared) = &item.kind else {
        return None;
    };
    let violation = |span: Span, why: String| {
        Some(Violation {
            span,
            why,
            of: trait_,
        })
    };
    let sized = tcx.lang_item("sized")?;
    let self_ty = Ty::param(0, kw::SelfUpper);
    let self_sized = Predicate::Trait(TraitRef::new(sized, Args::from_tys(&[self_ty])));
    let predicates = tcx.predicates_of(trait_);
    if predicates.contains(&self_sized) {
        return violation(item.name_span, "it requires `Self: Sized`".to_owned());
    }
    for predicate in predicates.iter() {
        if let Predicate::Trait(tr) = predicate
            && tr.def != trait_
            && tr.self_ty() == self_ty
            && (tr.args.as_slice().iter().skip(1))
                .any(|arg| matches!(arg, GenericArg::Ty(ty) if names_self(*ty)))
        {
            return violation(
                item.name_span,
                "it uses `Self` as a type parameter".to_owned(),
            );
        }
    }
    for &def in &declared.items {
        if tcx.hir.def_kind(def) == DefKind::Mod {
            continue;
        }
        let Some(item) = tcx.hir.get_item(def) else {
            continue;
        };
        let name = item.name;
        let own = tcx.predicates_of(def);
        // `where Self: Clone` says so too.
        let only_sized = own.iter().skip(predicates.len()).any(|own| match own {
            Predicate::Trait(tr) if tr.self_ty() == self_ty => {
                *own == self_sized || is_sized_trait(tcx, tr.def, &mut Vec::new())
            }
            _ => false,
        });
        if only_sized {
            continue;
        }
        match &item.kind {
            ItemKind::Const { .. } => {
                return violation(
                    item.name_span,
                    format!("it contains associated const `{name}`"),
                );
            }
            ItemKind::TyAlias { generics, .. }
                if !generics.lifetimes.is_empty() || !generics.params.is_empty() =>
            {
                return violation(
                    item.name_span,
                    format!("it contains generic associated type `{name}`"),
                );
            }
            ItemKind::Fn(f) => {
                if !f.sig.has_self {
                    return violation(
                        item.name_span,
                        format!("associated function `{name}` has no `self` parameter"),
                    );
                }
                let sig = tcx.fn_sig(def);
                for (i, &ty) in sig.inputs().iter().enumerate().skip(1) {
                    if names_self(ty) {
                        let span = f.sig.inputs.get(i).map_or(item.name_span, |ty| ty.span);
                        return violation(
                            span,
                            format!("method `{name}` references the `Self` type in this parameter"),
                        );
                    }
                }
                let output = f.sig.output.as_ref().map_or(item.name_span, |ty| ty.span);
                if f.sig.is_async {
                    return violation(item.name_span, format!("method `{name}` is `async`"));
                }
                let mut opaque = false;
                (sig.output()).walk(&mut |ty| {
                    opaque |= matches!(ty.kind(), TyKind::Alias(AliasKind::Opaque, _));
                });
                if opaque {
                    return violation(
                        output,
                        format!(
                            "method `{name}` references an `impl Trait` type in its return type"
                        ),
                    );
                }
                if names_self(sig.output()) {
                    return violation(
                        output,
                        format!("method `{name}` references the `Self` type in its return type"),
                    );
                }
                if !f.generics.params.is_empty() {
                    return violation(
                        item.name_span,
                        format!("method `{name}` has generic type parameters"),
                    );
                }
            }
            _ => {}
        }
    }
    None
}

/// The types of a body's variables have a size, and trait objects it names can be.
pub(super) fn check_body(tcx: &TyCtxt<'_>, id: BodyId) {
    let results = tcx.typeck(id);
    if results.tainted_by_errors {
        return;
    }
    let body = tcx.hir.body(id);
    let mut checker = Checker::new(tcx, body.owner);
    let is_param = |pat: &hir::PatId| body.params.contains(pat);
    for (index, pat) in body.pats.iter().enumerate() {
        let id = hir::PatId(index as u32);
        if !matches!(pat.kind, hir::PatKind::Binding { .. } | hir::PatKind::Wild) || is_param(&id) {
            continue;
        }
        let Some(&local) = results.pat_tys.get(index) else {
            continue;
        };
        // `let _` keeps nothing, but its type may be written.
        if matches!(pat.kind, hir::PatKind::Wild) {
            checker.reported = false;
            checker.check(local, pat.span);
            continue;
        }
        // A `ref` binding is a reference to what it matches.
        if matches!(
            results.binding_modes.get(&id),
            Some(hir::BindingMode::Ref { .. })
        ) {
            continue;
        }
        checker.reported = false;
        checker.check(local, pat.span);
        if let Some(sized) = tcx.lang_item("sized") {
            let goal = Predicate::Trait(TraitRef::new(sized, Args::from_tys(&[local])));
            checker.require(goal, pat.span, || {
                "all local variables must have a statically known size".to_owned()
            });
        }
    }
    let mut named: Vec<_> = (results.node_args.iter())
        .map(|(&expr, &args)| (expr, args))
        // What a method call finds isn't written.
        .chain(
            (results.type_dependent.iter()).filter_map(|(&expr, callee)| {
                let is_path = matches!(body.expr(expr).kind, hir::ExprKind::Path(_));
                is_path.then_some((expr, callee.args))
            }),
        )
        .collect();
    named.sort_unstable_by_key(|(expr, _)| expr.index());
    for (expr, args) in named {
        checker.reported = false;
        checker.check_args(args, body.expr(expr).span);
    }
}
