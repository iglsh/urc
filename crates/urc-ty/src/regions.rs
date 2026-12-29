//! Types with their lifetimes, for the borrow checker.
//!
//! A [`Ty`] is without lifetimes. Here a type goes along with a list of regions, one for each
//! place in it that has a lifetime, in the order they are met: that of a reference before
//! those of what it refers to, those a type or trait is given before those in its type
//! arguments. Two types that are equal thus have the same places.
//!
//! What a definition says of lifetimes is a [`Template`]: the regions there are the
//! definition's own parameters. With arguments for them, it's a type of a function's body,
//! whose regions are numbers.
//!
//! Function pointers and the arguments of trait objects have no places: what they'd say isn't
//! known. Wherever something isn't, there's a new region that nothing is known of either,
//! which only ever leads to accepting more.

use crate::ClosureRef;
use crate::lower_ty::TyLowerer;
use crate::ty::{AliasKind, AliasTy, Args, GenericArg, Ty, TyKind};
use crate::{Predicate, TraitRef, TyCtxt};
use std::cell::{Cell, RefCell};
use std::sync::{Arc, RwLock};
use urc_hir::{self as hir, DefId, DefKind, ItemKind, Lifetime, Mutability, Res};
use urc_span::{FxHashMap, FxHashSet, Span, Symbol};

mod written;
pub use written::{Callee, Given, Written};

/// A region as a definition has it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Region {
    Static,
    Param(DefId, Symbol),
    /// One without a name, by its number in the definition.
    Fresh(DefId, u32),
    /// Of the `impl Trait` a function returns, by its index: all that it captures.
    Opaque(DefId, u32),
    /// Of the `for<'a>` of a bound, or left out in its `Fn(&T)`: whatever the caller has.
    Bound,
    Unknown,
}

impl Region {
    pub fn is_unknown(self) -> bool {
        matches!(self, Region::Unknown | Region::Bound)
    }

    /// What a lifetime is that's written in `owner`.
    fn of(owner: DefId, lifetime: Lifetime) -> Region {
        match lifetime {
            Lifetime::Static => Region::Static,
            Lifetime::Param(owner, name) => Region::Param(owner, name),
            Lifetime::Fresh(number) => Region::Fresh(owner, number),
            Lifetime::Bound => Region::Bound,
            Lifetime::Inferred => Region::Unknown,
        }
    }
}

/// A type with regions of kind `R`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Regional<R> {
    pub ty: Ty,
    pub regions: Vec<R>,
}

pub type Template = Regional<Region>;
/// A type in a function's body.
pub type Typed = Regional<u32>;

/// Where a body's regions and what is known of them are kept.
pub trait Sink {
    fn fresh(&mut self) -> u32;
    /// `longer: shorter`
    fn outlives(&mut self, longer: u32, shorter: u32);
    /// The same of what's in an `impl Trait` that captures `longer`. It can be that it isn't
    /// in there.
    fn captures(&mut self, longer: u32, shorter: u32);
    /// `part` is in what's behind the `impl Trait` that has the region `of`.
    fn hidden(&mut self, _of: u32, _part: u32) {}
    /// Everything in a type has to outlive `shorter`. Its regions were related already.
    fn type_outlives(&mut self, _ty: Ty, _shorter: u32) {}
    /// A closure keeps something, there, that it only has while it's called.
    fn escapes(&mut self, _span: Span) {}
}

/// How a part of a type may vary for the whole to be a subtype.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Variance {
    /// Whatever it is.
    Bivariant,
    Covariant,
    Contravariant,
    Invariant,
}

impl Variance {
    /// The variance of something of this variance in something of `outer`.
    fn within(self, outer: Variance) -> Variance {
        use Variance::*;
        match (outer, self) {
            (Bivariant, _) | (_, Bivariant) => Bivariant,
            (Invariant, _) | (_, Invariant) => Invariant,
            (Covariant, inner) => inner,
            (Contravariant, Covariant) => Contravariant,
            (Contravariant, Contravariant) => Covariant,
        }
    }

    fn join(self, other: Variance) -> Variance {
        use Variance::*;
        match (self, other) {
            (Bivariant, other) => other,
            (one, Bivariant) => one,
            (one, other) if one == other => one,
            _ => Invariant,
        }
    }
}

/// The variances of a type's own lifetimes and of its parameters by index.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Variances {
    lifetimes: Vec<Variance>,
    params: Vec<Variance>,
}

/// What there is in a type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part<R> {
    Region(R),
    Param(u32),
}

/// `part: 'a` for a type's own parameters and its lifetimes by index.
type Bounds = Vec<(Part<u32>, u32)>;

/// What a function says of the lifetimes in its types.
pub struct Signature {
    pub inputs: Vec<Template>,
    pub output: Template,
    /// `'a: 'b`, of the function and what it's in.
    pub outlives: Vec<(Region, Region)>,
    /// `T: 'a`, by the parameter's index.
    pub types_outlive: Vec<(u32, Region)>,
}

/// What was found out about definitions.
#[derive(Default)]
pub struct Known {
    signatures: RwLock<FxHashMap<DefId, Option<Arc<Signature>>>>,
    fields: RwLock<FxHashMap<(DefId, u32, u32), Arc<Template>>>,
    variances: RwLock<FxHashMap<DefId, Arc<Variances>>>,
    bounds: RwLock<FxHashMap<DefId, Arc<Bounds>>>,
    dropped: RwLock<FxHashMap<Ty, Arc<Vec<bool>>>>,
    closures: RwLock<FxHashMap<ClosureRef, Arc<Flows>>>,
}

impl Known {
    pub fn flows(&self, closure: ClosureRef) -> Option<Arc<Flows>> {
        self.closures.read().unwrap().get(&closure).cloned()
    }

    pub fn learn_flows(&self, closure: ClosureRef, flows: Arc<Flows>) {
        self.closures.write().unwrap().insert(closure, flows);
    }
}

/// A region that a closure has to do with, by its number in the types there.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Spot {
    Static,
    /// Of all that it captures.
    Captured(u32),
    Input(u32, u32),
    Output(u32),
}

/// Where a closure's body puts what it gets.
#[derive(Default, Debug)]
pub struct Flows {
    /// How many regions there are.
    pub captured: usize,
    pub inputs: Vec<usize>,
    pub output: usize,
    /// `longer: shorter`, and whether it's sure.
    pub all: Vec<(Spot, Spot, bool)>,
    /// Where what it's called with gets to something it captured, or that is `'static`.
    pub kept: FxHashMap<(Spot, Spot), Span>,
}

/// Counts regions of which nothing has to be known.
struct Numbers(u32);

impl Sink for Numbers {
    fn fresh(&mut self) -> u32 {
        self.0 += 1;
        self.0 - 1
    }

    fn outlives(&mut self, _longer: u32, _shorter: u32) {}

    fn captures(&mut self, _longer: u32, _shorter: u32) {}
}

/// What the parameters of an impl stand for.
#[derive(Default)]
struct Matched {
    given: FxHashMap<Region, u32>,
    params: Vec<Option<Typed>>,
    /// Regions that have to be the same for the impl to be the one.
    equal: Vec<(u32, u32)>,
    /// Whether the header doesn't say what all parameters are.
    open: bool,
}

impl Matched {
    fn region(&mut self, region: Region, is: u32) {
        match region {
            Region::Static => self.equal.push((STATIC, is)),
            Region::Unknown | Region::Bound => {}
            _ => match self.given.insert(region, is) {
                Some(known) => self.equal.push((known, is)),
                None => {}
            },
        }
    }
}

/// What is met on the way through a type.
enum Step {
    Region,
    Param(u32),
}

pub struct Regions<'a, 'h> {
    tcx: &'a TyCtxt<'h>,
    known: &'a Known,
    /// Normalizes a type of the body.
    normalize: &'a dyn Fn(Ty) -> Ty,
    /// The impl that's used for a trait, and its arguments.
    select: &'a dyn Fn(TraitRef) -> Option<(DefId, Args)>,
    flows: &'a dyn Fn(ClosureRef) -> Option<Arc<Flows>>,
    /// Whether a type is read as a body writes it: a trait object without a lifetime can have
    /// any there.
    in_body: Cell<bool>,
}

impl<'a, 'h> Regions<'a, 'h> {
    pub fn new(
        tcx: &'a TyCtxt<'h>,
        known: &'a Known,
        normalize: &'a dyn Fn(Ty) -> Ty,
        select: &'a dyn Fn(TraitRef) -> Option<(DefId, Args)>,
        flows: &'a dyn Fn(ClosureRef) -> Option<Arc<Flows>>,
    ) -> Self {
        Regions {
            tcx,
            known,
            normalize,
            select,
            flows,
            in_body: Cell::new(false),
        }
    }

    // ---------------------------------------------------------------------------------------
    // Places

    /// The lifetimes a definition itself has as parameters.
    fn lifetimes_of(&self, def: DefId) -> &'h [Symbol] {
        let Some(item) = self.tcx.hir.get_item(def) else {
            return &[];
        };
        match &item.kind {
            ItemKind::Struct { generics, .. }
            | ItemKind::Enum { generics, .. }
            | ItemKind::Union { generics, .. }
            | ItemKind::TyAlias { generics, .. } => &generics.lifetimes,
            ItemKind::Trait(item) => &item.generics.lifetimes,
            ItemKind::Impl(item) => &item.generics.lifetimes,
            ItemKind::Fn(item) => &item.generics.lifetimes,
            _ => &[],
        }
    }

    /// How many lifetimes come before the type arguments of a projection: those of the
    /// associated type, and those of the trait.
    fn lifetimes_of_alias(&self, def: DefId) -> (usize, usize) {
        let around = self.tcx.assoc_container(def);
        (
            self.lifetimes_of(def).len(),
            around.map_or(0, |def| self.lifetimes_of(def).len()),
        )
    }

    /// Goes through the places of a type in order, and the parameters in it. The variance is
    /// that of each in the whole, if `variances` says those of a type's own parameters.
    fn walk(
        &self,
        ty: Ty,
        variance: Variance,
        variances: Option<&dyn Fn(DefId) -> Arc<Variances>>,
        f: &mut dyn FnMut(Step, Variance),
    ) {
        use Variance::*;
        match *ty.kind() {
            TyKind::Param(index, _) => f(Step::Param(index), variance),
            TyKind::Ref(inner, mutability) => {
                f(Step::Region, variance);
                let of = match mutability {
                    // It converts to one of an object that has to live less long.
                    Mutability::Mut if !matches!(inner.kind(), TyKind::Dynamic(_)) => {
                        Invariant.within(variance)
                    }
                    _ => variance,
                };
                self.walk(inner, of, variances, f);
            }
            TyKind::RawPtr(inner, mutability) => {
                let of = match mutability {
                    // It converts to one of an object that has to live less long.
                    Mutability::Mut if !matches!(inner.kind(), TyKind::Dynamic(_)) => {
                        Invariant.within(variance)
                    }
                    _ => variance,
                };
                self.walk(inner, of, variances, f);
            }
            TyKind::Slice(inner) | TyKind::Array(inner, _) | TyKind::Pat(inner, _) => {
                self.walk(inner, variance, variances, f);
            }
            TyKind::Tuple(types) => {
                for &ty in types.as_slice() {
                    self.walk(ty, variance, variances, f);
                }
            }
            TyKind::Adt(def, args) => {
                let lifetimes = self.lifetimes_of(def).len();
                let own = variances
                    .filter(|_| lifetimes > 0 || !args.is_empty())
                    .map(|variances| variances(def));
                let of = |own: Option<&Variance>| own.map_or(Invariant, |own| own.within(variance));
                for index in 0..lifetimes {
                    let own = own.as_ref().map(|own| &own.lifetimes[index]);
                    f(Step::Region, of(own));
                }
                for (index, arg) in args.as_slice().iter().enumerate() {
                    if let GenericArg::Ty(ty) = *arg {
                        let own = own.as_ref().and_then(|own| own.params.get(index));
                        self.walk(ty, of(own), variances, f);
                    }
                }
            }
            TyKind::Alias(AliasKind::Projection, alias) => {
                let (own, of_trait) = self.lifetimes_of_alias(alias.def);
                let invariant = Invariant.within(variance);
                (0..own + of_trait).for_each(|_| f(Step::Region, invariant));
                for arg in alias.args.as_slice() {
                    if let GenericArg::Ty(ty) = *arg {
                        self.walk(ty, invariant, variances, f);
                    }
                }
            }
            // One region is for all of a coroutine.
            TyKind::Alias(..) | TyKind::Dynamic(_) | TyKind::Coroutine(..) => {
                f(Step::Region, variance);
            }
            TyKind::Closure(_, args) => {
                for ty in crate::traits::closure_upvars_from_args(args).unwrap_or_default() {
                    self.walk(ty, variance, variances, f);
                }
            }
            _ => {}
        }
    }

    /// How many places a type has.
    pub fn count(&self, ty: Ty) -> usize {
        match ty.kind() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Param(..) => return 0,
            _ => {}
        }
        let mut count = 0;
        self.walk(ty, Variance::Covariant, None, &mut |step, _| {
            count += usize::from(matches!(step, Step::Region));
        });
        count
    }

    /// The variance of each place of a type.
    pub fn variances(&self, ty: Ty) -> Vec<Variance> {
        let mut out = Vec::new();
        let of_types = |def| self.variances_of(def);
        self.walk(
            ty,
            Variance::Covariant,
            Some(&of_types),
            &mut |step, variance| {
                if matches!(step, Step::Region) {
                    out.push(variance);
                }
            },
        );
        out
    }

    /// The variances of a type's parameters.
    fn variances_of(&self, def: DefId) -> Arc<Variances> {
        if let Some(known) = self.known.variances.read().unwrap().get(&def) {
            return known.clone();
        }
        // Types can be made of each other: those not known yet are worked out together, from
        // none of them saying anything until nothing changes.
        let known = |def| self.known.variances.read().unwrap().contains_key(&def);
        let mut all: Vec<(DefId, Variances)> = (self.made_of(def, &known).into_iter())
            .map(|def| (def, self.start_variances(def)))
            .collect();
        loop {
            let mut changed = false;
            for index in 0..all.len() {
                let def = all[index].0;
                let new = self.derive_variances(def, &all);
                if new != all[index].1 {
                    all[index].1 = new;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut known = self.known.variances.write().unwrap();
        for (def, variances) in all {
            known.entry(def).or_insert_with(|| Arc::new(variances));
        }
        known[&def].clone()
    }

    /// The types that the fields of a type have in them, and itself, but for those that are
    /// known.
    fn made_of(&self, def: DefId, known: &dyn Fn(DefId) -> bool) -> Vec<DefId> {
        let mut all = vec![def];
        let mut next = 0;
        while next < all.len() {
            let found = RefCell::new(Vec::new());
            let see = |def| {
                found.borrow_mut().push(def);
                Arc::new(self.start_variances(def))
            };
            self.each_field(all[next], &mut |field| {
                self.walk(field.ty, Variance::Covariant, Some(&see), &mut |_, _| {});
            });
            for def in found.into_inner() {
                if !known(def) && !all.contains(&def) {
                    all.push(def);
                }
            }
            next += 1;
        }
        all
    }

    /// What a type's parameters have to outlive: what it says, and what its fields need.
    fn bounds_of(&self, def: DefId) -> Arc<Bounds> {
        if let Some(known) = self.known.bounds.read().unwrap().get(&def) {
            return known.clone();
        }
        let known = |def| self.known.bounds.read().unwrap().contains_key(&def);
        let mut all: Vec<(DefId, Bounds)> = (self.made_of(def, &known).into_iter())
            .map(|def| (def, self.written_bounds(def)))
            .collect();
        loop {
            let mut changed = false;
            for index in 0..all.len() {
                let def = all[index].0;
                let lifetimes = self.lifetimes_of(def);
                let of = |region: Region| match region {
                    Region::Param(_, name) => lifetimes.iter().position(|l| *l == name),
                    _ => None,
                };
                let mut found = Vec::new();
                self.each_field(def, &mut |field| {
                    let of_types = |def| match all.iter().find(|(other, _)| *other == def) {
                        Some((_, bounds)) => Arc::new(bounds.clone()),
                        None => self.known.bounds.read().unwrap()[&def].clone(),
                    };
                    let mut needs = Vec::new();
                    self.needs(field.ty, &mut &field.regions[..], &of_types, &mut needs);
                    for (longer, shorter) in needs {
                        let longer = match longer {
                            Part::Region(region) => of(region).map(|l| Part::Region(l as u32)),
                            Part::Param(index) => Some(Part::Param(index)),
                        };
                        if let (Some(longer), Some(shorter)) = (longer, of(shorter)) {
                            found.push((longer, shorter as u32));
                        }
                    }
                });
                for bound in found {
                    if !all[index].1.contains(&bound) {
                        all[index].1.push(bound);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut known = self.known.bounds.write().unwrap();
        for (def, bounds) in all {
            known.entry(def).or_insert_with(|| Arc::new(bounds));
        }
        known[&def].clone()
    }

    fn written_bounds(&self, def: DefId) -> Bounds {
        let Some(
            ItemKind::Struct { generics, .. }
            | ItemKind::Enum { generics, .. }
            | ItemKind::Union { generics, .. },
        ) = self.tcx.hir.get_item(def).map(|item| &item.kind)
        else {
            return Vec::new();
        };
        let of = |lifetime| match lifetime {
            Lifetime::Param(_, name) => {
                let index = generics.lifetimes.iter().position(|l| *l == name);
                index.map(|index| index as u32)
            }
            _ => None,
        };
        let mut out: Bounds = (generics.outlives.iter())
            .filter_map(|&(longer, shorter)| Some((Part::Region(of(longer)?), of(shorter)?)))
            .collect();
        for (param, shorter) in types_outlive(generics) {
            out.extend(of(shorter).map(|shorter| (Part::Param(param), shorter)));
        }
        out
    }

    /// What has to outlive what for there to be a type. Returns what's in it.
    fn needs<R: Copy>(
        &self,
        ty: Ty,
        regions: &mut &[R],
        bounds: &dyn Fn(DefId) -> Arc<Bounds>,
        out: &mut Vec<(Part<R>, R)>,
    ) -> Vec<Part<R>> {
        let take = |regions: &mut &[R], count: usize| {
            let (own, rest) = regions.split_at(count.min(regions.len()));
            *regions = rest;
            own.to_vec()
        };
        match *ty.kind() {
            TyKind::Param(index, _) => vec![Part::Param(index)],
            TyKind::Ref(inner, _) => {
                let own = take(regions, 1);
                let mut parts = self.needs(inner, regions, bounds, out);
                for &shorter in &own {
                    out.extend(parts.iter().map(|&part| (part, shorter)));
                    parts.push(Part::Region(shorter));
                }
                parts
            }
            TyKind::RawPtr(inner, _)
            | TyKind::Slice(inner)
            | TyKind::Array(inner, _)
            | TyKind::Pat(inner, _) => self.needs(inner, regions, bounds, out),
            TyKind::Tuple(types) => {
                let types = types.as_slice().iter();
                types
                    .flat_map(|&ty| self.needs(ty, regions, bounds, out))
                    .collect()
            }
            TyKind::Adt(def, args) => {
                let own = take(regions, self.lifetimes_of(def).len());
                let args: Vec<Vec<Part<R>>> = (args.as_slice().iter())
                    .map(|arg| match arg.as_ty() {
                        Some(ty) => self.needs(ty, regions, bounds, out),
                        None => Vec::new(),
                    })
                    .collect();
                if !own.is_empty() {
                    for &(longer, shorter) in bounds(def).iter() {
                        let Some(&shorter) = own.get(shorter as usize) else {
                            continue;
                        };
                        match longer {
                            Part::Region(longer) => {
                                let longer = own.get(longer as usize);
                                out.extend(longer.map(|&l| (Part::Region(l), shorter)));
                            }
                            Part::Param(index) => {
                                let parts = args.get(index as usize).into_iter().flatten();
                                out.extend(parts.map(|&part| (part, shorter)));
                            }
                        }
                    }
                }
                let own = own.into_iter().map(Part::Region);
                own.chain(args.into_iter().flatten()).collect()
            }
            _ => {
                let own = take(regions, self.count(ty));
                let mut parts: Vec<_> = own.iter().copied().map(Part::Region).collect();
                mentions(ty, Variance::Covariant, &mut |index, _| {
                    parts.push(Part::Param(index))
                });
                // `T::Of<'a>` may be there only `where Self: 'a`.
                if let TyKind::Alias(AliasKind::Projection, alias) = *ty.kind() {
                    for arg in alias.args.as_slice().iter().filter_map(|arg| arg.as_ty()) {
                        for (param, _) in params_in(arg) {
                            out.extend(own.iter().map(|&own| (Part::Param(param), own)));
                        }
                    }
                }
                parts
            }
        }
    }

    /// `longer: shorter` for what has to be so for there to be such a type.
    pub fn implied(&self, typed: &Typed) -> Vec<(u32, u32)> {
        let needs = self.all_needs(typed).into_iter();
        let needs = needs.filter_map(|(longer, shorter)| match longer {
            Part::Region(longer) => Some((longer, shorter)),
            Part::Param(_) => None,
        });
        needs.collect()
    }

    /// The type parameters that outlive something, by their index, because `typed` is there.
    pub fn implied_for_params(&self, typed: &Typed) -> Vec<(u32, u32)> {
        if !typed.ty.has_params() {
            return Vec::new();
        }
        let needs = self.all_needs(typed).into_iter();
        let mut out: Vec<(u32, u32)> = needs
            .filter_map(|(longer, shorter)| match longer {
                Part::Param(index) => Some((index, shorter)),
                Part::Region(_) => None,
            })
            .collect();
        self.forever(typed.ty, &mut out);
        out
    }

    /// The parameters that a type in `ty` says are `'static`.
    fn forever(&self, ty: Ty, out: &mut Vec<(u32, u32)>) {
        match *ty.kind() {
            TyKind::Ref(inner, _)
            | TyKind::RawPtr(inner, _)
            | TyKind::Slice(inner)
            | TyKind::Array(inner, _) => self.forever(inner, out),
            TyKind::Tuple(types) => {
                types
                    .as_slice()
                    .iter()
                    .for_each(|&ty| self.forever(ty, out));
            }
            TyKind::Adt(def, args) if ty.has_params() => {
                if let Some(
                    ItemKind::Struct { generics, .. }
                    | ItemKind::Enum { generics, .. }
                    | ItemKind::Union { generics, .. },
                ) = self.tcx.hir.get_item(def).map(|item| &item.kind)
                {
                    let all = types_outlive(generics);
                    for (index, _) in all.filter(|(_, shorter)| *shorter == Lifetime::Static) {
                        let arg = args.as_slice().get(index as usize);
                        if let Some(ty) = arg.and_then(|arg| arg.as_ty()) {
                            out.extend(params_in(ty).into_iter().map(|(i, _)| (i, STATIC)));
                        }
                    }
                }
                let types = args.as_slice().iter().filter_map(|arg| arg.as_ty());
                types.for_each(|ty| self.forever(ty, out));
            }
            _ => {}
        }
    }

    /// What the traits that the parameters of `def` implement say of them: which are `'static`,
    /// and which may have to outlive something else.
    pub fn outlive_by_traits(&self, def: DefId) -> (Vec<u32>, Vec<u32>) {
        let mut all: Vec<Predicate> = self.tcx.predicates_of(def).iter().copied().collect();
        crate::traits::elaborate(self.tcx, &mut all);
        let (mut forever, mut unclear) = (Vec::new(), Vec::new());
        for predicate in all {
            let Predicate::Trait(bound) = predicate else {
                continue;
            };
            let first = bound.args.as_slice().first().and_then(|arg| arg.as_ty());
            let Some(TyKind::Param(index, _)) = first.map(|ty| *ty.kind()) else {
                continue;
            };
            let Some(ItemKind::Trait(item)) =
                self.tcx.hir.get_item(bound.def).map(|item| &item.kind)
            else {
                continue;
            };
            let supertraits = item.supertraits.iter().filter_map(|bound| match bound {
                hir::GenericBound::Outlives(shorter) => Some(*shorter),
                _ => None,
            });
            let own = types_outlive(&item.generics).filter(|(index, _)| *index == 0);
            for shorter in supertraits.chain(own.map(|(_, shorter)| shorter)) {
                match shorter {
                    Lifetime::Static => forever.push(index),
                    _ => unclear.push(index),
                }
            }
        }
        (forever, unclear)
    }

    fn all_needs(&self, typed: &Typed) -> Vec<(Part<u32>, u32)> {
        let mut needs = Vec::new();
        let bounds = |def| self.bounds_of(def);
        self.needs(typed.ty, &mut &typed.regions[..], &bounds, &mut needs);
        needs
    }

    fn start_variances(&self, def: DefId) -> Variances {
        let lang = &self.tcx.common_lang;
        let adt = self.tcx.adt_def(def);
        let start = if Some(def) == self.tcx.lang_item("unsafe_cell") {
            Variance::Invariant
        } else if adt.is_phantom_data
            || Some(def) == lang.owned_box
            || self.tcx.lang_item("covariant_unsafe_cell") == Some(def)
        {
            Variance::Covariant
        } else {
            Variance::Bivariant
        };
        Variances {
            lifetimes: vec![start; self.lifetimes_of(def).len()],
            params: vec![start; self.tcx.generics_of(def).count() as usize],
        }
    }

    fn derive_variances(&self, def: DefId, all: &[(DefId, Variances)]) -> Variances {
        let mut out = self.start_variances(def);
        if self.tcx.lang_item("covariant_unsafe_cell") == Some(def) {
            return out;
        }
        let lifetimes = self.lifetimes_of(def);
        let of_types = |def| match all.iter().find(|(other, _)| *other == def) {
            Some((_, variances)) => Arc::new(variances.clone()),
            None => self.known.variances.read().unwrap()[&def].clone(),
        };
        self.each_field(def, &mut |field| {
            let mut regions = field.regions.iter();
            self.walk(
                field.ty,
                Variance::Covariant,
                Some(&of_types),
                &mut |step, variance| match step {
                    Step::Region => {
                        if let Some(Region::Param(_, name)) = regions.next()
                            && let Some(index) = lifetimes.iter().position(|l| l == name)
                        {
                            out.lifetimes[index] = out.lifetimes[index].join(variance);
                        }
                    }
                    Step::Param(index) => {
                        if let Some(own) = out.params.get_mut(index as usize) {
                            *own = own.join(variance);
                        }
                    }
                },
            );
            // Parameters can be where nothing has a place.
            mentions(field.ty, Variance::Covariant, &mut |index, variance| {
                if let Some(own) = out.params.get_mut(index as usize) {
                    *own = own.join(variance);
                }
            });
        });
        out
    }

    fn each_field(&self, def: DefId, f: &mut dyn FnMut(&Template)) {
        for (variant, data) in self.tcx.adt_def(def).variants.iter().enumerate() {
            for field in 0..data.fields.len() {
                f(&self.field_template(def, variant as u32, field as u32));
            }
        }
    }

    // ---------------------------------------------------------------------------------------
    // What definitions say

    /// The lifetime of a trait object that doesn't say it, where nothing around it does.
    fn of_objects(&self) -> Region {
        match self.in_body.get() {
            true => Region::Unknown,
            false => Region::Static,
        }
    }

    fn unknown(&self, ty: Ty, out: &mut Vec<Region>) {
        out.extend(std::iter::repeat_n(Region::Unknown, self.count(ty)));
    }

    /// The regions in a type as it's written, which is `ty`. `object`: that of a trait object
    /// that doesn't say.
    fn read(&self, owner: DefId, written: &hir::Ty, ty: Ty, object: Region, out: &mut Vec<Region>) {
        let end = out.len() + self.count(ty);
        if end == out.len() {
            return;
        }
        let start = out.len();
        self.read_parts(owner, written, ty, object, out);
        if out.len() != end {
            out.truncate(start);
            self.unknown(ty, out);
        }
    }

    fn read_parts(
        &self,
        owner: DefId,
        written: &hir::Ty,
        ty: Ty,
        object: Region,
        out: &mut Vec<Region>,
    ) {
        match (&written.kind, *ty.kind()) {
            (hir::TyKind::Ref(lifetime, _, inner), TyKind::Ref(of, _)) => {
                let region = Region::of(owner, *lifetime);
                out.push(region);
                self.read(owner, inner, of, region, out);
            }
            (hir::TyKind::Ptr(_, inner), TyKind::RawPtr(of, _))
            | (hir::TyKind::Slice(inner), TyKind::Slice(of))
            | (hir::TyKind::Array(inner, _), TyKind::Array(of, _))
            | (hir::TyKind::Pat(inner, _), TyKind::Pat(of, _)) => {
                self.read(owner, inner, of, self.of_objects(), out);
            }
            (hir::TyKind::Tup(parts), TyKind::Tuple(types)) => {
                for (part, &ty) in parts.iter().zip(types.as_slice()) {
                    self.read(owner, part, ty, self.of_objects(), out);
                }
            }
            (hir::TyKind::TraitObject(bounds), TyKind::Dynamic(_)) => {
                let written = bounds.iter().find_map(|bound| match bound {
                    hir::GenericBound::Outlives(lifetime) => Some(Region::of(owner, *lifetime)),
                    _ => None,
                });
                // A trait can say what its objects outlive.
                let says = bounds.iter().find_map(|bound| match bound {
                    hir::GenericBound::Trait { trait_ref, .. } => self.objects_outlive(trait_ref),
                    _ => None,
                });
                out.push(written.or(says).unwrap_or(object));
            }
            (hir::TyKind::Opaque { owner, index, .. }, TyKind::Alias(AliasKind::Opaque, _)) => {
                out.push(Region::Opaque(*owner, *index));
            }
            (hir::TyKind::Path(path), _) => self.read_path(owner, path, ty, out),
            _ => {}
        }
    }

    /// The lifetime a trait has for its objects, if it or one it extends says one.
    fn objects_outlive(&self, trait_ref: &hir::TraitRef) -> Option<Region> {
        let Res::Def(_, def) = trait_ref.path.res else {
            return Some(Region::Unknown);
        };
        let Some(ItemKind::Trait(item)) = self.tcx.hir.get_item(def).map(|item| &item.kind) else {
            return Some(Region::Unknown);
        };
        item.supertraits.iter().find_map(|bound| match bound {
            hir::GenericBound::Outlives(Lifetime::Static) => Some(Region::Static),
            hir::GenericBound::Outlives(_) => Some(Region::Unknown),
            hir::GenericBound::Trait { trait_ref, .. } => self.objects_outlive(trait_ref),
            hir::GenericBound::Captures(_) => None,
        })
    }

    fn read_path(&self, owner: DefId, path: &hir::QPath, ty: Ty, out: &mut Vec<Region>) {
        match path {
            hir::QPath::Resolved(qself, path) => match path.res {
                Res::Def(DefKind::Struct | DefKind::Enum | DefKind::Union, def) => {
                    if let TyKind::Adt(of, args) = *ty.kind()
                        && of == def
                    {
                        self.read_lifetimes(owner, def, path, out);
                        self.read_args(owner, def, path, args, out);
                    }
                }
                Res::Def(DefKind::TyAlias, def) => {
                    let Some(ItemKind::TyAlias { ty: Some(to), .. }) =
                        self.tcx.hir.get_item(def).map(|item| &item.kind)
                    else {
                        return;
                    };
                    let whole = self.tcx.type_of(def);
                    let mut regions = Vec::new();
                    let in_body = self.in_body.replace(false);
                    self.read(def, to, whole, Region::Static, &mut regions);
                    self.in_body.set(in_body);
                    let mut lifetimes = Vec::new();
                    self.read_lifetimes(owner, def, path, &mut lifetimes);
                    let names = self.lifetimes_of(def);
                    // With the arguments it's given, as far as they are.
                    let lowerer = TyLowerer::in_body(self.tcx, owner);
                    let written = path.segments.last().and_then(|last| last.args.as_deref());
                    let written = written.map_or(&[][..], |args| &args.args);
                    let params = self.tcx.generics_of(def).count() as usize;
                    if params != written.len() {
                        return;
                    }
                    let args: Vec<Option<Template>> = written
                        .iter()
                        .map(|arg| {
                            let hir::GenericArg::Type(written) = arg else {
                                return None;
                            };
                            let ty = lowerer.lower(written);
                            let mut regions = Vec::new();
                            self.read(owner, written, ty, self.of_objects(), &mut regions);
                            Some(Template { ty, regions })
                        })
                        .collect();
                    let given = |region| match region {
                        Region::Param(of, name) if of == def => names
                            .iter()
                            .position(|other| *other == name)
                            .and_then(|index| lifetimes.get(index).copied())
                            .unwrap_or(Region::Unknown),
                        other => other,
                    };
                    self.fill(whole, &regions, &mut { given }, &args, out);
                }
                Res::Def(DefKind::AssocTy, def) => {
                    let TyKind::Alias(AliasKind::Projection, alias) = *ty.kind() else {
                        return;
                    };
                    if alias.def != def {
                        return;
                    }
                    let (own, of_trait) = self.lifetimes_of_alias(def);
                    let written = |from_end: usize| {
                        let index = path.segments.len().checked_sub(from_end)?;
                        path.segments[index].args.as_deref()
                    };
                    self.given(owner, own, written(1), None, out);
                    self.given(owner, of_trait, written(2), path.left_out.as_deref(), out);
                    let trait_args = written(2).map_or(&[][..], |args| &args.args);
                    let types = alias.args.as_slice().iter().enumerate();
                    for (index, arg) in types {
                        let GenericArg::Ty(ty) = *arg else { continue };
                        let written = match (index, qself) {
                            (0, Some(qself)) => Some(&**qself),
                            (0, None) => None,
                            _ => match trait_args.get(index - 1) {
                                Some(hir::GenericArg::Type(ty)) => Some(ty),
                                _ => None,
                            },
                        };
                        // Of what the trait says of `Self`, an object there has its lifetime.
                        let object = match index {
                            0 => Region::Unknown,
                            _ => self.of_objects(),
                        };
                        match written {
                            Some(written) => self.read(owner, written, ty, object, out),
                            None => self.unknown(ty, out),
                        }
                    }
                }
                Res::SelfTyAlias { alias_to } => out.extend(self.self_type(alias_to).regions),
                _ => {}
            },
            hir::QPath::TypeRelative(base, segment) => {
                let TyKind::Alias(AliasKind::Projection, alias) = *ty.kind() else {
                    return;
                };
                let (own, of_trait) = self.lifetimes_of_alias(alias.def);
                self.given(owner, own, segment.args.as_deref(), None, out);
                self.given(owner, of_trait, None, None, out);
                for (index, arg) in alias.args.as_slice().iter().enumerate() {
                    match *arg {
                        GenericArg::Ty(ty) if index == 0 => {
                            self.read(owner, base, ty, self.of_objects(), out);
                        }
                        GenericArg::Ty(ty) => self.unknown(ty, out),
                        GenericArg::Const(_) => {}
                    }
                }
            }
            hir::QPath::LangItem(..) => {}
        }
    }

    /// The type an impl is for, or the type a definition is, as `Self` in it.
    pub fn self_type(&self, def: DefId) -> Template {
        let ty = self.tcx.type_of(def);
        let mut regions = Vec::new();
        match self.tcx.hir.get_item(def).map(|item| &item.kind) {
            Some(ItemKind::Impl(item)) => {
                let in_body = self.in_body.replace(false);
                self.read(def, &item.self_ty, ty, Region::Static, &mut regions);
                self.in_body.set(in_body);
            }
            _ => {
                let own = self.lifetimes_of(def).iter();
                regions.extend(own.map(|&name| Region::Param(def, name)));
            }
        }
        Template { ty, regions }
    }

    /// The types an impl is of: what it's for, and the arguments of the trait.
    pub fn header(&self, imp: DefId) -> Vec<Template> {
        let mut out = vec![self.self_type(imp)];
        if let Some(ItemKind::Impl(item)) = self.tcx.hir.get_item(imp).map(|item| &item.kind)
            && let (Some(of_trait), Some(trait_ref)) =
                (&item.of_trait, self.tcx.impl_trait_ref(imp))
        {
            let mut regions = Vec::new();
            let args = trait_ref.args;
            self.read_args(imp, trait_ref.def, &of_trait.path, args, &mut regions);
            let mut regions = &regions[..];
            for ty in args.as_slice().iter().skip(1).filter_map(|arg| arg.as_ty()) {
                let (own, rest) = regions.split_at(self.count(ty));
                regions = rest;
                let regions = own.to_vec();
                out.push(Template { ty, regions });
            }
        }
        out
    }

    /// The lifetimes an item declares, as those it's in do.
    pub fn declared(&self, def: DefId) -> Vec<Region> {
        let around = self.tcx.generics_of(def).parent;
        let all = around.into_iter().chain([def]);
        all.flat_map(|def| {
            let names = self.lifetimes_of(def).iter();
            names.map(move |&name| Region::Param(def, name))
        })
        .collect()
    }

    /// The lifetimes a path gives the type or trait it names.
    fn read_lifetimes(&self, owner: DefId, def: DefId, path: &hir::Path, out: &mut Vec<Region>) {
        let last = path.segments.last().and_then(|last| last.args.as_deref());
        let count = self.lifetimes_of(def).len();
        self.given(owner, count, last, path.left_out.as_deref(), out);
    }

    fn given(
        &self,
        owner: DefId,
        count: usize,
        written: Option<&hir::GenericArgs>,
        left_out: Option<&[Lifetime]>,
        out: &mut Vec<Region>,
    ) {
        let written = written.map_or(&[][..], |args| &args.lifetimes);
        let given = match written.is_empty() {
            true => left_out.unwrap_or_default(),
            false => written,
        };
        for index in 0..count {
            out.push(
                given
                    .get(index)
                    .map_or(Region::Unknown, |&l| Region::of(owner, l)),
            );
        }
    }

    /// The regions in the type arguments of a type or trait. Those of a trait begin with
    /// `Self`, which is left out.
    fn read_args(
        &self,
        owner: DefId,
        def: DefId,
        path: &hir::Path,
        args: Args,
        out: &mut Vec<Region>,
    ) {
        let written = path.segments.last().and_then(|last| last.args.as_deref());
        let written = written.map_or(&[][..], |args| &args.args);
        let has_self = usize::from(self.tcx.is_trait(def));
        for (index, arg) in args.as_slice().iter().enumerate().skip(has_self) {
            let GenericArg::Ty(ty) = *arg else { continue };
            // An object in a type with lifetimes can have one of them.
            let object = match self.lifetimes_of(def).is_empty() {
                true => self.of_objects(),
                false => Region::Unknown,
            };
            match written.get(index - has_self) {
                Some(hir::GenericArg::Type(written)) => self.read(owner, written, ty, object, out),
                _ => self.unknown(ty, out),
            }
        }
    }

    /// The type of a field.
    fn field_template(&self, def: DefId, variant: u32, field: u32) -> Arc<Template> {
        let key = (def, variant, field);
        if let Some(known) = self.known.fields.read().unwrap().get(&key) {
            return known.clone();
        }
        let adt = self.tcx.adt_def(def);
        let ty = adt.variants[variant as usize].fields[field as usize].ty;
        let mut regions = Vec::new();
        let data = match self.tcx.hir.get_item(def).map(|item| &item.kind) {
            Some(ItemKind::Struct { data, .. } | ItemKind::Union { data, .. }) => Some(data),
            Some(ItemKind::Enum { variants, .. }) => {
                variants.get(variant as usize).map(|variant| &variant.data)
            }
            _ => None,
        };
        match data.and_then(|data| data.fields.get(field as usize)) {
            Some(written) => self.read(def, &written.ty, ty, Region::Static, &mut regions),
            None => self.unknown(ty, &mut regions),
        }
        let template = Arc::new(Template { ty, regions });
        let mut known = self.known.fields.write().unwrap();
        known.entry(key).or_insert(template).clone()
    }

    /// What a function says of lifetimes.
    pub fn signature(&self, def: DefId) -> Option<Arc<Signature>> {
        if let Some(known) = self.known.signatures.read().unwrap().get(&def) {
            return known.clone();
        }
        let signature = self.read_signature(def).map(Arc::new);
        let mut known = self.known.signatures.write().unwrap();
        known.entry(def).or_insert(signature).clone()
    }

    fn read_signature(&self, def: DefId) -> Option<Signature> {
        let ItemKind::Fn(item) = &self.tcx.hir.get_item(def)?.kind else {
            return None;
        };
        let sig = self.tcx.fn_sig(def);
        if sig.inputs().len() != item.sig.inputs.len() {
            return None;
        }
        let read = |written: &hir::Ty, ty: Ty| {
            let mut regions = Vec::new();
            self.read(def, written, ty, Region::Static, &mut regions);
            Template { ty, regions }
        };
        let inputs = item.sig.inputs.iter().zip(sig.inputs());
        let inputs = inputs.map(|(written, &ty)| read(written, ty)).collect();
        let ty = sig.output();
        let output = match &item.sig.output {
            _ if item.sig.is_async => Template {
                ty,
                regions: vec![Region::Opaque(def, crate::ty::ASYNC_FUTURE); self.count(ty)],
            },
            Some(written) => read(written, ty),
            None => Template {
                ty,
                regions: Vec::new(),
            },
        };
        let mut signature = Signature {
            inputs,
            output,
            outlives: Vec::new(),
            types_outlive: Vec::new(),
        };
        for def in std::iter::successors(Some(def), |&def| self.tcx.generics_of(def).parent) {
            let Some(item) = self.tcx.hir.get_item(def) else {
                break;
            };
            let generics = match &item.kind {
                ItemKind::Fn(item) => &item.generics,
                ItemKind::Impl(item) => &item.generics,
                ItemKind::Trait(item) => &item.generics,
                _ => break,
            };
            let outlives = generics.outlives.iter();
            let outlives = outlives
                .map(|&(longer, shorter)| (Region::of(def, longer), Region::of(def, shorter)));
            signature.outlives.extend(outlives);
            let types = types_outlive(generics);
            let types = types.map(|(param, shorter)| (param, Region::of(def, shorter)));
            signature.types_outlive.extend(types);
            let lowerer = TyLowerer::in_body(self.tcx, def);
            for (written, shorter) in written_outlive(generics) {
                let ty = (self.normalize)(lowerer.lower(written));
                let mut regions = Vec::new();
                self.read(def, written, ty, Region::Unknown, &mut regions);
                let shorter = Region::of(def, shorter);
                let params = params_in(ty).into_iter();
                (signature.types_outlive).extend(params.map(|(param, _)| (param, shorter)));
                regions.retain(|region| matches!(region, Region::Param(..) | Region::Fresh(..)));
                let outlives = regions.into_iter().map(|longer| (longer, shorter));
                signature.outlives.extend(outlives);
            }
        }
        Some(signature)
    }

    /// What an `impl Trait` that the function `def` returns has to outlive.
    pub fn opaque_outlives(&self, def: DefId, index: u32) -> Vec<Region> {
        match self.captures(def, index) {
            (Some(outlives), false) => outlives,
            _ => Vec::new(),
        }
    }

    /// The lifetimes that what's behind the `impl Trait` a function returns can have, or `None`
    /// for all of them.
    pub fn captured(&self, def: DefId, index: u32) -> Option<Vec<Region>> {
        if index == crate::ty::ASYNC_FUTURE {
            return None;
        }
        let ItemKind::Fn(item) = &self.tcx.hir.get_item(def)?.kind else {
            return None;
        };
        let bounds = item.sig.output.as_ref().and_then(|ty| opaque(ty, index))?;
        self.captured_by(def, item, bounds)
    }

    fn captured_by(
        &self,
        def: DefId,
        item: &hir::FnItem,
        bounds: &[hir::GenericBound],
    ) -> Option<Vec<Region>> {
        let precise = bounds.iter().find_map(|bound| match bound {
            hir::GenericBound::Captures(lifetimes) => Some(lifetimes.clone()),
            _ => None,
        });
        let captured = precise.or_else(|| {
            let in_trait = item.container.is_some_and(|def| {
                self.tcx.is_trait(def) || self.tcx.impl_trait_ref(def).is_some()
            });
            if in_trait || self.tcx.hir.edition_of(def) >= urc_span::Edition::E2024 {
                return None;
            }
            let mut mentioned = Vec::new();
            for bound in bounds {
                mentioned_in_bound(bound, &mut mentioned);
            }
            Some(mentioned)
        })?;
        Some(captured.into_iter().map(|l| Region::of(def, l)).collect())
    }

    /// What the `impl Trait` a function returns captures: some of the function's regions, or
    /// `None` for all. And whether it's as long as what the type parameters stand for.
    fn captures(&self, def: DefId, index: u32) -> (Option<Vec<Region>>, bool) {
        if index == crate::ty::ASYNC_FUTURE {
            return (None, true);
        }
        let Some(ItemKind::Fn(item)) = self.tcx.hir.get_item(def).map(|item| &item.kind) else {
            return (Some(Vec::new()), true);
        };
        let found = item.sig.output.as_ref().and_then(|ty| opaque(ty, index));
        let Some(bounds) = found else {
            return (Some(Vec::new()), true);
        };
        let outlives: Vec<Region> = bounds
            .iter()
            .filter_map(|bound| match bound {
                hir::GenericBound::Outlives(lifetime) => Some(Region::of(def, *lifetime)),
                _ => None,
            })
            .collect();
        if !outlives.is_empty() {
            return (Some(outlives), false);
        }
        (self.captured_by(def, item, bounds), true)
    }

    // ---------------------------------------------------------------------------------------
    // Types in a body

    /// A type with regions of which nothing is known.
    pub fn fresh(&self, ty: Ty, sink: &mut dyn Sink) -> Typed {
        Typed {
            ty,
            regions: (0..self.count(ty)).map(|_| sink.fresh()).collect(),
        }
    }

    /// The regions of `ty` with others for the parameters it has.
    fn fill<R: Copy, S: Copy>(
        &self,
        ty: Ty,
        regions: &[R],
        given: &mut dyn FnMut(R) -> S,
        args: &[Option<Regional<S>>],
        out: &mut Vec<S>,
    ) {
        let mut regions = regions.iter();
        self.walk(ty, Variance::Covariant, None, &mut |step, _| match step {
            Step::Region => out.extend(regions.next().map(|&region| given(region))),
            Step::Param(index) => {
                if let Some(Some(arg)) = args.get(index as usize) {
                    out.extend(&arg.regions);
                }
            }
        });
    }

    /// What a template is with these arguments, normalized.
    pub fn instantiate(
        &self,
        template: &Template,
        args: Args,
        types: &[Option<Typed>],
        given: &mut dyn FnMut(Region, &mut dyn Sink) -> u32,
        sink: &mut dyn Sink,
    ) -> Typed {
        self.instantiate_in(template, args, types, given, sink, 0)
    }

    fn instantiate_in(
        &self,
        template: &Template,
        args: Args,
        types: &[Option<Typed>],
        given: &mut dyn FnMut(Region, &mut dyn Sink) -> u32,
        sink: &mut dyn Sink,
        depth: u32,
    ) -> Typed {
        let ty = template.ty.subst(args);
        let mut regions = Vec::new();
        self.fill(
            template.ty,
            &template.regions,
            &mut |region| given(region, sink),
            types,
            &mut regions,
        );
        if regions.len() != self.count(ty) {
            return self.fresh((self.normalize)(ty), sink);
        }
        self.normalize_in(Typed { ty, regions }, sink, depth)
    }

    /// The type arguments of a definition: each with regions of its own.
    pub fn fresh_args(&self, args: Args, sink: &mut dyn Sink) -> Vec<Option<Typed>> {
        let args = args.as_slice().iter();
        args.map(|arg| Some(self.fresh(arg.as_ty()?, sink)))
            .collect()
    }

    fn normalize_in(&self, typed: Typed, sink: &mut dyn Sink, depth: u32) -> Typed {
        let ty = (self.normalize)(typed.ty);
        if ty == typed.ty {
            return typed;
        }
        let mut regions = Vec::new();
        self.normalize_parts(typed.ty, &mut &typed.regions[..], &mut regions, sink, depth);
        if regions.len() != self.count(ty) {
            return self.fresh(ty, sink);
        }
        Typed { ty, regions }
    }

    fn normalize_parts(
        &self,
        ty: Ty,
        from: &mut &[u32],
        out: &mut Vec<u32>,
        sink: &mut dyn Sink,
        depth: u32,
    ) {
        let mut take = |count: usize| {
            let (taken, rest) = from.split_at(count.min(from.len()));
            *from = rest;
            taken
        };
        match *ty.kind() {
            _ if !ty.can_normalize() => out.extend(take(self.count(ty))),
            TyKind::Ref(inner, _) => {
                out.extend(take(1));
                self.normalize_parts(inner, from, out, sink, depth);
            }
            TyKind::RawPtr(inner, _)
            | TyKind::Slice(inner)
            | TyKind::Array(inner, _)
            | TyKind::Pat(inner, _) => self.normalize_parts(inner, from, out, sink, depth),
            TyKind::Tuple(types) => {
                for &ty in types.as_slice() {
                    self.normalize_parts(ty, from, out, sink, depth);
                }
            }
            TyKind::Closure(_, args) => {
                for ty in crate::traits::closure_upvars_from_args(args).unwrap_or_default() {
                    self.normalize_parts(ty, from, out, sink, depth);
                }
            }
            TyKind::Adt(def, args) => {
                out.extend(take(self.lifetimes_of(def).len()));
                for arg in args.as_slice() {
                    if let GenericArg::Ty(ty) = *arg {
                        self.normalize_parts(ty, from, out, sink, depth);
                    }
                }
            }
            TyKind::Alias(kind, alias) => {
                let regions = take(self.count(ty)).to_vec();
                let to = (self.normalize)(ty);
                if to == ty {
                    out.extend(regions);
                    return;
                }
                if kind == AliasKind::Projection
                    && depth < 16
                    && let Some(found) = self.project(alias, &regions, sink, depth)
                    && found.ty == to
                {
                    out.extend(found.regions);
                    return;
                }
                let new = self.fresh(to, sink).regions;
                if kind == AliasKind::Opaque {
                    // What's behind it can't outlive what it captures. A lifetime that can't be
                    // shortened can be one of those instead.
                    for (&part, variance) in new.iter().zip(self.variances(to)) {
                        regions.iter().for_each(|&of| sink.hidden(of, part));
                        if variance == Variance::Covariant {
                            regions.iter().for_each(|&of| sink.captures(of, part));
                        }
                    }
                }
                out.extend(new);
            }
            _ => out.extend(take(self.count(ty))),
        }
    }

    /// The associated type of the impl that's used.
    fn project(
        &self,
        alias: AliasTy,
        regions: &[u32],
        sink: &mut dyn Sink,
        depth: u32,
    ) -> Option<Typed> {
        let tcx = self.tcx;
        let trait_ = tcx.assoc_container(alias.def)?;
        let of_trait = tcx.generics_of(trait_).count() as usize;
        let (own, trait_lifetimes) = self.lifetimes_of_alias(alias.def);
        let (own, rest) = regions.split_at(own);
        let (trait_lifetimes, mut rest) = rest.split_at(trait_lifetimes);
        let mut types: Vec<Option<Typed>> = Vec::new();
        let mut args = Vec::new();
        for arg in alias.args.as_slice() {
            let GenericArg::Ty(ty) = *arg else {
                types.push(None);
                args.push(*arg);
                continue;
            };
            let (of_arg, others) = rest.split_at(self.count(ty));
            rest = others;
            let regions = of_arg.to_vec();
            let typed = self.normalize_in(Typed { ty, regions }, sink, depth + 1);
            args.push(GenericArg::Ty(typed.ty));
            types.push(Some(typed));
        }
        if Some(alias.def) == tcx.common_lang.fn_once_output {
            let alias = AliasTy {
                args: Args::new(&args),
                ..alias
            };
            let ty = Ty::new(TyKind::Alias(AliasKind::Projection, alias));
            let output = self.fresh((self.normalize)(ty), sink);
            self.relate_callee(
                types.first()?.as_ref()?,
                types.get(1)?.as_ref()?,
                &output,
                sink,
            );
            return Some(output);
        }
        let trait_ref = TraitRef::new(trait_, Args::new(&args[..of_trait]));
        let (imp, impl_args) = (self.select)(trait_ref)?;
        let name = tcx.hir.name(alias.def);
        let found = tcx.assoc_item(imp, name, false)?;
        let matched = self.match_impl(imp, impl_args, &types, trait_lifetimes, sink);
        // Its bounds say what they are.
        if matched.open {
            self.relate_bounds_in(imp, impl_args, &matched.params, sink, depth + 1);
        }
        let Matched {
            mut given,
            mut params,
            ..
        } = matched;
        // Its own arguments come after those of the impl.
        params.extend(types[of_trait..].iter().cloned());
        let mut all = impl_args.as_slice().to_vec();
        all.extend_from_slice(&args[of_trait..]);
        for (&name, &region) in self.lifetimes_of(found).iter().zip(own) {
            given.insert(Region::Param(found, name), region);
        }
        let ItemKind::TyAlias {
            ty: Some(written), ..
        } = &tcx.hir.get_item(found)?.kind
        else {
            return None;
        };
        let ty = tcx.type_of(found);
        let mut regions = Vec::new();
        self.read(found, written, ty, Region::Static, &mut regions);
        let template = Template { ty, regions };
        let mut lookup = |region, sink: &mut dyn Sink| match region {
            Region::Static => STATIC,
            Region::Unknown | Region::Bound => sink.fresh(),
            _ => *given.entry(region).or_insert_with(|| sink.fresh()),
        };
        let all = Args::new(&all);
        Some(self.instantiate_in(&template, all, &params, &mut lookup, sink, depth + 1))
    }

    fn match_impl(
        &self,
        imp: DefId,
        args: Args,
        types: &[Option<Typed>],
        lifetimes: &[u32],
        sink: &mut dyn Sink,
    ) -> Matched {
        let mut found = Matched {
            params: vec![None; args.len()],
            ..Matched::default()
        };
        self.match_header(imp, types, lifetimes, &mut found);
        for (param, arg) in found.params.iter_mut().zip(args.as_slice()) {
            if let Some(ty) = arg.as_ty()
                && param.as_ref().is_none_or(|param| param.ty != ty)
            {
                let new = self.fresh(ty, sink);
                found.open |= !new.regions.is_empty();
                *param = Some(new);
            }
        }
        for &(one, other) in &found.equal {
            sink.outlives(one, other);
            sink.outlives(other, one);
        }
        found
    }

    /// Relates what the bounds of a definition do: `B: FromIterator<Self::Item>` has the
    /// lifetimes of the items be those in the collection.
    pub fn relate_bounds(
        &self,
        def: DefId,
        args: Args,
        types: &[Option<Typed>],
        sink: &mut dyn Sink,
    ) {
        self.relate_bounds_in(def, args, types, sink, 0);
    }

    /// Has the closures among the arguments of `def` be what its bounds say of them: one for
    /// an `F: Fn(&T)` is called with references that live no longer than the call.
    pub fn relate_fn_bounds(
        &self,
        def: DefId,
        args: Args,
        types: &[Option<Typed>],
        called: &mut Given<'_>,
        sink: &mut dyn Sink,
    ) {
        let is_closure = |typed: &Typed| {
            let mut ty = typed.ty;
            while let TyKind::Ref(inner, _) = *ty.kind() {
                ty = inner;
            }
            matches!(ty.kind(), TyKind::Closure(..))
        };
        if !types.iter().flatten().any(is_closure) {
            return;
        }
        for def in std::iter::successors(Some(def), |&def| self.tcx.generics_of(def).parent) {
            let generics = match self.tcx.hir.get_item(def).map(|item| &item.kind) {
                Some(ItemKind::Fn(item)) => &item.generics,
                Some(ItemKind::Impl(item)) => &item.generics,
                Some(ItemKind::Trait(item)) => &item.generics,
                _ => return,
            };
            for (index, bounds) in bounds_of_params(generics) {
                let Some(Some(callee)) = types.get(index as usize) else {
                    continue;
                };
                if !is_closure(callee) {
                    continue;
                }
                self.relate_fn_bounds_of(def, bounds, args, callee, types, called, sink);
            }
        }
    }

    /// The same for a closure that's converted to the `dyn Fn(&T)` behind a pointer that the
    /// type `written`, of an input of `def`, has.
    pub fn relate_fn_object(
        &self,
        (def, args, types): (DefId, Args, &[Option<Typed>]),
        written: &hir::Ty,
        callee: &Typed,
        sink: &mut dyn Sink,
    ) {
        match &written.kind {
            hir::TyKind::Ref(_, _, inner) => {
                self.relate_fn_object((def, args, types), inner, callee, sink);
            }
            hir::TyKind::Path(hir::QPath::Resolved(None, path)) => {
                let last = path.segments.last().and_then(|last| last.args.as_deref());
                if let Some([hir::GenericArg::Type(inner)]) = last.map(|args| &args.args[..]) {
                    self.relate_fn_object((def, args, types), inner, callee, sink);
                }
            }
            hir::TyKind::TraitObject(bounds) => {
                let mut called = |_, sink: &mut dyn Sink| sink.fresh();
                self.relate_fn_bounds_of(def, bounds, args, callee, types, &mut called, sink);
            }
            _ => {}
        }
    }

    fn relate_fn_bounds_of(
        &self,
        def: DefId,
        bounds: &[hir::GenericBound],
        args: Args,
        callee: &Typed,
        types: &[Option<Typed>],
        called: &mut Given<'_>,
        sink: &mut dyn Sink,
    ) {
        for bound in bounds {
            if let hir::GenericBound::Trait { trait_ref, .. } = bound
                && let Res::Def(_, of) = trait_ref.path.res
                && self.tcx.fn_trait_kind(of).is_some()
                && let Some(last) = trait_ref.path.segments.last()
                && let Some(written) = last.args.as_deref().filter(|w| w.parenthesized)
            {
                self.relate_fn_bound((def, written), args, callee, types, called, sink);
            }
        }
    }

    /// The same for `F: Fn(A) -> B`, by the arguments of the trait.
    fn relate_fn_bound(
        &self,
        (owner, written): (DefId, &hir::GenericArgs),
        args: Args,
        callee: &Typed,
        types: &[Option<Typed>],
        called: &mut Given<'_>,
        sink: &mut dyn Sink,
    ) {
        let (mut ty, mut captured) = (callee.ty, &callee.regions[..]);
        while let TyKind::Ref(inner, _) = *ty.kind() {
            (ty, captured) = (inner, &captured[1..]);
        }
        let TyKind::Closure(closure, _) = *ty.kind() else {
            return;
        };
        let Some(hir::GenericArg::Type(inputs)) = written.args.first() else {
            return;
        };
        let output = written.constraints.iter().find_map(|c| match &c.kind {
            hir::AssocConstraintKind::Equality(ty) => Some(ty),
            _ => None,
        });
        let lowerer = TyLowerer::in_body(self.tcx, owner);
        let mut bound = FxHashSet::default();
        // What there being such types says of their regions.
        let mut implied = Vec::new();
        let mut regions_of = |written: &hir::Ty, sink: &mut dyn Sink| {
            let ty = lowerer.lower(written);
            let mut regions = Vec::new();
            self.read(owner, written, ty, Region::Unknown, &mut regions);
            let mut given = |region, sink: &mut dyn Sink| match region {
                Region::Bound => {
                    let new = sink.fresh();
                    bound.insert(new);
                    new
                }
                _ => called(region, sink),
            };
            let template = Template { ty, regions };
            let typed = self.instantiate(&template, args, types, &mut given, sink);
            implied.extend(self.implied(&typed));
            typed.regions
        };
        let hir::TyKind::Tup(parts) = &inputs.kind else {
            return;
        };
        let inputs: Vec<Vec<u32>> = parts.iter().map(|part| regions_of(part, sink)).collect();
        let output = output.map_or(Vec::new(), |output| regions_of(output, sink));
        if bound.is_empty() {
            return;
        }
        let Some(flows) = (self.flows)(closure) else {
            return;
        };
        if flows.captured != captured.len() || flows.inputs.len() != inputs.len() {
            return;
        }
        let bound_at = |spot: Spot| {
            let region = match spot {
                Spot::Input(input, index) => {
                    let regions = &inputs[input as usize];
                    let same = regions.len() == flows.inputs[input as usize];
                    regions.get(index as usize).filter(|_| same)
                }
                Spot::Output(index) => {
                    let same = output.len() == flows.output;
                    output.get(index as usize).filter(|_| same)
                }
                _ => None,
            };
            region.copied().filter(|region| bound.contains(region))
        };
        // Those of the caller that a bound one is known to live no longer than.
        let longer_than = |region: u32| {
            let (mut found, mut seen) = (Vec::new(), vec![region]);
            let mut next = 0;
            while let Some(&at) = seen.get(next) {
                next += 1;
                for &(longer, _) in implied.iter().filter(|&&(_, shorter)| shorter == at) {
                    match bound.contains(&longer) {
                        true if !seen.contains(&longer) => seen.push(longer),
                        true => {}
                        false => found.push(longer),
                    }
                }
            }
            found
        };
        let is_known = |region: u32| {
            (implied.iter()).any(|&(longer, shorter)| longer == region && !bound.contains(&shorter))
        };
        for &(longer, shorter, is_sure) in &flows.all {
            if !is_sure {
                continue;
            }
            match (longer, shorter) {
                (Spot::Input(..), Spot::Static | Spot::Captured(_)) => {
                    if let Some(&span) = flows.kept.get(&(longer, shorter))
                        && bound_at(longer).is_some_and(|region| !is_known(region))
                    {
                        sink.escapes(span);
                    }
                }
                (Spot::Captured(index), _) => {
                    let Some(region) = bound_at(shorter) else {
                        continue;
                    };
                    let mut limits = longer_than(region);
                    if limits.is_empty() && matches!(shorter, Spot::Output(_)) {
                        // It can be the same as one of the inputs, which isn't known here.
                        let of_inputs = inputs.iter().flatten().filter(|r| bound.contains(*r));
                        limits = of_inputs.flat_map(|&region| longer_than(region)).collect();
                    }
                    // Whoever calls it can want it to live as long as anything if nothing is
                    // said.
                    let limit = limits.first().copied().unwrap_or(STATIC);
                    sink.outlives(captured[index as usize], limit);
                }
                _ => {}
            }
        }
    }

    fn relate_bounds_in(
        &self,
        def: DefId,
        args: Args,
        types: &[Option<Typed>],
        sink: &mut dyn Sink,
        depth: u32,
    ) {
        if depth > 4 || types.iter().flatten().all(|ty| ty.regions.is_empty()) {
            return;
        }
        let with_args = |ty: Ty, sink: &mut dyn Sink| {
            let regions = vec![Region::Unknown; self.count(ty)];
            let template = Template { ty, regions };
            let mut unknown = |_, sink: &mut dyn Sink| sink.fresh();
            self.instantiate_in(&template, args, types, &mut unknown, sink, depth)
        };
        let predicates = self.tcx.predicates_of(def);
        for predicate in predicates.iter() {
            match *predicate {
                Predicate::Trait(bound) if self.tcx.fn_trait_kind(bound.def).is_some() => {
                    let mut given = bound.args.as_slice().iter().filter_map(|arg| arg.as_ty());
                    if let (Some(callee), Some(inputs)) = (given.next(), given.next()) {
                        let callee = with_args(callee, sink);
                        // What it returns is what the projection is about.
                        if !callee.regions.is_empty() {
                            let inputs = with_args(inputs, sink);
                            let output = Typed {
                                ty: Ty::UNIT,
                                regions: Vec::new(),
                            };
                            self.relate_callee(&callee, &inputs, &output, sink);
                        }
                    }
                }
                // A trait without arguments relates nothing.
                Predicate::Trait(bound) if bound.args.len() > 1 => {
                    let given: Vec<Option<Typed>> = (bound.args.as_slice().iter())
                        .map(|arg| Some(with_args(arg.as_ty()?, sink)))
                        .collect();
                    let regions = given.iter().flatten().map(|ty| ty.regions.len());
                    if regions.filter(|&count| count > 0).count() < 2 {
                        continue;
                    }
                    let bound_args = bound.args.subst(args);
                    let trait_args = bound_args.as_slice().iter().zip(&given);
                    let trait_args: Vec<GenericArg> = trait_args
                        .map(|(arg, given)| match given {
                            Some(given) => GenericArg::Ty(given.ty),
                            None => *arg,
                        })
                        .collect();
                    let wanted = TraitRef::new(bound.def, Args::new(&trait_args));
                    if let Some((imp, impl_args)) = (self.select)(wanted) {
                        let found = self.match_impl(imp, impl_args, &given, &[], sink);
                        self.relate_bounds_in(imp, impl_args, &found.params, sink, depth + 1);
                    }
                }
                Predicate::Projection(alias, to) => {
                    let to = with_args(to, sink);
                    if !to.regions.is_empty() {
                        let from = Ty::new(TyKind::Alias(AliasKind::Projection, alias));
                        let from = with_args(from, sink);
                        self.relate(&from, &to, sink);
                        self.relate(&to, &from, sink);
                    }
                }
                _ => {}
            }
        }
    }

    /// Relates the arguments, a tuple, and the result of a call of `callee`.
    fn relate_callee(&self, callee: &Typed, inputs: &Typed, output: &Typed, sink: &mut dyn Sink) {
        let TyKind::Tuple(types) = *inputs.ty.kind() else {
            return;
        };
        let types = types.as_slice().iter().enumerate();
        let inputs: Vec<Typed> = types
            .map(|(index, &ty)| self.field(inputs, 0, index as u32, ty, sink))
            .collect();
        // `&F` can be called as `F` can.
        let (mut ty, mut captured) = (callee.ty, &callee.regions[..]);
        while let TyKind::Ref(inner, _) = *ty.kind() {
            (ty, captured) = (inner, &captured[1..]);
        }
        match *ty.kind() {
            TyKind::Closure(closure, _) => {
                self.relate_closure(closure, captured, &inputs, output, sink);
            }
            TyKind::FnDef(def, args) => {
                let Some(signature) = self.signature(def) else {
                    return;
                };
                let types = self.fresh_args(args, sink);
                let mut regions = self.call_regions(&types);
                for (input, given) in signature.inputs.iter().zip(&inputs) {
                    let input = self.instantiate(input, args, &types, &mut regions, sink);
                    self.relate(given, &input, sink);
                }
                let result = &signature.output;
                let result = self.instantiate(result, args, &types, &mut regions, sink);
                self.relate(&result, output, sink);
            }
            _ => {}
        }
    }

    /// Relates what a closure is called with, what it returns and what it captured, by what its
    /// body does with it.
    pub fn relate_closure(
        &self,
        closure: ClosureRef,
        captured: &[u32],
        inputs: &[Typed],
        output: &Typed,
        sink: &mut dyn Sink,
    ) {
        let Some(flows) = (self.flows)(closure) else {
            return;
        };
        let find = |spot: Spot| match spot {
            Spot::Static => Some(STATIC),
            Spot::Captured(index) if flows.captured == captured.len() => {
                captured.get(index as usize).copied()
            }
            Spot::Input(input, index) => {
                let given = &inputs.get(input as usize)?.regions;
                let same = given.len() == *flows.inputs.get(input as usize)?;
                given.get(index as usize).copied().filter(|_| same)
            }
            Spot::Output(index) if flows.output == output.regions.len() => {
                output.regions.get(index as usize).copied()
            }
            _ => None,
        };
        for &(longer, shorter, is_sure) in &flows.all {
            if let (Some(longer), Some(shorter)) = (find(longer), find(shorter)) {
                match is_sure {
                    true => sink.outlives(longer, shorter),
                    false => sink.captures(longer, shorter),
                }
            }
        }
    }

    /// What the lifetimes and parameters of an impl are for a trait with these arguments.
    fn match_header(
        &self,
        imp: DefId,
        types: &[Option<Typed>],
        lifetimes: &[u32],
        found: &mut Matched,
    ) {
        let Some(ItemKind::Impl(item)) = self.tcx.hir.get_item(imp).map(|item| &item.kind) else {
            return;
        };
        let (Some(of_trait), Some(trait_ref)) = (&item.of_trait, self.tcx.impl_trait_ref(imp))
        else {
            return;
        };
        let mut own = Vec::new();
        self.read_lifetimes(imp, trait_ref.def, &of_trait.path, &mut own);
        for (region, &lifetime) in own.into_iter().zip(lifetimes) {
            found.region(region, lifetime);
        }
        let mut header = self.header(imp).into_iter();
        for (index, arg) in trait_ref.args.as_slice().iter().enumerate() {
            if arg.as_ty().is_none() {
                continue;
            }
            let Some(template) = header.next() else {
                return;
            };
            if let Some(Some(typed)) = types.get(index) {
                self.match_type(
                    template.ty,
                    &mut &template.regions[..],
                    typed.ty,
                    &mut &typed.regions[..],
                    found,
                );
            }
        }
    }

    /// Finds what the regions and parameters in a template are for it to be this type.
    /// Returns whether it still knows where in both it is.
    fn match_type(
        &self,
        template: Ty,
        regions: &mut &[Region],
        ty: Ty,
        actual: &mut &[u32],
        found: &mut Matched,
    ) -> bool {
        let one = |regions: &mut &[Region], actual: &mut &[u32], found: &mut Matched| {
            let (Some((&region, rest)), Some((&is, others))) =
                (regions.split_first(), actual.split_first())
            else {
                return false;
            };
            (*regions, *actual) = (rest, others);
            found.region(region, is);
            true
        };
        match (*template.kind(), *ty.kind()) {
            (TyKind::Param(index, _), _) => {
                let count = self.count(ty);
                if count > actual.len() {
                    return false;
                }
                let (own, rest) = actual.split_at(count);
                *actual = rest;
                match found.params.get_mut(index as usize) {
                    Some(Some(known)) if known.ty == ty => {
                        let same = known.regions.iter().copied().zip(own.iter().copied());
                        found.equal.extend(same);
                    }
                    Some(param @ None) => {
                        let regions = own.to_vec();
                        *param = Some(Typed { ty, regions });
                    }
                    _ => {}
                }
                true
            }
            (TyKind::Ref(a, _), TyKind::Ref(b, _)) => {
                one(regions, actual, found) && self.match_type(a, regions, b, actual, found)
            }
            (TyKind::RawPtr(a, _), TyKind::RawPtr(b, _))
            | (TyKind::Slice(a), TyKind::Slice(b))
            | (TyKind::Array(a, _), TyKind::Array(b, _)) => {
                self.match_type(a, regions, b, actual, found)
            }
            (TyKind::Tuple(a), TyKind::Tuple(b)) if a.as_slice().len() == b.as_slice().len() => {
                let mut pairs = a.as_slice().iter().zip(b.as_slice());
                pairs.all(|(&a, &b)| self.match_type(a, regions, b, actual, found))
            }
            (TyKind::Adt(a, a_args), TyKind::Adt(b, b_args)) if a == b => {
                let mut lifetimes = 0..self.lifetimes_of(a).len();
                lifetimes.all(|_| one(regions, actual, found))
                    && (a_args.as_slice().iter())
                        .zip(b_args.as_slice())
                        .all(|pair| match pair {
                            (GenericArg::Ty(a), GenericArg::Ty(b)) => {
                                self.match_type(*a, regions, *b, actual, found)
                            }
                            _ => true,
                        })
            }
            (TyKind::Dynamic(_), TyKind::Dynamic(_)) => one(regions, actual, found),
            _ => self.count(template) == 0 && self.count(ty) == 0,
        }
    }

    /// The type of a field of a type, which is `ty`.
    pub fn field(
        &self,
        of: &Typed,
        variant: u32,
        field: u32,
        ty: Ty,
        sink: &mut dyn Sink,
    ) -> Typed {
        let found = match *of.ty.kind() {
            _ if self.count(ty) == 0 => None,
            TyKind::Adt(def, args) => {
                let lifetimes = self.lifetimes_of(def);
                let (own, rest) = of.regions.split_at(lifetimes.len());
                let types = self.split_args(args, rest);
                let template = self.field_template(def, variant, field);
                let mut given = |region, sink: &mut dyn Sink| match region {
                    Region::Static => STATIC,
                    Region::Param(_, name) => lifetimes
                        .iter()
                        .position(|other| *other == name)
                        .map_or_else(|| sink.fresh(), |index| own[index]),
                    _ => sink.fresh(),
                };
                Some(self.instantiate(&template, args, &types, &mut given, sink))
            }
            TyKind::Tuple(_) | TyKind::Closure(..) => {
                let types = match *of.ty.kind() {
                    TyKind::Tuple(types) => types.as_slice().to_vec(),
                    TyKind::Closure(_, args) => {
                        crate::traits::closure_upvars_from_args(args).unwrap_or_default()
                    }
                    _ => unreachable!(),
                };
                let mut rest = &of.regions[..];
                let mut found = None;
                for (index, &ty) in types.iter().enumerate() {
                    let (own, others) = rest.split_at(self.count(ty));
                    rest = others;
                    if index == field as usize {
                        let regions = own.to_vec();
                        found = Some(Typed { ty, regions });
                    }
                }
                found
            }
            _ => None,
        };
        match found {
            Some(found) if found.ty == ty => found,
            _ => {
                let new = self.fresh(ty, sink);
                if matches!(of.ty.kind(), TyKind::Coroutine(..)) {
                    for &part in &new.regions {
                        of.regions.iter().for_each(|&all| sink.outlives(all, part));
                    }
                }
                new
            }
        }
    }

    // ---------------------------------------------------------------------------------------
    // Destructors

    /// Which of the regions in a type still have to be there when a value of it is dropped.
    pub fn dropped(&self, ty: Ty) -> Arc<Vec<bool>> {
        if let Some(known) = self.known.dropped.read().unwrap().get(&ty) {
            return known.clone();
        }
        let count = self.count(ty);
        let typed = Typed {
            ty,
            regions: (0..count as u32).map(|region| region + 1).collect(),
        };
        let mut used = Vec::new();
        self.used_by_drop(
            &typed,
            &mut Numbers(count as u32 + 1),
            &mut FxHashSet::default(),
            &mut used,
        );
        let mut dropped = vec![false; count];
        for region in used {
            if let Some(dropped) = dropped.get_mut((region as usize).wrapping_sub(1)) {
                *dropped = true;
            }
        }
        let mut known = self.known.dropped.write().unwrap();
        known.entry(ty).or_insert(Arc::new(dropped)).clone()
    }

    fn used_by_drop(
        &self,
        typed: &Typed,
        sink: &mut Numbers,
        seen: &mut FxHashSet<Typed>,
        used: &mut Vec<u32>,
    ) {
        if typed.regions.is_empty() {
            return;
        }
        match *typed.ty.kind() {
            TyKind::Ref(..)
            | TyKind::RawPtr(..)
            | TyKind::Pat(..)
            | TyKind::FnPtr(_)
            | TyKind::FnDef(..) => {}
            TyKind::Array(_, len) if len.try_to_usize() == Some(0) => {}
            TyKind::Array(ty, _) | TyKind::Slice(ty) => {
                let regions = typed.regions.clone();
                self.used_by_drop(&Typed { ty, regions }, sink, seen, used);
            }
            TyKind::Tuple(types) => {
                for (index, &ty) in types.as_slice().iter().enumerate() {
                    let field = self.field(typed, 0, index as u32, ty, sink);
                    self.used_by_drop(&field, sink, seen, used);
                }
            }
            TyKind::Adt(def, args) => {
                let adt = self.tcx.adt_def(def);
                // A type can go on in ever new ones.
                if adt.is_manually_drop
                    || adt.is_union()
                    || seen.len() > 20_000
                    || !seen.insert(typed.clone())
                {
                    return;
                }
                let (own, rest) = typed.regions.split_at(self.lifetimes_of(def).len());
                let types = self.split_args(args, rest);
                if adt.is_phantom_data || adt.is_box {
                    for ty in types.iter().flatten() {
                        self.used_by_drop(ty, sink, seen, used);
                    }
                    return;
                }
                if self.tcx.has_drop_impl(def) {
                    let (lifetimes, dangling) = self.dangling(def, typed.ty);
                    let own = own.iter().enumerate();
                    used.extend(own.filter(|(i, _)| !lifetimes.contains(i)).map(|(_, r)| r));
                    for (index, ty) in types.iter().enumerate() {
                        if !dangling.contains(&index) {
                            used.extend(ty.iter().flat_map(|ty| &ty.regions));
                        }
                    }
                }
                for (variant, data) in adt.variants.iter().enumerate() {
                    for (index, field) in data.fields.iter().enumerate() {
                        let ty = (self.normalize)(field.ty.subst(args));
                        let field = self.field(typed, variant as u32, index as u32, ty, sink);
                        self.used_by_drop(&field, sink, seen, used);
                    }
                }
            }
            TyKind::Closure(_, args) => {
                let captured = crate::traits::closure_upvars_from_args(args).unwrap_or_default();
                for (index, ty) in captured.into_iter().enumerate() {
                    let field = self.field(typed, 0, index as u32, ty, sink);
                    self.used_by_drop(&field, sink, seen, used);
                }
            }
            TyKind::Coroutine(..) => {}
            _ => used.extend(&typed.regions),
        }
    }

    /// The regions in a type that don't matter to a value of it, by their number: those of
    /// associated types that are said to outlive something anyway.
    pub fn idle(&self, owner: DefId, ty: Ty) -> Vec<usize> {
        let mut out = Vec::new();
        if ty.has_params() {
            self.find_idle(owner, ty, &mut 0, &mut out);
        }
        out
    }

    fn find_idle(&self, owner: DefId, ty: Ty, at: &mut usize, out: &mut Vec<usize>) {
        match *ty.kind() {
            TyKind::Ref(inner, _) => {
                *at += 1;
                self.find_idle(owner, inner, at, out);
            }
            TyKind::RawPtr(inner, _) | TyKind::Slice(inner) | TyKind::Array(inner, _) => {
                self.find_idle(owner, inner, at, out);
            }
            TyKind::Tuple(types) => {
                (types.as_slice().iter()).for_each(|&ty| self.find_idle(owner, ty, at, out));
            }
            TyKind::Adt(def, args) => {
                *at += self.lifetimes_of(def).len();
                let types = args.as_slice().iter().filter_map(|arg| arg.as_ty());
                types.for_each(|ty| self.find_idle(owner, ty, at, out));
            }
            TyKind::Alias(AliasKind::Projection, alias) => {
                let count = self.count(ty);
                match self.outlived_by(owner, ty, alias) {
                    Some(needed) => {
                        let all = (0..count).filter(|index| Some(*index) != needed);
                        out.extend(all.map(|index| *at + index));
                    }
                    None => {}
                }
                *at += count;
            }
            _ => *at += self.count(ty),
        }
    }

    /// The one region of an associated type that it outlives, if its bounds say so. There's
    /// none if it's `'static`.
    fn outlived_by(&self, owner: DefId, ty: Ty, alias: AliasTy) -> Option<Option<usize>> {
        let mut around = Some(owner);
        while let Some(def) = around {
            let generics = match self.tcx.hir.get_item(def).map(|item| &item.kind) {
                Some(ItemKind::Fn(item)) => Some(&item.generics),
                Some(ItemKind::Impl(item)) => Some(&item.generics),
                Some(ItemKind::Trait(item)) => Some(&item.generics),
                _ => None,
            };
            let lowerer = TyLowerer::in_body(self.tcx, def);
            for (written, shorter) in generics.map(written_outlive).unwrap_or_default() {
                if shorter != Lifetime::Static || (self.normalize)(lowerer.lower(written)) != ty {
                    continue;
                }
                let mut regions = Vec::new();
                self.read(def, written, ty, Region::Unknown, &mut regions);
                // `for<'a> T::Of<'a>: 'static`
                if regions.iter().all(|region| region.is_unknown()) {
                    return Some(None);
                }
            }
            around = self.tcx.generics_of(def).parent;
        }
        let ItemKind::TyAlias { bounds, .. } = &self.tcx.hir.get_item(alias.def)?.kind else {
            return None;
        };
        let mut found = None;
        for bound in bounds {
            let hir::GenericBound::Outlives(shorter) = *bound else {
                continue;
            };
            let Lifetime::Param(_, name) = shorter else {
                return (shorter == Lifetime::Static).then_some(None);
            };
            let own = self.lifetimes_of(alias.def).iter();
            let of_trait = self.tcx.assoc_container(alias.def);
            let of_trait = of_trait.map_or(&[][..], |def| self.lifetimes_of(def));
            let index = own.chain(of_trait).position(|other| *other == name)?;
            if found.is_some_and(|found| found != index) {
                return None;
            }
            found = Some(index);
        }
        found.map(Some)
    }

    /// The lifetimes and arguments of a type that its destructor doesn't look at: they are
    /// `#[may_dangle]`.
    fn dangling(&self, def: DefId, ty: Ty) -> (Vec<usize>, Vec<usize>) {
        let mut out = Vec::new();
        let mut lifetimes = Vec::new();
        let Some(drop) = self.tcx.lang_item("drop") else {
            return (lifetimes, out);
        };
        self.tcx.for_each_relevant_impl(drop, ty, |imp| {
            let Some(ItemKind::Impl(item)) = self.tcx.hir.get_item(imp).map(|item| &item.kind)
            else {
                return;
            };
            let TyKind::Adt(of, args) = *self.tcx.type_of(imp).kind() else {
                return;
            };
            if of != def {
                return;
            }
            if item.generics.may_dangle.is_empty() {
                return;
            }
            let own = self.self_type(imp).regions.into_iter();
            for (index, region) in own.take(self.lifetimes_of(def).len()).enumerate() {
                if let Region::Param(_, name) = region
                    && item.generics.may_dangle.contains(&name)
                {
                    lifetimes.push(index);
                }
            }
            for (index, arg) in args.as_slice().iter().enumerate() {
                if let Some(TyKind::Param(_, name)) = arg.as_ty().map(|ty| *ty.kind())
                    && item.generics.may_dangle.contains(&name)
                {
                    out.push(index);
                }
            }
        });
        (lifetimes, out)
    }

    /// The type arguments of a type whose own lifetimes were taken off `regions`.
    fn split_args(&self, args: Args, mut regions: &[u32]) -> Vec<Option<Typed>> {
        let args = args.as_slice().iter();
        args.map(|arg| {
            let ty = arg.as_ty()?;
            let (own, rest) = regions.split_at(self.count(ty));
            regions = rest;
            let regions = own.to_vec();
            Some(Typed { ty, regions })
        })
        .collect()
    }

    /// The type a pointer leads to, and the region of a reference.
    pub fn pointee(&self, of: &Typed) -> Option<(Typed, Option<u32>)> {
        let (ty, region, regions) = match *of.ty.kind() {
            TyKind::Ref(ty, _) => (ty, Some(of.regions[0]), &of.regions[1..]),
            TyKind::RawPtr(ty, _) => (ty, None, &of.regions[..]),
            TyKind::Adt(def, args) if self.tcx.adt_def(def).is_box => {
                let ty = args.ty(0);
                (ty, None, &of.regions[..self.count(ty)])
            }
            _ => return None,
        };
        let regions = regions.to_vec();
        Some((Typed { ty, regions }, region))
    }

    // ---------------------------------------------------------------------------------------
    // Relations

    /// Has `sub` be a subtype of `sup`. Types that differ aren't looked at.
    pub fn relate(&self, sub: &Typed, sup: &Typed, sink: &mut dyn Sink) {
        if sub.ty != sup.ty || sub.regions.is_empty() {
            return;
        }
        let pairs = sub.regions.iter().zip(&sup.regions);
        for ((&sub, &sup), variance) in pairs.zip(self.variances(sub.ty)) {
            if matches!(variance, Variance::Covariant | Variance::Invariant) {
                sink.outlives(sub, sup);
            }
            if matches!(variance, Variance::Contravariant | Variance::Invariant) {
                sink.outlives(sup, sub);
            }
        }
    }

    /// The same for a conversion that forgets what a pointer leads to: a length, or a type.
    pub fn unsize(&self, from: &Typed, to: &Typed, sink: &mut dyn Sink) {
        self.convert(from, to, false, sink);
    }

    fn convert(&self, from: &Typed, to: &Typed, invariant: bool, sink: &mut dyn Sink) {
        if from.ty == to.ty {
            return self.relate(from, to, sink);
        }
        let to_ty = to.ty.kind();
        match (*from.ty.kind(), *to_ty) {
            (_, TyKind::Dynamic(_)) => {
                // All in it lives as long as the object.
                for &part in &from.regions {
                    sink.outlives(part, to.regions[0]);
                }
                sink.type_outlives(from.ty, to.regions[0]);
            }
            (TyKind::Array(a, _), TyKind::Slice(b)) if a == b => {
                let elements = |typed: &Typed| Typed {
                    ty: a,
                    regions: typed.regions.clone(),
                };
                self.relate(&elements(from), &elements(to), sink);
                if invariant {
                    self.relate(&elements(to), &elements(from), sink);
                }
            }
            (TyKind::Adt(a, a_args), TyKind::Adt(b, b_args)) if a == b => {
                let count = self.lifetimes_of(a).len();
                let (own, rest) = from.regions.split_at(count);
                let (to_own, to_rest) = to.regions.split_at(count);
                for (&from, &to) in own.iter().zip(to_own) {
                    sink.outlives(from, to);
                }
                let from = self.split_args(a_args, rest);
                let to = self.split_args(b_args, to_rest);
                for pair in from.iter().zip(&to) {
                    if let (Some(from), Some(to)) = pair {
                        self.convert(from, to, invariant, sink);
                    }
                }
            }
            (TyKind::Ref(..) | TyKind::RawPtr(..), TyKind::Ref(..) | TyKind::RawPtr(..)) => {
                if let (Some((a, from)), Some((b, to))) = (self.pointee(from), self.pointee(to)) {
                    if let (Some(from), Some(to)) = (from, to) {
                        sink.outlives(from, to);
                    }
                    let mutable = matches!(to_ty, TyKind::Ref(_, Mutability::Mut));
                    self.convert(&a, &b, invariant || mutable, sink);
                }
            }
            _ => {}
        }
    }

    /// What the regions of a function are in a call: one of its own for each.
    pub fn call_regions(
        &self,
        given_types: &'a [Option<Typed>],
    ) -> impl FnMut(Region, &mut dyn Sink) -> u32 {
        let mut given: FxHashMap<Region, u32> = FxHashMap::default();
        move |region, sink| match region {
            Region::Static => STATIC,
            Region::Unknown | Region::Bound => sink.fresh(),
            _ => {
                if let Some(&known) = given.get(&region) {
                    return known;
                }
                let new = sink.fresh();
                given.insert(region, new);
                if let Region::Opaque(def, index) = region {
                    let (captured, types) = self.captures(def, index);
                    let types = if types { given_types } else { &[] };
                    let captured = captured.unwrap_or_else(|| {
                        let signature = self.signature(def);
                        let inputs = signature.iter().flat_map(|sig| &sig.inputs);
                        inputs.flat_map(|input| input.regions.clone()).collect()
                    });
                    for region in captured {
                        match region {
                            Region::Static
                            | Region::Unknown
                            | Region::Bound
                            | Region::Opaque(..) => {}
                            _ => {
                                let of = *given.entry(region).or_insert_with(|| sink.fresh());
                                sink.outlives(of, new);
                            }
                        }
                    }
                    for &of in types.iter().flatten().flat_map(|ty| &ty.regions) {
                        sink.outlives(of, new);
                    }
                }
                new
            }
        }
    }
}

/// The parameters that have to outlive all that `ty` does. Those of associated types can,
/// but don't have to.
pub fn params_in(ty: Ty) -> Vec<(u32, Symbol)> {
    fn find(ty: Ty, out: &mut Vec<(u32, Symbol)>) {
        if !ty.has_params() {
            return;
        }
        match *ty.kind() {
            TyKind::Param(index, name) => {
                if !out.contains(&(index, name)) {
                    out.push((index, name));
                }
            }
            TyKind::Ref(inner, _)
            | TyKind::RawPtr(inner, _)
            | TyKind::Slice(inner)
            | TyKind::Array(inner, _) => find(inner, out),
            TyKind::Tuple(types) => types.as_slice().iter().for_each(|&ty| find(ty, out)),
            TyKind::Adt(_, args) => {
                let types = args.as_slice().iter().filter_map(|arg| arg.as_ty());
                types.for_each(|ty| find(ty, out));
            }
            TyKind::Closure(_, args) => {
                let types = crate::traits::closure_upvars_from_args(args);
                types.into_iter().flatten().for_each(|ty| find(ty, out));
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    find(ty, &mut out);
    out
}

/// `&'a T: 'b` and the like: of types that aren't a parameter.
fn written_outlive(generics: &hir::Generics) -> Vec<(&hir::Ty, Lifetime)> {
    let mut out = Vec::new();
    for predicate in &generics.predicates {
        let hir::WherePredicate::Bound { ty, bounds } = predicate else {
            continue;
        };
        if let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = &ty.kind
            && let Res::TyParam { .. } | Res::SelfTyParam { .. } = path.res
        {
            continue;
        }
        out.extend(bounds.iter().filter_map(|bound| match bound {
            hir::GenericBound::Outlives(shorter) => Some((ty, *shorter)),
            _ => None,
        }));
    }
    out
}

/// What is said of type parameters, by their index.
fn bounds_of_params(
    generics: &hir::Generics,
) -> impl Iterator<Item = (u32, &Vec<hir::GenericBound>)> {
    generics.predicates.iter().filter_map(|predicate| {
        let hir::WherePredicate::Bound { ty, bounds } = predicate else {
            return None;
        };
        let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = &ty.kind else {
            return None;
        };
        match path.res {
            Res::TyParam { index, .. } => Some((index, bounds)),
            Res::SelfTyParam { .. } => Some((0, bounds)),
            _ => None,
        }
    })
}

/// `T: 'a`, by the parameter's index.
fn types_outlive(generics: &hir::Generics) -> impl Iterator<Item = (u32, Lifetime)> {
    bounds_of_params(generics).flat_map(|(index, bounds)| {
        bounds.iter().filter_map(move |bound| match bound {
            hir::GenericBound::Outlives(shorter) => Some((index, *shorter)),
            _ => None,
        })
    })
}

/// The number of `'static` in a body.
pub const STATIC: u32 = 0;

/// The parameters in what has no places: function types, and the arguments of trait objects.
fn mentions(ty: Ty, variance: Variance, f: &mut dyn FnMut(u32, Variance)) {
    if !ty.has_params() {
        return;
    }
    fn everything(ty: Ty, variance: Variance, f: &mut dyn FnMut(u32, Variance)) {
        struct Params<'a>(Variance, &'a mut dyn FnMut(u32, Variance));
        impl crate::fold::TypeFolder for Params<'_> {
            fn fold_ty(&mut self, ty: Ty) -> Ty {
                if let TyKind::Param(index, _) = *ty.kind() {
                    (self.1)(index, self.0);
                }
                crate::fold::super_fold_ty(ty, self)
            }
        }
        ty.fold(&mut Params(variance, f));
    }
    match *ty.kind() {
        TyKind::FnPtr(sig) => {
            for &input in sig.inputs() {
                // Not worked out further than this.
                let of = match input.kind() {
                    TyKind::Param(..) => Variance::Contravariant.within(variance),
                    _ => Variance::Invariant,
                };
                everything(input, of, f);
            }
            let of = match sig.output().kind() {
                TyKind::Param(..) => variance,
                _ => Variance::Invariant,
            };
            everything(sig.output(), of, f);
        }
        TyKind::Dynamic(_) => everything(ty, Variance::Invariant, f),
        TyKind::Ref(inner, _)
        | TyKind::RawPtr(inner, _)
        | TyKind::Slice(inner)
        | TyKind::Array(inner, _)
        | TyKind::Pat(inner, _) => mentions(inner, variance, f),
        TyKind::Tuple(types) => {
            for &ty in types.as_slice() {
                mentions(ty, variance, f);
            }
        }
        TyKind::Adt(_, args) => {
            for ty in args.as_slice().iter().filter_map(|arg| arg.as_ty()) {
                mentions(ty, variance, f);
            }
        }
        _ => {}
    }
}

/// The bounds of the `impl Trait` with this index in a type.
fn opaque(ty: &hir::Ty, index: u32) -> Option<&[hir::GenericBound]> {
    match &ty.kind {
        hir::TyKind::Opaque {
            index: own, bounds, ..
        } if *own == index => Some(bounds),
        hir::TyKind::Opaque { bounds, .. } | hir::TyKind::TraitObject(bounds) => {
            opaque_in_bounds(bounds, index)
        }
        hir::TyKind::Ref(_, _, ty)
        | hir::TyKind::Ptr(_, ty)
        | hir::TyKind::Slice(ty)
        | hir::TyKind::Array(ty, _)
        | hir::TyKind::Pat(ty, _) => opaque(ty, index),
        hir::TyKind::Tup(types) => types.iter().find_map(|ty| opaque(ty, index)),
        hir::TyKind::Path(hir::QPath::Resolved(_, path)) => opaque_in_path(path, index),
        _ => None,
    }
}

fn opaque_in_bounds(bounds: &[hir::GenericBound], index: u32) -> Option<&[hir::GenericBound]> {
    bounds.iter().find_map(|bound| match bound {
        hir::GenericBound::Trait { trait_ref, .. } => opaque_in_path(&trait_ref.path, index),
        _ => None,
    })
}

fn opaque_in_path(path: &hir::Path, index: u32) -> Option<&[hir::GenericBound]> {
    let args = path.segments.iter().filter_map(|s| s.args.as_deref());
    args.into_iter().find_map(|args| {
        let types = args.args.iter().find_map(|arg| match arg {
            hir::GenericArg::Type(ty) => opaque(ty, index),
            _ => None,
        });
        let constraints = args.constraints.iter();
        types.or_else(|| {
            constraints
                .into_iter()
                .find_map(|constraint| match &constraint.kind {
                    hir::AssocConstraintKind::Equality(ty) => opaque(ty, index),
                    hir::AssocConstraintKind::Bound(bounds) => opaque_in_bounds(bounds, index),
                    hir::AssocConstraintKind::EqualityConst(_) => None,
                })
        })
    })
}

/// The lifetimes the bounds of an `impl Trait` mention.
fn mentioned_in_bound(bound: &hir::GenericBound, out: &mut Vec<Lifetime>) {
    match bound {
        hir::GenericBound::Outlives(lifetime) => out.push(*lifetime),
        hir::GenericBound::Captures(lifetimes) => {
            out.extend(lifetimes.iter().copied());
        }
        hir::GenericBound::Trait { trait_ref, .. } => mentioned_in_path(&trait_ref.path, out),
    }
}

fn mentioned_in_path(path: &hir::Path, out: &mut Vec<Lifetime>) {
    out.extend(path.left_out.iter().flatten().copied());
    for args in path.segments.iter().filter_map(|s| s.args.as_deref()) {
        mentioned_in_args(args, out);
    }
}

fn mentioned_in_args(args: &hir::GenericArgs, out: &mut Vec<Lifetime>) {
    out.extend(args.lifetimes.iter().copied());
    for arg in &args.args {
        if let hir::GenericArg::Type(ty) = arg {
            mentioned_in(ty, out);
        }
    }
    for constraint in &args.constraints {
        match &constraint.kind {
            hir::AssocConstraintKind::Equality(ty) => mentioned_in(ty, out),
            hir::AssocConstraintKind::Bound(bounds) => {
                bounds
                    .iter()
                    .for_each(|bound| mentioned_in_bound(bound, out));
            }
            hir::AssocConstraintKind::EqualityConst(_) => {}
        }
    }
}

fn mentioned_in(ty: &hir::Ty, out: &mut Vec<Lifetime>) {
    match &ty.kind {
        hir::TyKind::Ref(lifetime, _, ty) => {
            out.push(*lifetime);
            mentioned_in(ty, out);
        }
        hir::TyKind::Ptr(_, ty)
        | hir::TyKind::Slice(ty)
        | hir::TyKind::Array(ty, _)
        | hir::TyKind::Pat(ty, _) => mentioned_in(ty, out),
        hir::TyKind::Tup(types) => types.iter().for_each(|ty| mentioned_in(ty, out)),
        hir::TyKind::FnPtr(pointer) => {
            let types = pointer.inputs.iter().chain(&pointer.output);
            types.for_each(|ty| mentioned_in(ty, out));
        }
        hir::TyKind::TraitObject(bounds) | hir::TyKind::Opaque { bounds, .. } => {
            bounds
                .iter()
                .for_each(|bound| mentioned_in_bound(bound, out));
        }
        hir::TyKind::Path(hir::QPath::Resolved(qself, path)) => {
            if let Some(qself) = qself {
                mentioned_in(qself, out);
            }
            mentioned_in_path(path, out);
        }
        hir::TyKind::Path(hir::QPath::TypeRelative(base, segment)) => {
            mentioned_in(base, out);
            if let Some(args) = segment.args.as_deref() {
                mentioned_in_args(args, out);
            }
        }
        _ => {}
    }
}
