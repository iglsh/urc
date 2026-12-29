//! Where borrows get to, by the lifetimes in the types of what they are put in.
//!
//! Every local's type has regions of its own. What a body does relates them: a value goes
//! only to where its lifetimes are long enough. A borrow gets to every region that its own is
//! related to like that, wherever in the body that is, as rustc has it.

use super::{At, Checker, is_within};
use crate::mir::*;
use std::cell::RefCell;
use std::sync::Arc;
use urc_hir::{self as hir, DefId, ExprKind, Lifetime, Mutability, StmtKind};
use urc_span::{FxHashMap, FxHashSet, Span, Symbol};
use urc_ty::regions::{
    Flows, Known, Region, Regions, STATIC, Signature, Sink, Spot, Typed, Variance, Written,
};
use urc_ty::traits::{NoClosures, ParamEnv, Solver};
use urc_ty::{Args, ClosureRef, Ty, TyKind};

/// The regions of a body.
pub(super) struct BodyRegions {
    edges: Vec<Edge>,
    /// Where the edges from each region begin.
    first: Vec<u32>,
    /// The local whose type has a region.
    of_local: Vec<Option<Local>>,
    /// Whether a region still has to be there when its local is dropped.
    dropped: Vec<bool>,
    /// Where closures keep what they have only while they are called.
    pub(super) escapes: Vec<Span>,
    /// Whether what a region has to outlive goes for the places before as well.
    backward: Vec<bool>,
    /// Those that go on after the body, and what they are for the function: its lifetimes.
    /// `'static` is the first.
    pub(super) universal: Vec<(u32, Region)>,
    pub(super) signature: Option<Arc<Signature>>,
    /// `longer: shorter` as far as the function says so.
    pub(super) known: Vec<(u32, u32)>,
    /// The regions of the borrows, by where they are made.
    pub(super) loans: Vec<(At, u32)>,
    pub(super) hidden: Vec<Hidden>,
    /// The type parameters that have to outlive a region.
    pub(super) params: Vec<ParamOutlives>,
    /// The type parameters that do, by their index, as far as the function says so.
    pub(super) known_params: Vec<(u32, u32)>,
    /// The type parameters of which the function says what isn't understood here.
    pub(super) unclear_params: Vec<u32>,
}

/// `T: 'a`, and where that has to be.
pub(super) struct ParamOutlives {
    pub(super) index: u32,
    pub(super) name: Symbol,
    pub(super) shorter: u32,
    pub(super) at: At,
}

/// What's behind an `impl Trait` that the function returns.
pub(super) struct Hidden {
    pub(super) parts: Vec<u32>,
    /// The lifetimes that can be in there.
    pub(super) captured: Vec<u32>,
}

/// `longer: shorter`, and why.
#[derive(Clone, Copy)]
pub(super) struct Edge {
    longer: u32,
    pub(super) shorter: u32,
    pub(super) cause: Cause,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Cause {
    pub(super) at: At,
    pub(super) kind: CauseKind,
}

/// What relates two regions, the first that is one to report first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum CauseKind {
    /// It's assigned to what the function returns.
    Return,
    /// It's an argument, is converted, or is assigned to a variable.
    Argument,
    Cast,
    Assignment,
    /// The program writes the type it has.
    Written,
    /// A bound of the function that's called.
    Bound,
    /// It's assigned to a temporary.
    Temporary,
    /// The function says so.
    Signature,
    /// The same for what it returns.
    Output,
    /// It may be in an `impl Trait`.
    Captured,
}

/// What a borrow gets to.
#[derive(Default)]
pub(super) struct Reach {
    pub(super) locals: Vec<Local>,
    /// Those it still has to be there for when they are dropped.
    pub(super) dropped: Vec<Local>,
    /// Whether it has to be there for longer than the body runs.
    pub(super) universal: bool,
    /// Whether it's in what the function returns.
    pub(super) returned: bool,
    /// Whether it's behind an `impl Trait` there that can only have what's `'static`.
    pub(super) hidden: bool,
}

impl BodyRegions {
    fn new(graph: Graph, of_local: Vec<Option<Local>>) -> BodyRegions {
        let mut first = vec![0u32; graph.count as usize + 1];
        for edge in &graph.edges {
            first[edge.longer as usize + 1] += 1;
        }
        for region in 1..first.len() {
            first[region] += first[region - 1];
        }
        let mut edges = graph.edges;
        edges.sort_by_key(|edge| edge.longer);
        BodyRegions {
            edges,
            first,
            of_local,
            dropped: Vec::new(),
            backward: Vec::new(),
            universal: Vec::new(),
            signature: None,
            known: Vec::new(),
            loans: Vec::new(),
            hidden: Vec::new(),
            params: graph.params,
            escapes: graph.escapes,
            known_params: Vec::new(),
            unclear_params: Vec::new(),
        }
    }

    fn from(&self, region: u32) -> &[Edge] {
        let region = region as usize;
        &self.edges[self.first[region] as usize..self.first[region + 1] as usize]
    }

    pub(super) fn reach(&self, region: u32) -> Reach {
        let mut reach = Reach::default();
        let mut seen = vec![false; self.first.len()];
        let mut stack = vec![region];
        while let Some(region) = stack.pop() {
            if std::mem::replace(&mut seen[region as usize], true) {
                continue;
            }
            reach.universal |= self.universal.iter().any(|&(other, _)| other == region);
            if let Some(local) = self.of_local[region as usize]
                && self.dropped[region as usize]
                && !reach.dropped.contains(&local)
            {
                reach.dropped.push(local);
            }
            if let Some(local) = self.of_local[region as usize]
                && !reach.locals.contains(&local)
            {
                reach.returned |= local == Local::RETURN;
                reach.locals.push(local);
            }
            let next = self.from(region).iter();
            if self.of_local[region as usize] == Some(Local::RETURN) {
                reach.hidden |= next.clone().any(|edge| {
                    let mut hidden = self
                        .hidden
                        .iter()
                        .filter(|hidden| hidden.captured.is_empty());
                    hidden.any(|hidden| hidden.parts.contains(&edge.shorter))
                });
            }
            let next = next.filter(|edge| edge.cause.kind != CauseKind::Output);
            stack.extend(next.map(|edge| edge.shorter));
        }
        reach
    }

    /// Where a borrow is that's made at `at`, going by what relates regions there and not
    /// anywhere: `next` has what comes after a place and `before` what comes before it, `is_live`
    /// whether a local is read later, or dropped.
    pub(super) fn places(
        &self,
        at: At,
        region: u32,
        next: &dyn Fn(At) -> Vec<At>,
        before: &dyn Fn(At) -> Vec<At>,
        is_live: &dyn Fn(Local, bool, At) -> bool,
    ) -> FxHashSet<(usize, usize)> {
        let mut places = FxHashSet::default();
        let mut seen = FxHashSet::from_iter([(at.block, at.index, region)]);
        let mut stack = vec![(at, region)];
        while let Some((at, region)) = stack.pop() {
            let mut add = |at: At, region: u32| {
                if seen.insert((at.block, at.index, region)) {
                    stack.push((at, region));
                }
            };
            for edge in self.from(region) {
                // What the function and the types in it say holds everywhere.
                let everywhere = matches!(
                    edge.cause.kind,
                    CauseKind::Signature | CauseKind::Output | CauseKind::Written
                );
                if everywhere || edge.cause.at == at {
                    add(at, edge.shorter);
                }
            }
            let universal = self.universal.iter().any(|&(other, _)| other == region);
            let live_at = |at: At| {
                universal
                    || self.of_local[region as usize]
                        .is_some_and(|local| is_live(local, self.dropped[region as usize], at))
            };
            for after in next(at) {
                if live_at(after) {
                    places.insert((after.block, after.index));
                    add(after, region);
                }
            }
            // What gets into something through a mutable reference to it was going to from where
            // the reference was made.
            if self.backward[region as usize] && live_at(at) {
                places.insert((at.block, at.index));
                before(at).into_iter().for_each(|at| add(at, region));
            }
        }
        places
    }

    /// The shortest ways from a region to all that it surely has to outlive: the last step to
    /// each.
    pub(super) fn paths(&self, region: u32) -> FxHashMap<u32, Edge> {
        let mut paths = FxHashMap::default();
        let mut queue = std::collections::VecDeque::from([region]);
        while let Some(from) = queue.pop_front() {
            for edge in self.from(from) {
                if edge.cause.kind != CauseKind::Captured
                    && edge.shorter != region
                    && !paths.contains_key(&edge.shorter)
                {
                    paths.insert(edge.shorter, *edge);
                    queue.push_back(edge.shorter);
                }
            }
        }
        paths
    }

    /// The steps from a region to `to`.
    pub(super) fn path(paths: &FxHashMap<u32, Edge>, mut to: u32) -> Vec<Edge> {
        let mut path = Vec::new();
        while let Some(edge) = paths.get(&to) {
            path.push(*edge);
            to = edge.longer;
        }
        path.reverse();
        path
    }
}

/// What a function says of its type parameters.
#[derive(Default)]
struct KnownParams {
    outlive: Vec<(u32, u32)>,
    unclear: Vec<u32>,
}

struct Graph {
    count: u32,
    edges: Vec<Edge>,
    /// Of what is related next.
    cause: Cause,
    /// What's behind `impl Trait`s, by their region.
    hidden: Vec<(u32, u32)>,
    params: Vec<ParamOutlives>,
    /// Where closures keep what they have only while they are called.
    escapes: Vec<Span>,
    /// The type parameters in a type.
    params_in: fn(Ty) -> Vec<(u32, Symbol)>,
}

impl Sink for Graph {
    fn fresh(&mut self) -> u32 {
        self.count += 1;
        self.count - 1
    }

    fn outlives(&mut self, longer: u32, shorter: u32) {
        if longer != shorter {
            self.edges.push(Edge {
                longer,
                shorter,
                cause: self.cause,
            });
        }
    }

    fn escapes(&mut self, span: Span) {
        if !self.escapes.contains(&span) {
            self.escapes.push(span);
        }
    }

    fn captures(&mut self, longer: u32, shorter: u32) {
        let kind = std::mem::replace(&mut self.cause.kind, CauseKind::Captured);
        self.outlives(longer, shorter);
        self.cause.kind = kind;
    }

    fn hidden(&mut self, of: u32, part: u32) {
        self.hidden.push((of, part));
    }

    fn type_outlives(&mut self, ty: Ty, shorter: u32) {
        for (index, name) in (self.params_in)(ty) {
            self.params.push(ParamOutlives {
                index,
                name,
                shorter,
                at: self.cause.at,
            });
        }
    }
}

/// Relates what a body does.
struct Relater<'a, 'b, 'h> {
    checker: &'a Checker<'b, 'h>,
    regions: &'a Regions<'a, 'h>,
    known: &'a Known,
    normalize: &'a dyn Fn(Ty) -> Ty,
    graph: Graph,
    locals: Vec<Typed>,
    loans: Vec<(At, u32)>,
    signature: Option<Arc<Signature>>,
    /// The lifetimes that the function has names for.
    named: FxHashMap<Region, u32>,
}

impl Checker<'_, '_> {
    pub(super) fn relate_regions(&self, known: &Known) -> BodyRegions {
        let infcx = urc_ty::infer::InferCtxt::new(self.tcx);
        let env = ParamEnv::for_item(self.tcx, self.hir.owner);
        let solver = Solver::new(self.tcx, &infcx, &env, &NoClosures).revealing();
        let normalize = |ty: Ty| {
            if !ty.can_normalize() {
                return ty;
            }
            let normalized = solver.normalize_revealing(ty, &mut Vec::new());
            infcx.resolve_vars(normalized)
        };
        let select = |trait_ref| solver.select_impl(trait_ref);
        let flows = |closure| super::flows(self.tcx, known, closure);
        let regions = Regions::new(self.tcx, known, &normalize, &select, &flows);
        let mut relater = Relater {
            checker: self,
            regions: &regions,
            known,
            normalize: &normalize,
            graph: Graph {
                count: 0,
                edges: Vec::new(),
                cause: Cause {
                    at: At { block: 0, index: 0 },
                    kind: CauseKind::Signature,
                },
                hidden: Vec::new(),
                params: Vec::new(),
                escapes: Vec::new(),
                params_in: urc_ty::regions::params_in,
            },
            locals: Vec::new(),
            loans: Vec::new(),
            signature: None,
            named: FxHashMap::default(),
        };
        relater.relate()
    }
}

impl<'h> Relater<'_, '_, 'h> {
    fn relate(&mut self) -> BodyRegions {
        assert_eq!(self.graph.fresh(), STATIC);
        let checker = self.checker;
        let body = &checker.c.body;
        let mut of_local = vec![None];
        let mut dropped = vec![false];
        let mut backward = vec![false];
        for (index, local) in body.locals.iter().enumerate() {
            let typed = self
                .regions
                .fresh((self.normalize)(local.ty), &mut self.graph);
            let first = of_local.len();
            of_local.resize(self.graph.count as usize, Some(Local(index as u32)));
            if index != 0 {
                let idle = self.regions.idle(checker.hir.owner, typed.ty);
                idle.into_iter()
                    .for_each(|region| of_local[first + region] = None);
            }
            if !typed.regions.is_empty() {
                dropped.extend(self.regions.dropped(typed.ty).iter());
            }
            // Only looked at by `places`.
            if !typed.regions.is_empty() && (checker.tcx.is_nightly)() {
                let variances = self.regions.variances(typed.ty).into_iter();
                backward.extend(
                    variances.map(|v| matches!(v, Variance::Invariant | Variance::Contravariant)),
                );
            }
            self.locals.push(typed);
        }
        let mut universal = vec![(STATIC, Region::Static)];
        let mut known = Vec::new();
        let mut params = KnownParams::default();
        let mut hidden = Vec::new();
        if let MirSource::Item(def) = body.source
            && !checker.c.is_coroutine
        {
            hidden = self.relate_signature(def, &mut universal, &mut known, &mut params);
        }
        self.relate_written_types();
        for &block in &checker.order {
            for index in 0..=checker.end(block) {
                let at = At { block, index };
                self.graph.cause.at = at;
                match (checker.statement(at), checker.terminator(at)) {
                    (Some(statement), _) => {
                        if let StatementKind::Assign(place, value) = &statement.kind {
                            self.relate_assignment(at, place, value);
                        }
                    }
                    (_, Some(terminator)) => {
                        if let TerminatorKind::Call {
                            func,
                            args,
                            destination,
                            ..
                        } = &terminator.kind
                        {
                            self.relate_call(at, func, args, destination);
                        }
                    }
                    _ => {}
                }
            }
        }
        if let MirSource::Closure(closure, ..) = body.source {
            let flows = Arc::new(self.find_flows());
            self.known.learn_flows(closure, flows);
        }
        of_local.resize(self.graph.count as usize, None);
        dropped.resize(self.graph.count as usize, false);
        backward.resize(self.graph.count as usize, false);
        let graph = Graph {
            count: self.graph.count,
            edges: std::mem::take(&mut self.graph.edges),
            cause: self.graph.cause,
            hidden: Vec::new(),
            params: std::mem::take(&mut self.graph.params),
            escapes: std::mem::take(&mut self.graph.escapes),
            params_in: self.graph.params_in,
        };
        BodyRegions {
            universal,
            known,
            signature: std::mem::take(&mut self.signature),
            loans: std::mem::take(&mut self.loans),
            hidden,
            dropped,
            backward,
            known_params: params.outlive,
            unclear_params: params.unclear,
            ..BodyRegions::new(graph, of_local)
        }
    }

    /// Has the arguments and the result be what the function says of them.
    fn relate_signature(
        &mut self,
        def: DefId,
        universal: &mut Vec<(u32, Region)>,
        known: &mut Vec<(u32, u32)>,
        params: &mut KnownParams,
    ) -> Vec<Hidden> {
        let Some(signature) = self.regions.signature(def) else {
            return Vec::new();
        };
        let args = self.checker.tcx.identity_args(def);
        let types = self.regions.fresh_args(args, &mut self.graph);
        let mut named: FxHashMap<Region, u32> = FxHashMap::default();
        for region in self.regions.declared(def) {
            let number = self.graph.fresh();
            named.insert(region, number);
            universal.push((number, region));
        }
        let opaques: RefCell<Vec<(u32, DefId, u32)>> = RefCell::default();
        let mut given = |region, graph: &mut dyn Sink| match region {
            Region::Static => STATIC,
            Region::Unknown | Region::Bound => graph.fresh(),
            Region::Opaque(def, index) => {
                let number = graph.fresh();
                opaques.borrow_mut().push((number, def, index));
                number
            }
            _ => *named.entry(region).or_insert_with(|| {
                let number = graph.fresh();
                universal.push((number, region));
                number
            }),
        };
        let container = self.checker.tcx.assoc_container(def);
        for template in container.map_or(Vec::new(), |imp| self.regions.header(imp)) {
            let graph = &mut self.graph;
            let typed = (self.regions).instantiate(&template, args, &types, &mut given, graph);
            known.extend(self.regions.implied(&typed));
            params
                .outlive
                .extend(self.regions.implied_for_params(&typed));
        }
        for (index, input) in signature.inputs.iter().enumerate() {
            let graph = &mut self.graph;
            let typed = (self.regions).instantiate(input, args, &types, &mut given, graph);
            known.extend(self.regions.implied(&typed));
            params
                .outlive
                .extend(self.regions.implied_for_params(&typed));
            if let Some(local) = self.locals.get(index + 1) {
                self.regions.relate(&typed, local, &mut self.graph);
                self.regions.relate(local, &typed, &mut self.graph);
            }
        }
        let graph = &mut self.graph;
        let output = &signature.output;
        let output = (self.regions).instantiate(output, args, &types, &mut given, graph);
        known.extend(self.regions.implied(&output));
        params
            .outlive
            .extend(self.regions.implied_for_params(&output));
        for &(longer, shorter) in &signature.outlives {
            known.push((given(longer, graph), given(shorter, graph)));
        }
        for &(param, shorter) in &signature.types_outlive {
            params.outlive.push((param, given(shorter, graph)));
        }
        let (forever, unclear) = self.regions.outlive_by_traits(def);
        (params.outlive).extend(forever.into_iter().map(|param| (param, STATIC)));
        params.unclear = unclear;
        graph.cause.kind = CauseKind::Output;
        self.regions.relate(&self.locals[0], &output, graph);
        self.signature = Some(signature);
        let parts = std::mem::take(&mut graph.hidden);
        let mut hidden = Vec::new();
        for (opaque, def, index) in opaques.take() {
            let parts = parts.iter().filter(|&&(of, _)| of == opaque);
            let parts: Vec<u32> = parts.map(|&(_, part)| part).collect();
            for shorter in self.regions.opaque_outlives(def, index) {
                let shorter = given(shorter, graph);
                parts.iter().for_each(|&part| graph.outlives(part, shorter));
            }
            if index == urc_ty::ty::ASYNC_FUTURE {
                continue;
            }
            let captured = self.regions.captured(def, index).map(|captured| {
                let captured = captured.into_iter().map(|region| given(region, graph));
                captured.collect::<Vec<u32>>()
            });
            hidden.push((parts, captured));
        }
        self.named = named;
        let all: Vec<u32> = (universal.iter().skip(1))
            .map(|&(number, _)| number)
            .collect();
        let hidden = hidden.into_iter().map(|(parts, captured)| Hidden {
            parts,
            captured: captured.unwrap_or_else(|| all.clone()),
        });
        hidden.collect()
    }

    /// The type `ty` with the lifetimes that the program writes for it, if it does.
    fn written(&mut self, written: Written<'_>, ty: Ty) -> Option<Typed> {
        let template = (self.regions).written(self.checker.hir.owner, written, ty)?;
        let regions = template.regions.into_iter();
        let regions = regions.map(|region| number(&self.named, region, &mut self.graph));
        Some(Typed {
            ty,
            regions: regions.collect(),
        })
    }

    /// Has the places that the program writes a type for be of that.
    fn relate_written_types(&mut self) {
        let checker = self.checker;
        for (index, (place, written, exact)) in checker.c.facts.types.iter().enumerate() {
            let is = self.place(place);
            if let Some(typed) = self.written(Written::Ty(written), is.ty) {
                self.graph.cause = Cause {
                    at: At {
                        block: At::WRITTEN,
                        index,
                    },
                    kind: CauseKind::Written,
                };
                self.regions.relate(&is, &typed, &mut self.graph);
                if *exact {
                    self.regions.relate(&typed, &is, &mut self.graph);
                }
            }
        }
    }

    // ---------------------------------------------------------------------------------------
    // Places

    fn place(&mut self, place: &Place) -> Typed {
        let mut typed = self.locals[place.local.index()].clone();
        let mut variant = 0;
        for element in &place.projection {
            typed = match element {
                PlaceElem::Deref => match self.regions.pointee(&typed) {
                    Some((inner, _)) => inner,
                    None => return self.unknown_place(place),
                },
                PlaceElem::Field(field, ty) => {
                    let ty = (self.normalize)(*ty);
                    let field = (self.regions).field(&typed, variant, *field, ty, &mut self.graph);
                    variant = 0;
                    field
                }
                PlaceElem::Downcast(index) => {
                    variant = *index;
                    typed
                }
                PlaceElem::Index(_) | PlaceElem::ConstantIndex { .. } => match *typed.ty.kind() {
                    TyKind::Array(ty, _) | TyKind::Slice(ty) => Typed { ty, ..typed },
                    _ => return self.unknown_place(place),
                },
                PlaceElem::Subslice { .. } => {
                    let tcx = self.checker.tcx;
                    let ty = crate::mono::projection_ty(tcx, typed.ty, element);
                    Typed { ty, ..typed }
                }
            };
        }
        typed
    }

    fn unknown_place(&mut self, place: &Place) -> Typed {
        let ty = (self.normalize)(self.checker.place_ty(place));
        self.regions.fresh(ty, &mut self.graph)
    }

    fn operand(&mut self, operand: &Operand) -> Typed {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place(place),
            Operand::Constant(constant) => {
                let ty = (self.normalize)(constant.ty);
                let typed = self.regions.fresh(ty, &mut self.graph);
                self.relate_constant(&constant.kind, &typed);
                typed
            }
        }
    }

    /// Has a constant or a pointer to a static be of the type that's declared.
    fn relate_constant(&mut self, value: &ConstValue, typed: &Typed) {
        let (def, typed) = match *value {
            ConstValue::Item(def, _) => (def, Some(typed.clone())),
            ConstValue::StaticRef(def) => {
                let to = self.regions.pointee(typed);
                (def, to.map(|(typed, _)| typed))
            }
            _ => return,
        };
        let Some(typed) = typed.filter(|typed| !typed.regions.is_empty()) else {
            return;
        };
        let declared = self.regions.of_value(def);
        let Some(declared) = declared.filter(|of| of.ty == typed.ty) else {
            return;
        };
        for (&region, of) in declared.regions.iter().zip(typed.regions) {
            if region == Region::Static {
                self.graph.outlives(STATIC, of);
                self.graph.outlives(of, STATIC);
            }
        }
    }

    // ---------------------------------------------------------------------------------------
    // What relates them

    /// Why what's put into a place has to live as long as it.
    fn cause_of(&self, place: &Place) -> CauseKind {
        match place.is_local() {
            true if place.local == Local::RETURN => CauseKind::Return,
            true if self.checker.variable(place.local).is_none() => CauseKind::Temporary,
            _ => CauseKind::Assignment,
        }
    }

    fn relate_assignment(&mut self, at: At, place: &Place, value: &Rvalue) {
        self.graph.cause.kind = match (self.cause_of(place), value) {
            (CauseKind::Return, _) => CauseKind::Return,
            (_, Rvalue::Cast(..)) => CauseKind::Cast,
            (cause, _) => cause,
        };
        if self.regions.count(self.checker.place_ty(place)) == 0 {
            return;
        }
        let mut to = self.place(place);
        let statement = (BasicBlock(at.block as u32), at.index);
        if let Some(&written) = self.checker.c.facts.values.get(&statement)
            && let Some(typed) = self.written(written, to.ty)
        {
            self.regions.relate(&typed, &to, &mut self.graph);
            to = typed;
        }
        match value {
            Rvalue::Use(operand) => {
                let from = self.operand(operand);
                self.regions.relate(&from, &to, &mut self.graph);
            }
            Rvalue::CopyForDeref(from) => {
                let from = self.place(from);
                self.regions.relate(&from, &to, &mut self.graph);
            }
            Rvalue::Repeat(operand, _) => {
                if let TyKind::Array(ty, _) = *to.ty.kind() {
                    let from = self.operand(operand);
                    let to = Typed { ty, ..to };
                    self.regions.relate(&from, &to, &mut self.graph);
                }
            }
            Rvalue::Ref(_, of) => {
                let Some((pointee, Some(region))) = self.regions.pointee(&to) else {
                    return;
                };
                let from = self.place(of);
                self.regions.relate(&from, &pointee, &mut self.graph);
                if matches!(to.ty.kind(), TyKind::Ref(_, Mutability::Mut)) {
                    self.regions.relate(&pointee, &from, &mut self.graph);
                }
                self.relate_reborrow(of, region);
                self.loans.push((at, region));
            }
            Rvalue::RawPtr(_, of) => {
                if let Some((pointee, _)) = self.regions.pointee(&to) {
                    let from = self.place(of);
                    self.regions.relate(&from, &pointee, &mut self.graph);
                }
            }
            Rvalue::Cast(kind, operand, _) => {
                let from = self.operand(operand);
                match kind {
                    CastKind::Unsize => self.regions.unsize(&from, &to, &mut self.graph),
                    CastKind::PtrToPtr => {
                        if let (Some((from, _)), Some((to, _))) =
                            (self.regions.pointee(&from), self.regions.pointee(&to))
                        {
                            self.regions.relate(&from, &to, &mut self.graph);
                        }
                    }
                    _ => {}
                }
            }
            Rvalue::Aggregate(kind, operands) => self.relate_aggregate(kind, operands, &to),
            _ => {}
        }
    }

    /// A borrow of what a reference leads to lives as long as that one at most.
    fn relate_reborrow(&mut self, of: &Place, region: u32) {
        for i in (0..of.projection.len()).rev() {
            if of.projection[i] != PlaceElem::Deref {
                continue;
            }
            let pointer = self.place(&Place {
                local: of.local,
                projection: of.projection[..i].to_vec(),
            });
            match *pointer.ty.kind() {
                TyKind::Ref(_, mutability) => {
                    self.graph.outlives(pointer.regions[0], region);
                    if mutability == Mutability::Not {
                        return;
                    }
                }
                TyKind::Adt(..) => {}
                _ => return,
            }
        }
    }

    fn relate_aggregate(&mut self, kind: &AggregateKind, operands: &[Operand], to: &Typed) {
        if let AggregateKind::Closure(closure, _) = kind {
            self.check_kept(*closure);
        }
        for (index, operand) in operands.iter().enumerate() {
            if matches!(operand, Operand::Constant(_)) {
                continue;
            }
            let from = self.operand(operand);
            if from.regions.is_empty() {
                continue;
            }
            let part = match kind {
                AggregateKind::Array(_) => match *to.ty.kind() {
                    TyKind::Array(ty, _) => Typed {
                        ty,
                        regions: to.regions.clone(),
                    },
                    _ => return,
                },
                AggregateKind::Tuple | AggregateKind::Closure(..) => {
                    (self.regions).field(to, 0, index as u32, from.ty, &mut self.graph)
                }
                AggregateKind::Adt(_, variant, _, field) => {
                    let field = field.unwrap_or(index as u32);
                    (self.regions).field(to, *variant, field, from.ty, &mut self.graph)
                }
                AggregateKind::Coroutine(..) => {
                    if let &[all] = &to.regions[..] {
                        for &part in &from.regions {
                            self.graph.outlives(part, all);
                        }
                    }
                    continue;
                }
                AggregateKind::RawPtr(..) => return,
            };
            self.regions.relate(&from, &part, &mut self.graph);
        }
    }

    /// Looks at what a closure does with the references it says it's called with, if nothing
    /// but its parameters says what they are: `let f = |x: &T| …;`
    fn check_kept(&mut self, closure: ClosureRef) {
        let checker = self.checker;
        if closure.body != checker.id.0 {
            return;
        }
        let data = &checker.hir.closures[closure.index as usize];
        let is_bound = |index: u32| {
            let written = data
                .params
                .get(index as usize)
                .and_then(|(_, ty)| ty.as_ref());
            written.is_some_and(|ty| {
                matches!(
                    ty.kind,
                    hir::TyKind::Ref(Lifetime::Inferred | Lifetime::Bound, ..)
                )
            })
        };
        if !(0..data.params.len() as u32).any(is_bound) {
            return;
        }
        let is_kept = |e: &hir::Expr| match &e.kind {
            ExprKind::Block(block, _) => block.stmts.iter().any(|statement| {
                matches!(statement.kind, StmtKind::Let { init: Some(init), .. }
                    if matches!(checker.hir.expr(init).kind, ExprKind::Closure(id)
                        if id.0 == closure.index))
            }),
            _ => false,
        };
        if !checker.hir.exprs.iter().any(is_kept) {
            return;
        }
        let Some(flows) = super::flows(checker.tcx, self.known, closure) else {
            return;
        };
        for (&(from, _), &span) in &flows.kept {
            if matches!(from, Spot::Input(index, 0) if is_bound(index)) {
                self.graph.escapes(span);
            }
        }
    }

    fn relate_call(&mut self, at: At, func: &Operand, args: &[Operand], destination: &Place) {
        let Operand::Constant(func) = func else {
            return;
        };
        let given: Vec<Typed> = args.iter().map(|arg| self.operand(arg)).collect();
        let has_regions = given.iter().any(|arg| !arg.regions.is_empty());
        if let TyKind::Closure(closure, _) = *func.ty.kind() {
            if has_regions {
                self.relate_closure_call(closure, &given, destination);
            }
            return;
        }
        let TyKind::FnDef(def, fn_args) = *func.ty.kind() else {
            return;
        };
        let Some(signature) = self.regions.signature(def) else {
            return;
        };
        let block = BasicBlock(at.block as u32);
        let callee = self.checker.c.facts.callees.get(&block).copied();
        if !has_regions && signature.types_outlive.is_empty() && callee.is_none() {
            return;
        }
        self.graph.cause.kind = CauseKind::Argument;
        let fn_args = self.normalize_args(fn_args);
        let types = self.regions.fresh_args(fn_args, &mut self.graph);
        let mut regions = self.regions.call_regions(&types);
        for (input, given) in signature.inputs.iter().zip(&given) {
            let graph = &mut self.graph;
            let input = (self.regions).instantiate(input, fn_args, &types, &mut regions, graph);
            // That there is such a type says something as well.
            if input.regions.len() > 1 {
                for (longer, shorter) in self.regions.implied(&input) {
                    graph.outlives(longer, shorter);
                }
            }
            self.regions.relate(given, &input, graph);
        }
        let graph = &mut self.graph;
        if let Some(callee) = callee {
            let named = &self.named;
            let owner = self.checker.hir.owner;
            let called = (def, fn_args, &types[..]);
            let mut own = |region, sink: &mut dyn Sink| number(named, region, sink);
            (self.regions).relate_written(owner, callee, called, &mut regions, &mut own, graph);
        }
        graph.cause.kind = CauseKind::Bound;
        for &(longer, shorter) in &signature.outlives {
            let longer = regions(longer, graph);
            let shorter = regions(shorter, graph);
            graph.outlives(longer, shorter);
        }
        for &(param, shorter) in &signature.types_outlive {
            if let Some(Some(typed)) = types.get(param as usize) {
                let shorter = regions(shorter, graph);
                for &part in &typed.regions {
                    graph.outlives(part, shorter);
                }
                graph.type_outlives(typed.ty, shorter);
            }
        }
        (self.regions).relate_bounds(def, fn_args, &types, graph);
        (self.regions).relate_fn_bounds(def, fn_args, &types, &mut regions, graph);
        let output = &signature.output;
        let output = (self.regions).instantiate(output, fn_args, &types, &mut regions, graph);
        drop(regions);
        if !output.regions.is_empty() {
            let to = self.place(destination);
            self.graph.cause.kind = self.cause_of(destination);
            self.regions.relate(&output, &to, &mut self.graph);
        }
        self.graph.cause.kind = CauseKind::Bound;
        for (written, callee) in self.closures_as_objects(def, args) {
            let callee = self.operand(&callee);
            let Some((callee, _)) = self.regions.pointee(&callee) else {
                continue;
            };
            let called = (def, fn_args, &types[..]);
            (self.regions).relate_fn_object(called, written, &callee, &mut self.graph);
        }
    }

    /// The closures that are given to `def` as trait objects, with the types it has for them.
    fn closures_as_objects(&self, def: DefId, args: &[Operand]) -> Vec<(&'h hir::Ty, Operand)> {
        let checker = self.checker;
        let has_objects = args.iter().any(|arg| {
            let place = arg.place().filter(|place| place.is_local());
            place.is_some_and(|place| is_object(checker.c.body.local_ty(place.local)))
        });
        let Some(hir::ItemKind::Fn(item)) =
            (checker.tcx.hir.get_item(def).map(|item| &item.kind)).filter(|_| has_objects)
        else {
            return Vec::new();
        };
        let mut found = Vec::new();
        for (written, arg) in item.sig.inputs.iter().zip(args) {
            let Some(local) = arg.place().filter(|p| p.is_local()).map(|p| p.local) else {
                continue;
            };
            if is_object(checker.c.body.local_ty(local))
                && let Some(closure) = checker.closure_behind(local, 0)
            {
                found.push((written, closure));
            }
        }
        found
    }

    /// The first of `given` is the closure, or a reference to it.
    fn relate_closure_call(&mut self, closure: ClosureRef, given: &[Typed], destination: &Place) {
        let Some((environment, inputs)) = given.split_first() else {
            return;
        };
        let captured = match environment.ty.kind() {
            TyKind::Ref(..) => &environment.regions[1..],
            _ => &environment.regions[..],
        };
        self.graph.cause.kind = CauseKind::Argument;
        let output = self.place(destination);
        (self.regions).relate_closure(closure, captured, inputs, &output, &mut self.graph);
    }

    /// Whether a place is behind a shared reference or raw pointer that is met after the first
    /// `from` steps to it.
    fn is_through_shared(&self, place: &Place, from: usize) -> bool {
        (from..place.projection.len()).any(|index| {
            let pointer = self.checker.part_ty(place, index);
            place.projection[index] == PlaceElem::Deref
                && matches!(
                    pointer.kind(),
                    TyKind::Ref(_, Mutability::Not) | TyKind::RawPtr(..)
                )
        })
    }

    /// Where the closure this is the body of puts what it gets.
    fn find_flows(&mut self) -> Flows {
        let mut flows = Flows::default();
        // The regions that something can come from, and those it can get to.
        let mut from: Vec<(u32, Spot)> = Vec::new();
        let mut to: FxHashMap<u32, Vec<Spot>> = FxHashMap::default();
        to.insert(STATIC, vec![Spot::Static]);
        let mut both = |region: u32, spot: Spot| {
            from.push((region, spot));
            to.entry(region).or_default().push(spot);
        };
        let body = &self.checker.c.body;
        // The first argument is the closure.
        for (index, typed) in self.locals[1..=body.arg_count].iter().skip(1).enumerate() {
            flows.inputs.push(typed.regions.len());
            for (number, &region) in typed.regions.iter().enumerate() {
                both(region, Spot::Input(index as u32, number as u32));
            }
        }
        flows.output = self.locals[0].regions.len();
        for (number, &region) in self.locals[0].regions.iter().enumerate() {
            to.entry(region)
                .or_default()
                .push(Spot::Output(number as u32));
        }
        for (place, borrowed) in &self.checker.c.captured {
            if *borrowed {
                let spot = Spot::Captured(flows.captured as u32);
                flows.captured += 1;
                for &(at, region) in &self.loans {
                    if let Some(StatementKind::Assign(_, Rvalue::Ref(_, of))) =
                        self.checker.statement(at).map(|statement| &statement.kind)
                        && is_within(of, place)
                        && !self.is_through_shared(of, place.projection.len())
                    {
                        from.push((region, spot));
                    }
                }
            }
            for region in self.place(place).regions {
                let spot = Spot::Captured(flows.captured as u32);
                flows.captured += 1;
                from.push((region, spot));
                to.entry(region).or_default().push(spot);
            }
        }
        let mut next: FxHashMap<u32, Vec<(u32, bool, At)>> = FxHashMap::default();
        for edge in &self.graph.edges {
            let is_sure = edge.cause.kind != CauseKind::Captured;
            (next.entry(edge.longer).or_default()).push((edge.shorter, is_sure, edge.cause.at));
        }
        for (region, spot) in from {
            // What's sure first.
            let mut found = FxHashSet::default();
            for only_sure in [true, false] {
                let mut seen = FxHashSet::from_iter([region]);
                let mut stack = vec![(region, None)];
                while let Some((at, by)) = stack.pop() {
                    for &other in to.get(&at).into_iter().flatten() {
                        if other != spot && found.insert(other) {
                            flows.all.push((spot, other, only_sure));
                            if let (Spot::Input(..), Spot::Captured(_) | Spot::Static, Some(by)) =
                                (spot, other, by)
                            {
                                (flows.kept).insert((spot, other), self.checker.whole_span(by));
                            }
                        }
                    }
                    for &(shorter, is_sure, by) in next.get(&at).into_iter().flatten() {
                        if (is_sure || !only_sure) && seen.insert(shorter) {
                            stack.push((shorter, Some(by)));
                        }
                    }
                }
            }
        }
        flows
    }

    fn normalize_args(&self, args: Args) -> Args {
        let args = args.as_slice().iter().map(|arg| match arg {
            urc_ty::GenericArg::Ty(ty) => urc_ty::GenericArg::Ty((self.normalize)(*ty)),
            other => *other,
        });
        Args::new(&args.collect::<Vec<_>>())
    }
}

/// Whether a type is a pointer to a trait object.
fn is_object(ty: Ty) -> bool {
    match *ty.kind() {
        TyKind::Ref(inner, _) => matches!(inner.kind(), TyKind::Dynamic(_)),
        TyKind::Adt(_, args) => args.as_slice().first().is_some_and(|arg| {
            (arg.as_ty()).is_some_and(|ty| matches!(ty.kind(), TyKind::Dynamic(_)))
        }),
        _ => false,
    }
}

impl Checker<'_, '_> {
    /// What a temporary was converted from, if that's a pointer to a closure.
    fn closure_behind(&self, local: Local, depth: u32) -> Option<Operand> {
        if self.variable(local).is_some() || depth > 4 {
            return None;
        }
        let values = self.order.iter().flat_map(|&block| {
            let statements = &self.c.body.blocks[block].stmts;
            statements
                .iter()
                .filter_map(|statement| match &statement.kind {
                    StatementKind::Assign(place, value) if *place == Place::local(local) => {
                        Some(value)
                    }
                    _ => None,
                })
        });
        for value in values {
            match value {
                Rvalue::Cast(CastKind::Unsize, from, _) => {
                    let inner = match *self.place_ty(from.place()?).kind() {
                        TyKind::Ref(inner, _) => inner,
                        TyKind::Adt(_, args) => args.as_slice().first()?.as_ty()?,
                        _ => return None,
                    };
                    let is_closure = matches!(inner.kind(), TyKind::Closure(..));
                    return is_closure.then(|| from.clone());
                }
                Rvalue::Use(from) => {
                    let place = from.place().filter(|place| place.is_local())?;
                    return self.closure_behind(place.local, depth + 1);
                }
                Rvalue::Ref(_, place) if place.projection[..] == [PlaceElem::Deref] => {
                    return self.closure_behind(place.local, depth + 1);
                }
                _ => return None,
            }
        }
        None
    }
}

/// The number of a region that a body writes.
fn number(named: &FxHashMap<Region, u32>, region: Region, sink: &mut dyn Sink) -> u32 {
    match region {
        Region::Static => STATIC,
        _ => match named.get(&region) {
            Some(&number) => number,
            None => sink.fresh(),
        },
    }
}
