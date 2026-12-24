//! What a closure captures: the places its body uses, as precisely as rustc does.
//!
//! The body is walked like rustc's `ExprUseVisitor`: every place rooted in a variable from
//! outside is borrowed, copied or moved. In the 2021 edition and later a closure captures
//! those places themselves (`p.a`, `*r`), cut short where a finer capture would be unsound
//! or useless; before that, whole variables. A place and one inside it become one capture.

use super::{Adjust, CaptureKind, CaptureProj, FnCtxt, Upvar};
use crate::collect::ClosureKind;
use crate::ty::*;
use urc_hir as hir;
use urc_hir::{ExprId, ExprKind, LocalId, Mutability, PatId, PatKind, Res};
use urc_span::{FxHashSet, Symbol};

/// A place rooted in a variable from outside the closure.
#[derive(Clone, Debug)]
struct Place {
    root: LocalId,
    root_ty: Ty,
    /// Each step and the type after it.
    projs: Vec<(Step, Ty)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    Deref,
    Field(u32),
    /// An element of an array or slice.
    Element,
}

impl Place {
    fn ty(&self) -> Ty {
        self.projs.last().map_or(self.root_ty, |p| p.1)
    }

    fn ty_before(&self, i: usize) -> Ty {
        match i.checked_sub(1) {
            Some(i) => self.projs[i].1,
            None => self.root_ty,
        }
    }

    fn step(mut self, step: Step, ty: Ty) -> Place {
        self.projs.push((step, ty));
        self
    }

    fn first_deref(&self) -> Option<usize> {
        self.projs.iter().position(|p| p.0 == Step::Deref)
    }
}

/// The captures of a closure's body and the weakest `Fn*` trait it implements.
pub(super) struct Captures {
    pub kind: ClosureKind,
    pub upvars: Vec<Upvar>,
    /// Outside variables the body names, captured or not.
    pub mentioned: Vec<LocalId>,
}

pub(super) struct Visitor<'f, 'a, 'h> {
    fcx: &'f FnCtxt<'a, 'h>,
    closure: &'h hir::ClosureData,
    inside: FxHashSet<LocalId>,
    mentioned: Vec<LocalId>,
    uses: Vec<(Place, CaptureKind)>,
    /// A moved place's type isn't known well enough yet to tell whether it's `Copy`.
    uncertain: bool,
    force: bool,
}

fn stronger(a: CaptureKind, b: CaptureKind) -> CaptureKind {
    let rank = |k| match k {
        CaptureKind::ByRef(Mutability::Not) => 0,
        CaptureKind::ByRef(Mutability::Mut) => 1,
        CaptureKind::ByValue => 2,
    };
    if rank(a) >= rank(b) { a } else { b }
}

impl<'f, 'a, 'h> Visitor<'f, 'a, 'h> {
    fn new(fcx: &'f FnCtxt<'a, 'h>, closure: &'h hir::ClosureData, force: bool) -> Self {
        let mut inside = FxHashSet::default();
        for (p, _) in &closure.params {
            fcx.collect_bindings(*p, &mut inside);
        }
        Visitor {
            fcx,
            closure,
            inside,
            mentioned: Vec::new(),
            uses: Vec::new(),
            uncertain: false,
            force,
        }
    }

    /// Whether the closure names any variable from outside it.
    pub(super) fn mentions_outside(fcx: &'f FnCtxt<'a, 'h>, closure: &'h hir::ClosureData) -> bool {
        let mut v = Visitor::new(fcx, closure, false);
        v.find_mentioned(closure.body);
        !v.mentioned.is_empty()
    }

    /// `None` when a type that decides a capture is still unknown (unless `force`d).
    pub(super) fn run(
        fcx: &'f FnCtxt<'a, 'h>,
        closure: &'h hir::ClosureData,
        force: bool,
    ) -> Option<Captures> {
        let mut v = Visitor::new(fcx, closure, force);
        v.find_mentioned(closure.body);
        v.consume(closure.body);
        if v.uncertain && !force {
            return None;
        }
        Some(v.finish())
    }

    // ---------------------------------------------------------------------------------------
    // From uses to captures

    fn finish(self) -> Captures {
        let fcx = self.fcx;
        let c = self.closure;
        let krate = fcx.tcx.hir.def_krates[fcx.owner.0 as usize];
        let precise = fcx.tcx.hir.crate_editions[krate as usize] >= urc_span::Edition::E2021;
        let mut uses = self.uses;
        let whole = |local: LocalId, kind| {
            let place = Place {
                root: local,
                root_ty: fcx.resolve(fcx.r.borrow().local_tys[local.index()]),
                projs: Vec::new(),
            };
            (place, kind)
        };
        if !precise {
            let mentioned = self.mentioned.iter();
            uses.extend(mentioned.map(|&l| whole(l, CaptureKind::ByRef(Mutability::Not))));
        }
        // An `async` closure's parameters belong to its future whatever that does with them.
        uses.extend(c.owned.iter().map(|&l| whole(l, CaptureKind::ByValue)));

        let mut kind = ClosureKind::Fn;
        let mut own_all = false;
        let mut captures: Vec<(Place, CaptureKind)> = Vec::new();
        for (place, use_) in &uses {
            if c.owned.contains(&place.root) {
                continue;
            }
            match use_ {
                CaptureKind::ByValue => {
                    kind = ClosureKind::FnOnce;
                    // The coroutine of a `move` closure borrows from the closure's
                    // environment, unless it moves something out of it.
                    own_all |= c.lent;
                }
                CaptureKind::ByRef(Mutability::Mut) if kind == ClosureKind::Fn => {
                    kind = ClosureKind::FnMut;
                }
                CaptureKind::ByRef(_) => {}
            }
        }
        for (place, use_) in uses {
            let owned = c.owned.contains(&place.root);
            let (mut place, mut use_) = (cut(fcx, place), use_);
            if owned {
                place.projs.clear();
                use_ = CaptureKind::ByValue;
            } else if c.by_move || own_all {
                // Data behind a reference isn't moved: the reference is.
                if let Some(i) = place.first_deref() {
                    if c.by_move || !matches!(place.ty_before(i).kind(), TyKind::Ref(..)) {
                        place.projs.truncate(i);
                        use_ = CaptureKind::ByValue;
                    }
                } else {
                    use_ = CaptureKind::ByValue;
                }
            } else if use_ == CaptureKind::ByValue
                && let Some(i) = place.first_deref()
            {
                place.projs.truncate(i);
            }
            if use_ == CaptureKind::ByValue {
                // Nothing can be moved out of a type with a destructor.
                let copy = fcx.is_copy(place.ty());
                let dropped = (0..place.projs.len()).find(|&i| {
                    !copy
                        && matches!(*place.ty_before(i).kind(), TyKind::Adt(d, _)
                                if fcx.tcx.has_drop_impl(d))
                });
                if let Some(i) = dropped {
                    place.projs.truncate(i);
                }
            } else {
                // No reference to a field of a packed struct.
                let packed = (0..place.projs.len()).find(|&i| {
                    matches!(place.projs[i].0, Step::Field(_))
                        && matches!(*place.ty_before(i).kind(), TyKind::Adt(d, _)
                            if fcx.tcx.adt_def(d).repr.packed.is_some())
                });
                if let Some(i) = packed {
                    place.projs.truncate(i);
                }
            }
            if c.lent && use_ != CaptureKind::ByValue {
                // The by-move version of the coroutine takes the box itself.
                let boxed = (0..place.projs.len()).find(|&i| {
                    place.projs[i].0 == Step::Deref
                        && matches!(place.ty_before(i).kind(), TyKind::Adt(..))
                });
                if let Some(i) = boxed {
                    place.projs.truncate(i);
                }
                // Copying a shared reference is as good as borrowing it, and doesn't lend.
                if use_ == CaptureKind::ByRef(Mutability::Not)
                    && matches!(place.ty().kind(), TyKind::Ref(_, Mutability::Not))
                {
                    use_ = CaptureKind::ByValue;
                }
            }
            add_capture(&mut captures, place, use_);
        }
        // Variables in the order the body names them, then places in field order: the order
        // the environment is dropped in.
        let position = |l: LocalId| self.mentioned.iter().position(|m| *m == l);
        captures.sort_by(|(a, _), (b, _)| {
            position(a.root).cmp(&position(b.root)).then_with(|| {
                a.projs
                    .iter()
                    .zip(&b.projs)
                    .map(|(x, y)| match (x.0, y.0) {
                        (Step::Field(i), Step::Field(j)) => i.cmp(&j),
                        _ => std::cmp::Ordering::Equal,
                    })
                    .find(|o| o.is_ne())
                    .unwrap_or(a.projs.len().cmp(&b.projs.len()))
            })
        });
        let upvars = captures
            .into_iter()
            .map(|(place, kind)| Upvar {
                local: place.root,
                kind,
                ty: place.ty(),
                projs: place
                    .projs
                    .iter()
                    .map(|&(step, ty)| match step {
                        Step::Field(i) => CaptureProj::Field(i, ty),
                        _ => CaptureProj::Deref(ty),
                    })
                    .collect(),
            })
            .collect();
        Captures {
            kind,
            upvars,
            mentioned: self.mentioned,
        }
    }

    // ---------------------------------------------------------------------------------------
    // Uses

    fn outside(&self, l: LocalId) -> bool {
        !self.inside.contains(&l)
    }

    fn mention(&mut self, l: LocalId) {
        if !self.mentioned.contains(&l) {
            self.mentioned.push(l);
        }
    }

    /// The outside variables an expression names, in order. Bindings made inside are
    /// collected on the way.
    fn find_mentioned(&mut self, e: ExprId) {
        let fcx = self.fcx;
        let expr = fcx.body.expr(e);
        match &expr.kind {
            ExprKind::Path(hir::QPath::Resolved(None, p)) => {
                if let Res::Local(l) = p.res
                    && self.outside(LocalId(l))
                {
                    self.mention(LocalId(l));
                }
            }
            ExprKind::Closure(id) => {
                let c = &fcx.body.closures[id.index()];
                for (p, _) in &c.params {
                    fcx.collect_bindings(*p, &mut self.inside);
                }
                self.find_mentioned(c.body);
            }
            ExprKind::Let { pat, init } => {
                self.find_mentioned(*init);
                fcx.collect_bindings(*pat, &mut self.inside);
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.find_mentioned(*scrutinee);
                for arm in arms {
                    fcx.collect_bindings(arm.pat, &mut self.inside);
                    if let Some(guard) = arm.guard {
                        self.find_mentioned(guard);
                    }
                    self.find_mentioned(arm.body);
                }
            }
            ExprKind::Block(b, _) | ExprKind::Loop { body: b, .. } => self.find_mentioned_block(b),
            kind => {
                for child in super::closure::expr_children(kind) {
                    self.find_mentioned(child);
                }
            }
        }
    }

    fn find_mentioned_block(&mut self, b: &hir::Block) {
        for s in &b.stmts {
            match &s.kind {
                hir::StmtKind::Let { pat, init, els, .. } => {
                    if let Some(init) = init {
                        self.find_mentioned(*init);
                    }
                    self.fcx.collect_bindings(*pat, &mut self.inside);
                    if let Some(els) = els {
                        self.find_mentioned_block(els);
                    }
                }
                hir::StmtKind::Expr(e) => self.find_mentioned(*e),
            }
        }
        if let Some(tail) = b.tail {
            self.find_mentioned(tail);
        }
    }

    fn borrow(&mut self, place: Option<Place>, m: Mutability) {
        let Some(place) = place else { return };
        // Writing through a raw pointer doesn't need the pointer to be mutable.
        let through_raw = (0..place.projs.len()).any(|i| {
            place.projs[i].0 == Step::Deref
                && matches!(place.ty_before(i).kind(), TyKind::RawPtr(..))
        });
        let m = if through_raw { Mutability::Not } else { m };
        self.uses.push((place, CaptureKind::ByRef(m)));
    }

    fn consume_place(&mut self, place: Option<Place>) {
        let Some(place) = place else { return };
        let ty = place.ty();
        if self.fcx.is_copy(ty) {
            return self.borrow(Some(place), Mutability::Not);
        }
        self.uncertain |= self.fcx.shallow(ty).is_ty_var();
        self.uses.push((place, CaptureKind::ByValue));
    }

    // ---------------------------------------------------------------------------------------
    // Places

    fn n_adjustments(&self, e: ExprId) -> usize {
        let r = self.fcx.r.borrow();
        r.adjustments.get(&e).map_or(0, Vec::len)
    }

    fn place(&self, e: ExprId) -> Option<Place> {
        self.place_adjusted(e, self.n_adjustments(e))
    }

    /// The place `e` is after its first `n` adjustments, if it's rooted outside.
    fn place_adjusted(&self, e: ExprId, n: usize) -> Option<Place> {
        let mut place = self.place_unadjusted(e)?;
        for i in 0..n {
            let adjustment = self.fcx.r.borrow().adjustments[&e][i];
            match adjustment.kind {
                Adjust::Deref(None) => {
                    place = place.step(Step::Deref, self.fcx.resolve(adjustment.target));
                }
                _ => return None,
            }
        }
        Some(place)
    }

    fn place_unadjusted(&self, e: ExprId) -> Option<Place> {
        let fcx = self.fcx;
        let ty = || fcx.resolve(fcx.r.borrow().expr_tys[e.index()]);
        match &fcx.body.expr(e).kind {
            ExprKind::Path(hir::QPath::Resolved(None, p)) => match p.res {
                Res::Local(l) if self.outside(LocalId(l)) => Some(Place {
                    root: LocalId(l),
                    root_ty: fcx.resolve(fcx.r.borrow().local_tys[l as usize]),
                    projs: Vec::new(),
                }),
                _ => None,
            },
            ExprKind::Type(x, _) => self.place(*x),
            ExprKind::Field(x, _) => {
                let base = self.place(*x)?;
                let index = *fcx.r.borrow().field_indices.get(&e)?;
                Some(base.step(Step::Field(index as u32), ty()))
            }
            ExprKind::Index(x, _) if !fcx.r.borrow().overloaded.contains_key(&e) => {
                Some(self.place(*x)?.step(Step::Element, ty()))
            }
            ExprKind::Unary(hir::UnOp::Deref, x) if !fcx.r.borrow().overloaded.contains_key(&e) => {
                Some(self.place(*x)?.step(Step::Deref, ty()))
            }
            _ => None,
        }
    }

    // ---------------------------------------------------------------------------------------
    // The walk

    /// The value of `e` is used: moved or copied from its place.
    fn consume(&mut self, e: ExprId) {
        let place = self.place(e);
        self.consume_place(place);
        self.walk(e, false);
    }

    fn consume_all(&mut self, es: impl IntoIterator<Item = ExprId>) {
        es.into_iter().for_each(|e| self.consume(e));
    }

    fn borrow_expr(&mut self, e: ExprId, m: Mutability) {
        let place = self.place(e);
        self.borrow(place, m);
        self.walk(e, m == Mutability::Mut);
    }

    /// What evaluating `e` as a place uses. `mutable`: the place is written or borrowed
    /// mutably, so overloaded dereferences on the way are `DerefMut`.
    fn walk(&mut self, e: ExprId, mutable: bool) {
        let fcx = self.fcx;
        let count = self.n_adjustments(e);
        let mut mutable = mutable;
        // Later adjustments first: whether they need the place before them mutable.
        for i in (0..count).rev() {
            let kind = fcx.r.borrow().adjustments[&e][i].kind;
            match kind {
                Adjust::Deref(None) => {}
                Adjust::Deref(Some(o)) => {
                    mutable |= o.mutbl == Mutability::Mut;
                    let m = if mutable {
                        Mutability::Mut
                    } else {
                        Mutability::Not
                    };
                    let place = self.place_adjusted(e, i);
                    self.borrow(place, m);
                }
                Adjust::Borrow(m) | Adjust::RawBorrow(m) => {
                    mutable = m == Mutability::Mut;
                    let place = self.place_adjusted(e, i);
                    self.borrow(place, m);
                }
                _ => {
                    let place = self.place_adjusted(e, i);
                    self.consume_place(place);
                }
            }
        }
        let m = if mutable {
            Mutability::Mut
        } else {
            Mutability::Not
        };
        let overloaded = fcx.r.borrow().overloaded.contains_key(&e);
        match &fcx.body.expr(e).kind {
            ExprKind::Path(_)
            | ExprKind::Lit(_)
            | ExprKind::Continue { .. }
            | ExprKind::OffsetOf(..)
            | ExprKind::ConstBlock(_)
            | ExprKind::Err => {}
            ExprKind::Type(x, _) => self.walk(*x, mutable),
            ExprKind::Field(x, _) => self.walk(*x, mutable),
            ExprKind::Unary(hir::UnOp::Deref, x) => {
                if overloaded {
                    self.borrow_expr(*x, m);
                } else {
                    self.walk(*x, mutable);
                }
            }
            ExprKind::Index(x, i) => {
                if overloaded {
                    self.borrow_expr(*x, m);
                } else {
                    self.walk(*x, mutable);
                    // The bounds check.
                    if let Some(place) = self.place(*x) {
                        self.borrow(Some(place), Mutability::Not);
                    }
                }
                self.consume(*i);
            }
            ExprKind::Call(callee, args) => {
                self.walk_callee(*callee);
                self.consume_all(args.iter().copied());
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.consume(*receiver);
                self.consume_all(args.iter().copied());
            }
            ExprKind::Struct { fields, tail, .. } => {
                self.consume_all(fields.iter().map(|f| f.expr));
                if let hir::StructTail::Base(base) = tail {
                    self.walk_struct_base(e, *base);
                }
            }
            ExprKind::If { cond, then, els } => {
                self.consume(*cond);
                self.consume(*then);
                self.consume_all(*els);
            }
            ExprKind::Let { pat, init } => self.walk_let(*pat, *init),
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.walk(*scrutinee, false);
                let place = self.place(*scrutinee);
                for arm in arms {
                    self.walk_pat(place.clone(), arm.pat);
                    self.consume_all(arm.guard);
                    self.consume(arm.body);
                }
            }
            ExprKind::AddrOf(_, m, x) => self.borrow_expr(*x, *m),
            ExprKind::Assign(l, r) => {
                self.borrow_expr(*l, Mutability::Mut);
                self.consume(*r);
            }
            ExprKind::AssignOp(_, l, r) => {
                self.borrow_expr(*l, Mutability::Mut);
                self.consume(*r);
            }
            ExprKind::Binary(op, l, r) => {
                if op.is_comparison() {
                    self.borrow_expr(*l, Mutability::Not);
                    self.borrow_expr(*r, Mutability::Not);
                } else {
                    self.consume(*l);
                    self.consume(*r);
                }
            }
            ExprKind::Block(b, _) | ExprKind::Loop { body: b, .. } => self.walk_block(b),
            ExprKind::Closure(id) => {
                // It uses the environment the way it captures it.
                fcx.analyze_closure(id.index(), self.force);
                let result = fcx.r.borrow().closures[id.index()].clone();
                let Some(result) = result else {
                    self.uncertain = true;
                    return;
                };
                let upvars = result.upvars;
                for up in upvars {
                    if !self.outside(up.local) {
                        continue;
                    }
                    let place = Place {
                        root: up.local,
                        root_ty: fcx.resolve(fcx.r.borrow().local_tys[up.local.index()]),
                        projs: up
                            .projs
                            .iter()
                            .map(|p| match *p {
                                CaptureProj::Deref(ty) => (Step::Deref, fcx.resolve(ty)),
                                CaptureProj::Field(i, ty) => (Step::Field(i), fcx.resolve(ty)),
                            })
                            .collect(),
                    };
                    match up.kind {
                        CaptureKind::ByValue => self.consume_place(Some(place)),
                        CaptureKind::ByRef(m) => self.borrow(Some(place), m),
                    }
                }
            }
            ExprKind::FormatArgs(f) => {
                for &a in &f.args {
                    self.borrow_expr(a, Mutability::Not);
                }
            }
            ExprKind::InlineAsm(asm) => self.walk_asm(asm),
            kind @ (ExprKind::Unary(..)
            | ExprKind::Cast(..)
            | ExprKind::Tuple(_)
            | ExprKind::Array(_)
            | ExprKind::Repeat(..)
            | ExprKind::Break { .. }
            | ExprKind::Return(_)
            | ExprKind::Yield(_)
            | ExprKind::Await(_)
            | ExprKind::Become(_)) => {
                self.consume_all(super::closure::expr_children(kind));
            }
        }
    }

    /// A closure called directly has its environment borrowed, unless it's `FnOnce`.
    fn walk_callee(&mut self, callee: ExprId) {
        let fcx = self.fcx;
        let ty = {
            let r = fcx.r.borrow();
            let adjusted = r.adjustments.get(&callee).and_then(|a| a.last());
            adjusted.map_or(r.expr_tys[callee.index()], |a| a.target)
        };
        let TyKind::Closure(c, args) = *fcx.shallow(ty).kind() else {
            return self.consume(callee);
        };
        if fcx.call_by_move(c, args).is_some() {
            return self.consume(callee);
        }
        match crate::traits::ClosureInfo::closure_kind(fcx, c, args) {
            Some(ClosureKind::Fn) => self.borrow_expr(callee, Mutability::Not),
            Some(ClosureKind::FnMut) => self.borrow_expr(callee, Mutability::Mut),
            Some(ClosureKind::FnOnce) => self.consume(callee),
            None => {
                self.uncertain = true;
                self.consume(callee);
            }
        }
    }

    /// `S { a, ..base }` takes the fields not written from `base`.
    fn walk_struct_base(&mut self, e: ExprId, base: ExprId) {
        let fcx = self.fcx;
        self.walk(base, false);
        let Some(place) = self.place(base) else {
            return;
        };
        let ty = fcx.resolve(fcx.r.borrow().expr_tys[e.index()]);
        let TyKind::Adt(def, args) = *ty.kind() else {
            return;
        };
        let written = fcx.r.borrow().struct_fields.get(&e).cloned();
        let written = written.unwrap_or_default();
        let adt = fcx.tcx.adt_def(def);
        for (i, field) in adt.non_enum_variant().fields.iter().enumerate() {
            if !written.contains(&i) {
                let ty = fcx.normalize(field.ty.subst(args));
                let field = place.clone().step(Step::Field(i as u32), ty);
                self.consume_place(Some(field));
            }
        }
    }

    fn walk_let(&mut self, pat: PatId, init: ExprId) {
        self.walk(init, false);
        let place = self.place(init);
        self.walk_pat(place, pat);
    }

    fn walk_block(&mut self, b: &hir::Block) {
        for s in &b.stmts {
            match &s.kind {
                hir::StmtKind::Let { pat, init, els, .. } => {
                    if let Some(init) = init {
                        self.walk_let(*pat, *init);
                    }
                    if let Some(els) = els {
                        self.walk_block(els);
                    }
                }
                hir::StmtKind::Expr(e) => self.consume(*e),
            }
        }
        self.consume_all(b.tail);
    }

    fn walk_asm(&mut self, asm: &hir::InlineAsm) {
        match asm.arm_instruction {
            Some(hir::ArmInlineAsm::ReadDit(output)) => self.borrow_expr(output, Mutability::Mut),
            Some(hir::ArmInlineAsm::WriteDit(input)) => self.consume(input),
            Some(hir::ArmInlineAsm::Neon {
                output,
                left,
                right,
                ..
            }) => {
                self.borrow_expr(output, Mutability::Mut);
                self.consume(left);
                self.consume_all(right);
            }
            _ => {}
        }
        if let Some(crc) = &asm.arm_crc {
            self.borrow_expr(crc.accumulator, Mutability::Mut);
            self.consume(crc.data);
        }
        for barrier in &asm.register_barriers {
            if barrier.input_only {
                self.consume(barrier.operand);
            } else {
                self.borrow_expr(barrier.operand, Mutability::Mut);
            }
        }
    }

    /// A smart pointer other than `Box`.
    fn derefs_overloaded(&self, ty: Ty) -> bool {
        matches!(*ty.kind(), TyKind::Adt(d, _) if !self.fcx.tcx.adt_def(d).is_box)
    }

    /// Matching what the smart pointer at `place` points to against `pat`.
    fn borrow_pointer(&mut self, place: Place, pat: PatId) {
        let mutable = self.fcx.r.borrow().pat_has_ref_mut(self.fcx.body, pat);
        let m = if mutable {
            Mutability::Mut
        } else {
            Mutability::Not
        };
        self.borrow(Some(place), m);
    }

    /// What matching `place` against `pat` reads and binds.
    fn walk_pat(&mut self, place: Option<Place>, pat: PatId) {
        let fcx = self.fcx;
        let Some(mut place) = place else {
            return;
        };
        let peeled = fcx.r.borrow().pat_adjustments.get(&pat).cloned();
        for i in 0..peeled.as_ref().map_or(0, Vec::len) {
            if self.derefs_overloaded(place.ty()) {
                self.borrow_pointer(place, pat);
                return;
            }
            let next = peeled.as_ref().and_then(|p| p.get(i + 1)).copied();
            let ty = next.unwrap_or(fcx.r.borrow().pat_tys[pat.index()]);
            place = place.step(Step::Deref, fcx.resolve(ty));
        }
        let ty = fcx.resolve(fcx.r.borrow().pat_tys[pat.index()]);
        let read = |v: &mut Self, place: &Place| v.borrow(Some(place.clone()), Mutability::Not);
        // The type of the place a subpattern matches, before its implicit dereferences.
        let sub_ty = |p: PatId| {
            let r = fcx.r.borrow();
            let peeled = r.pat_adjustments.get(&p).and_then(|a| a.first()).copied();
            fcx.resolve(peeled.unwrap_or(r.pat_tys[p.index()]))
        };
        match &fcx.body.pat(pat).kind {
            PatKind::Wild | PatKind::Never | PatKind::Err => {}
            PatKind::Binding {
                mode: written, sub, ..
            } => {
                let mode = fcx.r.borrow().binding_modes.get(&pat).copied();
                match mode.unwrap_or(*written) {
                    hir::BindingMode::Ref { mutable } => {
                        let m = if mutable {
                            Mutability::Mut
                        } else {
                            Mutability::Not
                        };
                        self.borrow(Some(place.clone()), m);
                    }
                    hir::BindingMode::Value { .. } => self.consume_place(Some(place.clone())),
                }
                if let Some(sub) = sub {
                    self.walk_pat(Some(place), *sub);
                }
            }
            PatKind::Or(alternatives) => {
                for &p in alternatives {
                    self.walk_pat(Some(place.clone()), p);
                }
            }
            PatKind::Path(_) | PatKind::Struct { .. } | PatKind::TupleStruct { .. } => {
                let n_fields = match *ty.kind() {
                    TyKind::Adt(def, _) => {
                        let adt = fcx.tcx.adt_def(def);
                        if adt.is_enum() {
                            // Its discriminant.
                            read(self, &place);
                        }
                        let index = fcx.pat_variant(pat).unwrap_or(0);
                        adt.variants.get(index).map_or(0, |v| v.fields.len())
                    }
                    _ => 0,
                };
                if fcx.r.borrow().pat_consts.contains_key(&pat) {
                    read(self, &place);
                }
                let subs: Vec<(PatId, usize)> = match &fcx.body.pat(pat).kind {
                    PatKind::Struct { fields, .. } => {
                        let indices = fcx.r.borrow().pat_fields.get(&pat).cloned();
                        let indices = indices.unwrap_or_default();
                        fields.iter().map(|f| f.pat).zip(indices).collect()
                    }
                    PatKind::TupleStruct { pats, rest, .. } => around_rest(pats, *rest, n_fields),
                    _ => Vec::new(),
                };
                for (sub, i) in subs {
                    if i != usize::MAX {
                        let field = place.clone().step(Step::Field(i as u32), sub_ty(sub));
                        self.walk_pat(Some(field), sub);
                    }
                }
            }
            PatKind::Tuple { pats, rest } => {
                let n_fields = match ty.kind() {
                    TyKind::Tuple(ts) => ts.as_slice().len(),
                    _ => 0,
                };
                for (sub, i) in around_rest(pats, *rest, n_fields) {
                    let field = place.clone().step(Step::Field(i as u32), sub_ty(sub));
                    self.walk_pat(Some(field), sub);
                }
            }
            PatKind::Box(sub) | PatKind::Ref(sub, _) => {
                let inner = place.step(Step::Deref, sub_ty(*sub));
                self.walk_pat(Some(inner), *sub);
            }
            PatKind::Deref(sub) => {
                if self.derefs_overloaded(ty) {
                    self.borrow_pointer(place, *sub);
                } else {
                    let inner = place.step(Step::Deref, sub_ty(*sub));
                    self.walk_pat(Some(inner), *sub);
                }
            }
            PatKind::Lit(_) | PatKind::Range { .. } => read(self, &place),
            PatKind::Slice {
                before,
                rest,
                after,
                ..
            } => {
                if !matches!(ty.kind(), TyKind::Array(..)) {
                    // Its length.
                    read(self, &place);
                }
                for &sub in before.iter().chain(rest).chain(after) {
                    let element = place.clone().step(Step::Element, sub_ty(sub));
                    self.walk_pat(Some(element), sub);
                }
            }
        }
    }
}

/// Which field each subpattern matches, with a `..` at `rest`.
fn around_rest(pats: &[PatId], rest: Option<usize>, n_fields: usize) -> Vec<(PatId, usize)> {
    let skipped = n_fields.saturating_sub(pats.len());
    pats.iter()
        .enumerate()
        .map(|(i, &p)| match rest {
            Some(at) if i >= at => (p, i + skipped),
            _ => (p, i),
        })
        .collect()
}

/// Cuts a place where capturing more precisely would be unsound or pointless.
fn cut(fcx: &FnCtxt<'_, '_>, mut place: Place) -> Place {
    // Arrays are captured whole; so are enums, unions and what a raw pointer points to.
    for i in 0..place.projs.len() {
        let before = place.ty_before(i);
        let whole = place.projs[i].0 == Step::Element
            || matches!(before.kind(), TyKind::RawPtr(..))
            || matches!(*before.kind(), TyKind::Adt(d, _) if {
                let adt = fcx.tcx.adt_def(d);
                !adt.is_struct()
            });
        if whole {
            place.projs.truncate(i);
            break;
        }
    }
    // Behind a shared reference, the reference will do.
    let last = place.projs.iter().rposition(|p| p.0 == Step::Deref);
    if let Some(i) = last
        && matches!(place.ty_before(i).kind(), TyKind::Ref(_, Mutability::Not))
    {
        place.projs.truncate(i + 1);
    }
    place
}

/// Adds a capture: of a place and one inside it, the outer one stays.
fn add_capture(captures: &mut Vec<(Place, CaptureKind)>, mut place: Place, mut kind: CaptureKind) {
    let within = |outer: &Place, inner: &Place| {
        outer.root == inner.root
            && outer.projs.len() <= inner.projs.len()
            && outer
                .projs
                .iter()
                .zip(&inner.projs)
                .all(|(a, b)| a.0 == b.0)
    };
    let mut i = 0;
    while i < captures.len() {
        if within(&captures[i].0, &place) || within(&place, &captures[i].0) {
            let (other, other_kind) = captures.swap_remove(i);
            if other.projs.len() < place.projs.len() {
                place = other;
            }
            kind = stronger(kind, other_kind);
            i = 0;
        } else {
            i += 1;
        }
    }
    captures.push((place, kind));
}

impl FnCtxt<'_, '_> {
    /// The index of the variant a path, struct or tuple-struct pattern names.
    fn pat_variant(&self, pat: PatId) -> Option<usize> {
        let r = self.r.borrow();
        let TyKind::Adt(def, _) = *self.shallow(r.pat_tys[pat.index()]).kind() else {
            return None;
        };
        let adt = self.tcx.adt_def(def);
        let path = match &self.body.pat(pat).kind {
            PatKind::Path(q) | PatKind::Struct { path: q, .. } => q,
            PatKind::TupleStruct { path: q, .. } => q,
            _ => return None,
        };
        match path {
            hir::QPath::Resolved(_, p) => adt.variant_index(p.res.def_id()?),
            hir::QPath::TypeRelative(_, segment) => {
                let name: Symbol = segment.ident.name;
                adt.variants
                    .iter()
                    .position(|v| self.tcx.hir.name(v.def) == name)
            }
            hir::QPath::LangItem(name, _) => {
                let def = self.tcx.lang_items().get(name)?;
                adt.variant_index(*def)
            }
        }
    }
}
