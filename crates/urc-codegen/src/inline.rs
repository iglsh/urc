//! What gets compiled: bodies with concrete types and explicit drops, with small functions
//! inlined and simplified.
//!
//! Callees come first, so that what is inlined is already in its final shape. Functions that
//! call each other in a circle aren't inlined into each other. Which ones do is a property of
//! the program: the result doesn't depend on the function that asked first.

use crate::CodegenCx;
use std::sync::Arc;
use urc_hir as hir;
use urc_mir::mir::*;
use urc_mir::mono::{Instance, InstanceKind};
use urc_mir::visit;
use urc_span::{FxHashMap, Span};
use urc_ty::{Args, Extent, Ty, TyKind};

/// A function's body, ready to be compiled.
#[derive(Clone)]
pub(crate) struct Final {
    /// Missing if it can't be inlined and was taken to be compiled.
    body: Option<Arc<Body>>,
    inline: bool,
}

struct Node {
    inst: Instance,
    /// Missing once it is final.
    body: Option<Body>,
    /// The calls that could be inlined.
    calls: Vec<(BasicBlock, Instance)>,
    next: usize,
    low: usize,
    stacked: bool,
}

/// How large the types can be that a function to inline is for.
const MAX_CALLEE_TYPES: Extent = Extent {
    size: 1 << 16,
    depth: 100,
};
/// Bodies larger than this are never inlined, and not even looked at.
const MAX_CALLEE_BLOCKS: usize = 64;
/// How large inlining can make a body.
const MAX_BODY_COST: usize = 6000;

impl CodegenCx<'_, '_> {
    /// The body to compile for an instance.
    pub(crate) fn final_body(&self, inst: Instance) -> Result<Arc<Body>, String> {
        let taken = |finals: &mut FxHashMap<Instance, Final>| {
            let entry = finals.get_mut(&inst)?;
            if entry.inline {
                entry.body.clone()
            } else {
                entry.body.take()
            }
        };
        if let Some(body) = taken(&mut self.finals.lock().unwrap()) {
            return Ok(body);
        }
        self.finish_bodies(inst)?;
        let body = taken(&mut self.finals.lock().unwrap());
        body.ok_or_else(|| "function without a body".into())
    }

    /// Makes the final bodies of a function and of those it can inline: Tarjan's algorithm.
    fn finish_bodies(&self, root: Instance) -> Result<(), String> {
        let mut nodes = vec![self.node(root)?];
        let mut index = FxHashMap::default();
        index.insert(root, 0);
        let mut path = vec![0];
        let mut stack = vec![0];
        while let Some(&at) = path.last() {
            let node = &mut nodes[at];
            if let Some(&(_, callee)) = node.calls.get(node.next) {
                node.next += 1;
                match index.get(&callee) {
                    Some(&seen) => {
                        if nodes[seen].stacked {
                            nodes[at].low = nodes[at].low.min(seen);
                        }
                    }
                    // Its own errors are reported when it is compiled.
                    None if !self.finals.lock().unwrap().contains_key(&callee) => {
                        if let Ok(mut node) = self.node(callee) {
                            let new = nodes.len();
                            node.low = new;
                            nodes.push(node);
                            index.insert(callee, new);
                            path.push(new);
                            stack.push(new);
                        }
                    }
                    None => {}
                }
                continue;
            }
            path.pop();
            let low = node.low;
            if let Some(&parent) = path.last() {
                nodes[parent].low = nodes[parent].low.min(low);
            }
            if low == at {
                let first = stack.iter().rposition(|&member| member == at).unwrap();
                let members = stack.split_off(first);
                let alone = members.len() == 1;
                for &member in &members {
                    let node = &mut nodes[member];
                    let inst = node.inst;
                    let calls = std::mem::take(&mut node.calls);
                    let mut body = node.body.take().unwrap();
                    self.inline_calls(&mut body, &calls);
                    let recursive = calls.iter().any(|(_, callee)| *callee == inst);
                    let inline = alone && !recursive && self.worth_inlining(inst, &body);
                    let body = Some(Arc::new(body));
                    let entry = Final { body, inline };
                    self.finals.lock().unwrap().entry(inst).or_insert(entry);
                }
                for member in members {
                    nodes[member].stacked = false;
                }
            }
        }
        // Another thread can have taken it in the meantime, but only to compile it too.
        Ok(())
    }

    fn node(&self, inst: Instance) -> Result<Node, String> {
        let body = self.concrete_body(inst)?;
        let mut calls = Vec::new();
        for (i, block) in body.blocks.iter().enumerate() {
            let Some(Terminator {
                kind: TerminatorKind::Call { func, args, .. },
                ..
            }) = &block.terminator
            else {
                continue;
            };
            let Operand::Constant(constant) = func else {
                continue;
            };
            if let Some(callee) = self.inline_candidate(constant.ty, args.len()) {
                calls.push((BasicBlock(i as u32), callee));
            }
        }
        Ok(Node {
            inst,
            body: Some(body),
            calls,
            next: 0,
            low: 0,
            stacked: true,
        })
    }

    /// The function a call runs, if it may be inlined.
    fn inline_candidate(&self, ty: Ty, args: usize) -> Option<Instance> {
        let inst = match *ty.kind() {
            TyKind::FnDef(def, fn_args) => {
                if self.tcx.lang_item("drop_glue") == Some(def) {
                    return None;
                }
                self.resolve(def, fn_args)?
            }
            TyKind::Closure(closure, args) => Instance {
                kind: InstanceKind::Closure(closure),
                args,
            },
            _ => return None,
        };
        match inst.kind {
            InstanceKind::Item(def) => {
                if let Some(item) = self.tcx.hir.get_item(def)
                    && let hir::ItemKind::Fn(function) = &item.kind
                {
                    let attrs = &item.attrs;
                    let internal = |attr: &urc_span::Symbol| {
                        matches!(
                            attr.as_str(),
                            "rustc_std_internal_symbol" | "rustc_nounwind"
                        )
                    };
                    if attrs.inline == Some(hir::InlineAttr::Never)
                        || attrs.cold
                        || attrs.naked
                        || attrs.no_mangle
                        || attrs.export_name.is_some()
                        || attrs.rustc.iter().any(internal)
                        || function.sig.c_variadic
                        || self.nounwind(inst)
                        || self.instance_abi(inst).uses_c_calling_convention()
                        || matches!(
                            self.tcx.hir.name(def).as_str(),
                            "__rust_no_alloc_shim_is_unstable_v2" | "__rust_alloc_error_handler"
                        )
                    {
                        return None;
                    }
                }
            }
            InstanceKind::Closure(_)
            | InstanceKind::ClosureCallShim(_)
            | InstanceKind::FnPtrCallShim(_)
            | InstanceKind::CloneShim
            | InstanceKind::FnPtrConversionShim(_) => {}
            _ => return None,
        }
        // Inlined into each other, those that call one with larger types would never end.
        let extent = inst.args.extent();
        if extent.depth > MAX_CALLEE_TYPES.depth || extent.size > MAX_CALLEE_TYPES.size {
            return None;
        }
        // Compiled ahead: its body would have to be made just for this.
        if !self.release && self.prebuilt.function(self.symbol_for(inst)).is_some() {
            return None;
        }
        let body = self.mcx.instance_mir(inst)?;
        let unsized_ = |local: Local| {
            matches!(
                body.local_ty(local).kind(),
                TyKind::Dynamic(_) | TyKind::Slice(_) | TyKind::Str
            )
        };
        (body.blocks.len() <= MAX_CALLEE_BLOCKS
            && body.arg_count == args
            && !body.c_variadic
            && !body.args().any(unsized_))
        .then_some(inst)
    }

    /// Whether calls of a function are better replaced by its body.
    fn worth_inlining(&self, inst: Instance, body: &Body) -> bool {
        let asm = |block: &BasicBlockData| {
            let terminator = block.terminator.as_ref().map(|terminator| &terminator.kind);
            matches!(terminator, Some(TerminatorKind::InlineAsm { .. }))
        };
        if body.blocks.iter().any(asm) {
            return false;
        }
        let hint = match inst.kind {
            InstanceKind::Item(def) => {
                let item = self.tcx.hir.get_item(def);
                item.and_then(|item| item.attrs.inline)
            }
            InstanceKind::Closure(_) => Some(hir::InlineAttr::Hint),
            _ => None,
        };
        let limit = match (hint, self.release) {
            (Some(hir::InlineAttr::Always), _) => 400,
            (Some(hir::InlineAttr::Hint), true) => 120,
            (_, true) => 60,
            (Some(hir::InlineAttr::Hint), false) => 40,
            (_, false) => 20,
        };
        cost(body) <= limit
    }

    fn inline_calls(&self, body: &mut Body, calls: &[(BasicBlock, Instance)]) {
        let mut size = cost(body);
        for &(at, callee) in calls {
            let found = self.finals.lock().unwrap().get(&callee).cloned();
            let Some(Final {
                body: Some(callee),
                inline: true,
            }) = found
            else {
                continue;
            };
            let added = cost(&callee);
            if size + added <= MAX_BODY_COST {
                size += added;
                splice(body, at, &callee);
            }
        }
        let context = hyprlift::simplify::Context {
            tcx: self.tcx,
            pointer_width: self.tcx.pointer_width,
        };
        hyprlift::simplify::simplify(body, &context, self.release);
    }

    /// The body of an instance with its types, its drops made explicit and what is known
    /// about intrinsics filled in.
    fn concrete_body(&self, inst: Instance) -> Result<Body, String> {
        let body = self.mcx.instance_mir(inst).ok_or("no body")?;
        let mut body = Body::clone(&body);
        self.concrete_types(inst.args, &mut body);
        // Inline consts are evaluated even when nothing uses the result: `const {
        // assert!(false) }` is an error. That comes before unreachable code is removed.
        self.settle_constants(&mut body)?;
        let unwinding = self.unwinding();
        let coroutine = matches!(
            inst.kind,
            InstanceKind::CoroutinePoll(_) | InstanceKind::CoroutineDrop(_)
        );
        let resumes = matches!(inst.kind, InstanceKind::CoroutinePoll(_)) && unwinding;
        // Coroutine lowering already tracks frame initialization and cleanup. Its projected
        // assignments include the initialization of moved slots through frame pointers.
        let flags = if coroutine && !resumes {
            Vec::new()
        } else {
            urc_mir::drop_elab::elaborate(self.tcx, &self.lcx, Args::EMPTY, &mut body, unwinding)
        };
        if !unwinding {
            body.unwind = None;
        }
        body.settle_unwinding();
        if self.tracked_definition(inst).is_some() {
            for block in &mut body.blocks {
                block.scope.caller = Caller::Function;
            }
        }
        self.lower_intrinsics(&mut body)?;
        if self.mcx.checks_ub(inst) {
            self.add_ub_checks(&mut body);
        }
        let stats = hyprlift::optimize_with_drop_flags(&mut body, self.release, &flags);
        *self.lift_stats.lock().unwrap() += stats;
        Ok(body)
    }

    fn concrete_types(&self, args: Args, body: &mut Body) {
        let mut types: FxHashMap<Ty, Ty> = FxHashMap::default();
        visit::Generic {
            own: args,
            ty: &mut |ty| {
                if ty.has_params() || ty.has_aliases() {
                    *ty = *types
                        .entry(*ty)
                        .or_insert_with(|| urc_mir::monomorphize(self.tcx, args, *ty));
                }
            },
            args: &mut |inner| *inner = inner.subst(args),
            konst: &mut |value| *value = value.subst(args),
        }
        .body(body);
    }

    /// Puts in the values of scalar constants. That lets generic code that decides by one
    /// lose the branches that aren't for this instance.
    fn settle_constants(&self, body: &mut Body) -> Result<(), String> {
        let mut result = Ok(());
        let mut check = |operand: &mut Operand| {
            let Operand::Constant(constant) = operand else {
                return;
            };
            if result.is_err() {
                return;
            }
            let image = match self.inline_const_image(&constant.kind, constant.ty) {
                Ok(image) => image,
                Err(error) => {
                    result = Err(error);
                    return;
                }
            };
            if !matches!(
                constant.ty.kind(),
                TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            ) {
                return;
            }
            // Errors are for the code that uses it, unless nothing does.
            let bits = match constant.kind {
                ConstValue::Unevaluated(value) => self.eval_const(value).ok(),
                ConstValue::Item(def, args) => self
                    .resolved_image(def, args, constant.ty)
                    .ok()
                    .and_then(|image| image.bits()),
                _ => image.and_then(|image| image.bits()),
            };
            if let Some(bits) = bits {
                constant.kind = ConstValue::Scalar(bits);
            }
        };
        for block in &mut body.blocks {
            for statement in &mut block.stmts {
                if let StatementKind::Assign(_, value) = &mut statement.kind {
                    visit::rvalue_operands_mut(value, &mut check);
                }
            }
            if let Some(Terminator {
                kind: TerminatorKind::Call { func, args, .. },
                ..
            }) = &mut block.terminator
            {
                check(func);
                args.iter_mut().for_each(&mut check);
            }
        }
        result
    }

    /// Replaces calls of intrinsics by what MIR has for them, and drops that do nothing.
    fn lower_intrinsics(&self, body: &mut Body) -> Result<(), String> {
        for index in 0..body.blocks.len() {
            let Some(Terminator { kind, span }) = &body.blocks[index].terminator else {
                continue;
            };
            let span = *span;
            match kind {
                TerminatorKind::Drop { place, target, .. } => {
                    let ty = urc_mir::mono::place_ty(self.tcx, body, place);
                    if !self.needs_drop(ty) {
                        let kind = TerminatorKind::Goto(*target);
                        body.blocks[index].terminator = Some(Terminator { kind, span });
                    }
                }
                TerminatorKind::Call {
                    func: Operand::Constant(func),
                    args,
                    destination,
                    target,
                } => {
                    let TyKind::FnDef(def, fn_args) = *func.ty.kind() else {
                        continue;
                    };
                    if self.tcx.lang_item("drop_glue") == Some(def) {
                        if let Some(target) = *target
                            && !self.needs_drop(fn_args.ty(0))
                        {
                            let kind = TerminatorKind::Goto(target);
                            body.blocks[index].terminator = Some(Terminator { kind, span });
                        }
                        continue;
                    }
                    let Some(Instance {
                        kind: InstanceKind::Intrinsic(def),
                        args: fn_args,
                    }) = self.resolve(def, fn_args)
                    else {
                        continue;
                    };
                    let name = self.tcx.hir.name(def);
                    if name.as_str() == "const_eval_select" {
                        if let Some(kind) = self.runtime_call(body, args, destination, *target) {
                            body.blocks[index].terminator = Some(Terminator { kind, span });
                        }
                        continue;
                    }
                    // Before anything else turns into a constant.
                    let index_argument = match name.as_str() {
                        "simd_shuffle" => 2,
                        "simd_extract" | "simd_insert" => 1,
                        _ => usize::MAX,
                    };
                    if args
                        .get(index_argument)
                        .is_some_and(|arg| arg.place().is_some())
                    {
                        return Err("intrinsic argument must be constant".into());
                    }
                    let Some(target) = *target else { continue };
                    let lowered =
                        self.intrinsic_statement(body, name.as_str(), fn_args, args, destination);
                    if let Some(statement) = lowered {
                        let block = &mut body.blocks[index];
                        let statement = statement.map(|kind| Statement { kind, span });
                        block.stmts.extend(statement);
                        let kind = TerminatorKind::Goto(target);
                        block.terminator = Some(Terminator { kind, span });
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The call `const_eval_select` stands for in a program.
    fn runtime_call(
        &self,
        body: &Body,
        args: &[Operand],
        destination: &Place,
        target: Option<BasicBlock>,
    ) -> Option<TerminatorKind> {
        let [tuple, _, func @ Operand::Constant(callee)] = args else {
            return None;
        };
        let TyKind::FnDef(..) = callee.ty.kind() else {
            return None;
        };
        let operands = match tuple {
            Operand::Copy(place) | Operand::Move(place) => {
                let ty = urc_mir::mono::place_ty(self.tcx, body, place);
                let TyKind::Tuple(fields) = *ty.kind() else {
                    return None;
                };
                let fields = fields.as_slice().iter().enumerate();
                fields
                    .map(|(i, &ty)| Operand::Copy(place.field(i as u32, ty)))
                    .collect()
            }
            Operand::Constant(constant) if constant.ty.is_unit() => Vec::new(),
            Operand::Constant(_) => return None,
        };
        Some(TerminatorKind::Call {
            func: func.clone(),
            args: operands,
            destination: destination.clone(),
            target,
        })
    }

    /// The statement an intrinsic is equal to: `Some(None)` if it does nothing.
    fn intrinsic_statement(
        &self,
        body: &Body,
        name: &str,
        fn_args: Args,
        args: &[Operand],
        destination: &Place,
    ) -> Option<Option<StatementKind>> {
        let ty = |operand: &Operand| match operand {
            Operand::Constant(constant) => constant.ty,
            Operand::Copy(place) | Operand::Move(place) => {
                urc_mir::mono::place_ty(self.tcx, body, place)
            }
        };
        let output = urc_mir::mono::place_ty(self.tcx, body, destination);
        let scalar =
            |value: u128| Rvalue::Use(Operand::constant(output, ConstValue::Scalar(value)));
        let pointee = |operand: &Operand| {
            let place = operand.place().filter(|_| {
                let pointer = ty(operand);
                matches!(pointer.kind(), TyKind::RawPtr(..) | TyKind::Ref(..))
            })?;
            Some(place.deref())
        };
        let binary = |op| Rvalue::BinaryOp(op, args[0].clone(), args[1].clone());
        let checked = |op| Rvalue::CheckedBinaryOp(op, args[0].clone(), args[1].clone());
        let value = match name {
            "assume" | "cold_path" | "forget" => return Some(None),
            "ub_checks" => scalar(self.mcx.ub_checks as u128),
            "contract_checks" | "is_val_statically_known" => scalar(0),
            "overflow_checks" => scalar(self.mcx.overflow_checks as u128),
            "needs_drop" => scalar(self.needs_drop(fn_args.ty(0)) as u128),
            "size_of" => scalar(self.lcx.layout_of(fn_args.ty(0)).ok()?.size as u128),
            "align_of" | "min_align_of" => {
                scalar(self.lcx.layout_of(fn_args.ty(0)).ok()?.align as u128)
            }
            "likely" | "unlikely" => Rvalue::Use(args[0].clone()),
            "transmute" | "transmute_unchecked" => {
                let from = ty(&args[0]);
                let size = |ty| self.lcx.layout_of(ty).map(|layout| layout.size).ok();
                if from == output {
                    Rvalue::Use(args[0].clone())
                } else if size(from)? == size(output)? {
                    Rvalue::Cast(CastKind::Transmute, args[0].clone(), output)
                } else {
                    return None;
                }
            }
            "wrapping_add" | "unchecked_add" => binary(BinOp::Add),
            "wrapping_sub" | "unchecked_sub" => binary(BinOp::Sub),
            "wrapping_mul" | "unchecked_mul" => binary(BinOp::Mul),
            "unchecked_div" | "exact_div" => binary(BinOp::Div),
            "unchecked_rem" => binary(BinOp::Rem),
            "unchecked_shl" => binary(BinOp::Shl),
            "unchecked_shr" => binary(BinOp::Shr),
            "disjoint_bitor" => binary(BinOp::BitOr),
            "three_way_compare" => binary(BinOp::Cmp),
            "offset" | "arith_offset" => binary(BinOp::Offset),
            "add_with_overflow" => checked(BinOp::Add),
            "sub_with_overflow" => checked(BinOp::Sub),
            "mul_with_overflow" => checked(BinOp::Mul),
            "read_via_copy" => Rvalue::Use(Operand::Copy(pointee(&args[0])?)),
            "write_via_move" => {
                let value = Rvalue::Use(args[1].clone());
                return Some(Some(StatementKind::Assign(pointee(&args[0])?, value)));
            }
            "discriminant_value" => Rvalue::Discriminant(pointee(&args[0])?),
            "ptr_metadata" => {
                let layout = self.lcx.layout_of(ty(&args[0])).ok()?;
                if layout.size <= 8 || output != Ty::USIZE {
                    return None;
                }
                Rvalue::UnaryOp(UnOp::PtrMetadata, args[0].clone())
            }
            _ => return None,
        };
        Some(Some(StatementKind::Assign(destination.clone(), value)))
    }
}

impl CodegenCx<'_, '_> {
    /// The value of an inline const expression or a field's default value.
    pub(crate) fn inline_const_image(
        &self,
        kind: &ConstValue,
        ty: Ty,
    ) -> Result<Option<crate::constant::Image>, String> {
        let (body, expr, args) = match *kind {
            ConstValue::Expr(body, expr, args) => (body, expr, args.unwrap_or(Args::EMPTY)),
            ConstValue::FieldDefault(body, args) => (body, self.tcx.hir.body(body).value, args),
            _ => return Ok(None),
        };
        self.const_expr_image(body, expr, ty, args).map(Some)
    }

    /// Evaluates a constant whose value nothing needs.
    pub(crate) fn check_constant(&self, constant: &Constant) -> Result<(), String> {
        match constant.kind {
            ConstValue::Unevaluated(value) => self.eval_const(value).map(|_| ()),
            ConstValue::Item(def, args) => self.resolved_image(def, args, constant.ty).map(|_| ()),
            _ => Ok(()),
        }
    }

    fn resolved_image(
        &self,
        def: hir::DefId,
        args: Args,
        ty: Ty,
    ) -> Result<crate::constant::Image, String> {
        let (def, args) = match self.resolve(def, args) {
            Some(Instance {
                kind: InstanceKind::Item(def),
                args,
            }) => (def, args),
            _ => (def, args),
        };
        self.const_item_image(def, args, ty)
    }
}

/// Roughly how much code a body becomes.
fn cost(body: &Body) -> usize {
    let block = |block: &BasicBlockData| {
        let terminator = match block.terminator.as_ref().map(|terminator| &terminator.kind) {
            Some(TerminatorKind::Call { args, .. }) => 3 + args.len(),
            Some(TerminatorKind::Drop { .. }) => 3,
            Some(TerminatorKind::Assert { .. }) => 2,
            Some(TerminatorKind::SwitchInt { targets, .. }) => targets.len(),
            _ => 0,
        };
        // Cleaning up takes no time unless something panics.
        let cost = block.stmts.len() + terminator;
        if block.scope.unwind == Unwind::Terminate {
            cost / 2
        } else {
            cost
        }
    };
    body.blocks.iter().map(block).sum()
}

/// Replaces the call that ends a block by the body of its callee.
fn splice(caller: &mut Body, at: BasicBlock, callee: &Body) {
    let first_local = caller.locals.len() as u32;
    let block = &mut caller.blocks[at.index()];
    let scope = block.scope;
    let Some(Terminator {
        kind:
            TerminatorKind::Call {
                args,
                destination,
                target,
                ..
            },
        span,
    }) = block.terminator.take()
    else {
        unreachable!("only calls are inlined");
    };
    for (i, arg) in args.into_iter().enumerate() {
        let to = Place::local(Local(first_local + 1 + i as u32));
        let kind = StatementKind::Assign(to, Rvalue::Use(arg));
        block.stmts.push(Statement { kind, span });
    }
    caller.locals.extend(callee.locals.iter().cloned());
    caller.required.extend_from_slice(&callee.required);
    // The block it returns to comes first, then its own.
    let back = BasicBlock(caller.blocks.len() as u32);
    let result = Operand::Copy(Place::local(Local(first_local)));
    let (stmts, kind) = match target {
        Some(target) => {
            let kind = StatementKind::Assign(destination, Rvalue::Use(result));
            (vec![Statement { kind, span }], TerminatorKind::Goto(target))
        }
        None => (Vec::new(), TerminatorKind::Unreachable),
    };
    caller.blocks.push(BasicBlockData {
        scope,
        stmts,
        terminator: Some(Terminator { kind, span }),
    });
    let first_block = caller.blocks.len() as u32;
    caller.blocks[at.index()].terminator = Some(Terminator {
        kind: TerminatorKind::Goto(BasicBlock(first_block)),
        span,
    });
    let mut place = |place: &mut Place, _| {
        place.local.0 += first_local;
        for element in &mut place.projection {
            if let PlaceElem::Index(local) = element {
                local.0 += first_local;
            }
        }
    };
    for block in &callee.blocks {
        let mut block = block.clone();
        for statement in &mut block.stmts {
            visit::statement_places_mut(statement, &mut place);
        }
        block.scope = Scope {
            unwind: match block.scope.unwind {
                Unwind::Continue => scope.unwind,
                Unwind::Cleanup(entry) => Unwind::Cleanup(BasicBlock(entry.0 + first_block)),
                Unwind::Terminate => Unwind::Terminate,
            },
            caller: inlined_caller(block.scope.caller, scope.caller, span),
        };
        if let Some(terminator) = &mut block.terminator {
            visit::terminator_places_mut(&mut terminator.kind, &mut place);
            visit::edges_mut(&mut terminator.kind, &mut |target| target.0 += first_block);
            match terminator.kind {
                TerminatorKind::Return => terminator.kind = TerminatorKind::Goto(back),
                TerminatorKind::Resume => {
                    terminator.kind = match scope.unwind {
                        Unwind::Continue => TerminatorKind::Resume,
                        Unwind::Cleanup(entry) => TerminatorKind::Goto(entry),
                        Unwind::Terminate => TerminatorKind::Terminate,
                    }
                }
                _ => {}
            }
        }
        caller.blocks.push(block);
    }
}

/// The caller's location for a block inlined at `span` into a block with the location `outer`.
fn inlined_caller(own: Caller, outer: Caller, span: Span) -> Caller {
    match own {
        Caller::Function => match outer {
            Caller::Own => Caller::Call(span),
            outer => outer,
        },
        own => own,
    }
}
