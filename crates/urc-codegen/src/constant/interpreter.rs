//! Bounded MIR execution for constant loops and local mutation. Allocations are
//! symbolic Images; unsupported memory operations fail instead of touching host memory.
use super::*;
use urc_mir::mir::*;

/// So that a loop without an end is an error at some point.
const STEP_LIMIT: u64 = 128_000_000;

/// The memory a place is read from.
enum Memory<'a> {
    Borrowed(&'a Image),
    Shared(Arc<Image>),
}

impl std::ops::Deref for Memory<'_> {
    type Target = Image;

    fn deref(&self) -> &Image {
        match self {
            Memory::Borrowed(image) => image,
            Memory::Shared(image) => image,
        }
    }
}

impl Memory<'_> {
    fn into_image(self) -> Image {
        match self {
            Memory::Borrowed(image) => image.clone(),
            Memory::Shared(image) => Arc::unwrap_or_clone(image),
        }
    }
}

struct Frame<'c, 'a, 'h, 'b> {
    cx: &'c CodegenCx<'a, 'h>,
    body: &'b Body,
    args: Args,
    values: Vec<Option<Image>>,
    addresses: Vec<Option<Name>>,
    fuel: &'b mut u64,
    depth: u32,
    caller: Option<urc_span::Span>,
}

impl CodegenCx<'_, '_> {
    /// Runs a constant without parameters, as the program would.
    pub(crate) fn compute(&self, body: BodyId, value: ExprId, ty: Ty) -> Result<Image, String> {
        let key = (body, value, Args::EMPTY, ty);
        if let Some(value) = self.known_constant(key) {
            return Ok(value);
        }
        let value = self.interpret_const_expr(body, value, true, Args::EMPTY, 0)?;
        self.share_constant(key, &value);
        Ok(value)
    }

    pub(super) fn interpret_const_expr(
        &self,
        body: BodyId,
        expr: ExprId,
        adjusted: bool,
        args: Args,
        depth: u32,
    ) -> Result<Image, String> {
        let mir = urc_mir::build::build_const_expr(self.tcx, body, expr, adjusted);
        if let Ok(filter) = std::env::var("URC_DEBUG_CONST")
            && self
                .tcx
                .def_path(self.tcx.hir.body(body).owner)
                .contains(&filter)
        {
            eprintln!(
                "constant {} {expr:?}, {:?}\n{}",
                self.tcx.def_path(self.tcx.hir.body(body).owner),
                args.as_slice(),
                urc_mir::print::body_to_string(&mir)
            );
        }
        if self.tcx.dcx.has_errors() {
            return Err("constant MIR construction failed".into());
        }
        let mut fuel = STEP_LIMIT;
        Frame::run(self, &mir, args, Vec::new(), &mut fuel, depth, None)
    }
}

impl<'c, 'a, 'h, 'b> Frame<'c, 'a, 'h, 'b> {
    fn run(
        cx: &'c CodegenCx<'a, 'h>,
        body: &'b Body,
        args: Args,
        inputs: Vec<Image>,
        fuel: &'b mut u64,
        depth: u32,
        caller: Option<urc_span::Span>,
    ) -> Result<Image, String> {
        if depth > cx.deepest_call() {
            return Err("constant evaluation recursion limit".into());
        }
        if inputs.len() != body.arg_count {
            return Err("constant argument count mismatch".into());
        }
        let mut frame = Self {
            cx,
            body,
            args,
            values: vec![None; body.locals.len()],
            addresses: vec![None; body.locals.len()],
            fuel,
            depth,
            caller,
        };
        for (i, value) in inputs.into_iter().enumerate() {
            frame.values[i + 1] = Some(value);
        }
        let mut block = BasicBlock::START;
        loop {
            frame.step()?;
            let data = &body.blocks[block.index()];
            for stmt in &data.stmts {
                frame.step()?;
                match &stmt.kind {
                    StatementKind::Assign(place, rv) => {
                        let ty = frame.place_ty(place);
                        let value = frame.rvalue(rv, ty)?;
                        frame.write_place(place, value)?;
                    }
                    StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                        frame.values[local.index()] = None;
                        frame.addresses[local.index()] = None;
                    }
                    StatementKind::Nop => {}
                    _ => return Err("unsupported constant MIR statement".into()),
                }
            }
            let term = data
                .terminator
                .as_ref()
                .ok_or("constant block has no terminator")?;
            block = match &term.kind {
                TerminatorKind::Goto(next) => *next,
                TerminatorKind::SwitchInt {
                    discr,
                    targets,
                    otherwise,
                } => {
                    let bits = frame
                        .operand(discr)?
                        .bits()
                        .ok_or("non-scalar constant condition")?;
                    targets
                        .iter()
                        .find(|(value, _)| *value == bits)
                        .map_or(*otherwise, |(_, target)| *target)
                }
                TerminatorKind::Assert {
                    cond,
                    expected,
                    msg,
                    target,
                } => {
                    let bits = frame
                        .operand(cond)?
                        .bits()
                        .ok_or("non-scalar constant assertion")?;
                    if (bits != 0) != *expected {
                        frame.fail(msg, data, term.span);
                        return Err(format!("constant assertion failed: {msg:?}"));
                    }
                    *target
                }
                TerminatorKind::Return => return frame.read_place(&Place::ret()),
                TerminatorKind::Call {
                    func,
                    args: inputs,
                    destination,
                    target,
                } => {
                    let TyKind::FnDef(def, call_args) = *frame.operand_ty(func).kind() else {
                        return Err("indirect constant call".into());
                    };
                    let inputs = inputs
                        .iter()
                        .map(|arg| frame.operand(arg))
                        .collect::<Result<Vec<_>, _>>()?;
                    let result = frame.call(
                        def,
                        call_args,
                        inputs,
                        frame.place_ty(destination),
                        term.span,
                    )?;
                    frame.write_place(destination, result)?;
                    target.ok_or("diverging constant call returned")?
                }
                TerminatorKind::Drop { place, target, .. }
                    if !cx.needs_drop(frame.place_ty(place)) =>
                {
                    *target
                }
                TerminatorKind::Unreachable => {
                    return Err("constant execution reached unreachable code".into());
                }
                _ => return Err("unsupported constant control flow".into()),
            };
        }
    }

    /// Notes why the program can't go on, as it's said to the user.
    fn fail(
        &mut self,
        msg: &AssertKind,
        data: &urc_mir::mir::BasicBlockData,
        span: urc_span::Span,
    ) {
        let message = match msg {
            AssertKind::BoundsCheck { len, index } => {
                let bits = |frame: &mut Self, op| frame.operand(op).ok().and_then(|v| v.bits());
                match (bits(self, len), bits(self, index)) {
                    (Some(len), Some(index)) => {
                        format!("index out of bounds: the length is {len} but the index is {index}")
                    }
                    _ => "index out of bounds".to_owned(),
                }
            }
            AssertKind::Overflow(op) => {
                let operands = data.stmts.iter().rev().find_map(|stmt| match &stmt.kind {
                    StatementKind::Assign(_, Rvalue::CheckedBinaryOp(own, a, b)) if own == op => {
                        Some((a, b))
                    }
                    _ => None,
                });
                let mut name = |op: &Operand| {
                    let ty = self.operand_ty(op);
                    let bits = self.operand(op).ok()?.bits()?;
                    Some(number(bits, ty, self.cx.tcx.pointer_width))
                };
                let names = operands.and_then(|(a, b)| Some((name(a)?, name(b)?)));
                match (op, names) {
                    (BinOp::Shl | BinOp::Shr, names) => {
                        let direction = if *op == BinOp::Shl { "left" } else { "right" };
                        let by = names.map_or_else(String::new, |(_, by)| format!(" by `{by}`"));
                        format!("attempt to shift {direction}{by}, which would overflow")
                    }
                    (_, Some((a, b))) => {
                        let sign = match op {
                            BinOp::Add => "+",
                            BinOp::Sub => "-",
                            BinOp::Mul => "*",
                            BinOp::Div => "/",
                            _ => "%",
                        };
                        format!("attempt to compute `{a} {sign} {b}`, which would overflow")
                    }
                    _ => "attempt to compute a value that would overflow".to_owned(),
                }
            }
            AssertKind::OverflowNeg => "attempt to negate a value, which would overflow".to_owned(),
            AssertKind::DivisionByZero | AssertKind::RemainderByZero => {
                let TerminatorKind::Assert { target, .. } =
                    &data.terminator.as_ref().expect("it's what failed").kind
                else {
                    return;
                };
                let dividend = (self.body.blocks[target.index()].stmts.iter()).find_map(|stmt| {
                    match &stmt.kind {
                        StatementKind::Assign(_, Rvalue::BinaryOp(op, a, _))
                            if matches!(op, BinOp::Div | BinOp::Rem) =>
                        {
                            Some(a)
                        }
                        _ => None,
                    }
                });
                let dividend = dividend.and_then(|op| {
                    let ty = self.operand_ty(op);
                    let bits = self.operand(op).ok()?.bits()?;
                    Some(format!(
                        " `{}`",
                        number(bits, ty, self.cx.tcx.pointer_width)
                    ))
                });
                let of = dividend.unwrap_or_default();
                if matches!(msg, AssertKind::DivisionByZero) {
                    format!("attempt to divide{of} by zero")
                } else {
                    format!("attempt to calculate the remainder of{of} with a divisor of zero")
                }
            }
            // Others are about what the program does with memory.
            _ => return,
        };
        super::failure::is(span, message);
    }

    /// The message of `panic!` if it has no arguments: a string's address, and twice its length
    /// plus one.
    fn panic_text(&self, arguments: &Image) -> Option<String> {
        let rest: [u8; 8] = arguments.bytes.get(8..16)?.try_into().ok()?;
        let rest = u64::from_le_bytes(rest);
        if arguments.bytes.len() != 16 || rest & 1 == 0 {
            return None;
        }
        let mut text = arguments.clone();
        text.bytes[8..16].copy_from_slice(&(rest >> 1).to_le_bytes());
        let text = self.cx.deref_image(&text, Ty::STR).ok()?;
        String::from_utf8(text.bytes.to_vec()).ok()
    }

    fn step(&mut self) -> Result<(), String> {
        *self.fuel = self
            .fuel
            .checked_sub(1)
            .ok_or("constant evaluation step limit")?;
        Ok(())
    }
    fn ty(&self, ty: Ty) -> Ty {
        self.cx.mono_const_ty(ty, self.args)
    }
    fn place_ty(&self, place: &Place) -> Ty {
        self.ty(urc_mir::mono::place_ty(self.cx.tcx, self.body, place))
    }
    fn operand_ty(&self, op: &Operand) -> Ty {
        match op {
            Operand::Constant(c) => self.ty(c.ty),
            Operand::Copy(p) | Operand::Move(p) => self.place_ty(p),
        }
    }
    fn scalar(&self, ty: Ty, bits: u128) -> Result<Image, String> {
        let mut value = self.cx.empty_image(ty)?;
        if value.bytes.len() > 16 {
            return Err("non-scalar constant value".into());
        }
        let len = value.bytes.len();
        value.bytes.copy_from_slice(&bits.to_le_bytes()[..len]);
        Ok(value)
    }
    fn operand(&mut self, op: &Operand) -> Result<Image, String> {
        self.step()?;
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.read_place(p),
            Operand::Constant(c) => {
                let ty = self.ty(c.ty);
                match &c.kind {
                    ConstValue::Scalar(bits) => self.scalar(ty, *bits),
                    ConstValue::ZeroSized => {
                        let value = self.cx.empty_image(ty)?;
                        if !value.bytes.is_empty() {
                            return Err("non-zero-sized constant without a value".into());
                        }
                        Ok(value)
                    }
                    ConstValue::Unevaluated(value) => {
                        self.scalar(ty, self.cx.eval_const(value.subst(self.args))?)
                    }
                    ConstValue::Item(def, args) => {
                        let args = args.subst(self.args);
                        let (def, args) = match self.cx.resolve(*def, args) {
                            Some(Instance {
                                kind: InstanceKind::Item(def),
                                args,
                            }) => (def, args),
                            _ => (*def, args),
                        };
                        self.cx.item_image(def, args, ty, self.depth + 1)
                    }
                    ConstValue::Expr(body, expr, args) => {
                        let args = args.unwrap_or(self.args);
                        self.cx
                            .inline_expr_image_at(*body, *expr, ty, args, self.depth + 1)
                    }
                    ConstValue::FieldDefault(body, args) => {
                        let expr = self.cx.tcx.hir.body(*body).value;
                        let args = args.subst(self.args);
                        self.cx
                            .inline_expr_image_at(*body, expr, ty, args, self.depth + 1)
                    }
                    ConstValue::Bytes(bytes) => {
                        let mut out = self.cx.empty_image(ty)?;
                        out.relocs.push(Reloc {
                            offset: 0,
                            symbol: self.cx.intern_const_image(Image {
                                bytes: bytes.to_vec(),
                                align: 1,
                                relocs: Vec::new(),
                            }),
                            kind: RelocKind::Abs64,
                            addend: 0,
                        });
                        if out.bytes.len() == 16 {
                            out.bytes[8..16].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
                        }
                        Ok(out)
                    }
                    ConstValue::StaticRef(def) => {
                        let mut out = self.cx.empty_image(ty)?;
                        out.relocs.push(Reloc {
                            offset: 0,
                            symbol: self.cx.request_static(*def),
                            kind: RelocKind::Abs64,
                            addend: 0,
                        });
                        Ok(out)
                    }
                }
            }
        }
    }

    fn projection(&self, ty: Ty, projection: &PlaceElem) -> Result<(Ty, u64), String> {
        match projection {
            PlaceElem::Field(index, field) => {
                let layout = self
                    .cx
                    .lcx
                    .layout_of(ty)
                    .map_err(|e| format!("constant field layout: {e:?}"))?;
                Ok((self.ty(*field), layout.field_offset(*index as usize)))
            }
            PlaceElem::Index(index) => {
                let index = self.values[index.index()]
                    .as_ref()
                    .and_then(Image::bits)
                    .ok_or("uninitialized constant index")?;
                self.array_offset(ty, index)
            }
            PlaceElem::ConstantIndex {
                offset, from_end, ..
            } => {
                let index = if *from_end {
                    let TyKind::Array(_, len) = *ty.kind() else {
                        return Err("constant index on a non-array".into());
                    };
                    self.cx
                        .eval_const(len)?
                        .checked_sub(*offset as u128)
                        .ok_or("constant index underflow")?
                } else {
                    *offset as u128
                };
                self.array_offset(ty, index)
            }
            _ => Err("unsupported constant projection".into()),
        }
    }
    fn array_offset(&self, ty: Ty, index: u128) -> Result<(Ty, u64), String> {
        let TyKind::Array(element, len) = *ty.kind() else {
            return Err("constant indexing requires an array".into());
        };
        if index >= self.cx.eval_const(len)? {
            return Err("constant array index out of bounds".into());
        }
        let size = self
            .cx
            .lcx
            .layout_of(element)
            .map_err(|e| format!("constant element layout: {e:?}"))?
            .size;
        Ok((
            element,
            (index as u64)
                .checked_mul(size)
                .ok_or("constant array offset overflow")?,
        ))
    }
    fn read_place(&self, place: &Place) -> Result<Image, String> {
        let mut ty = self.ty(self.body.local_ty(place.local));
        let mut dynamic_len = None;
        let mut downcast = None;
        // What's read is found first and copied then: a loop over a large table would copy
        // all of it each time otherwise.
        let mut memory = match (
            self.addresses[place.local.index()],
            &self.values[place.local.index()],
        ) {
            (Some(symbol), _) => Memory::Shared(self.cx.allocation_image(symbol)?),
            (_, Some(value)) => Memory::Borrowed(value),
            (_, None)
                if self.cx.lcx.layout_of(ty).is_ok_and(|layout| {
                    layout.size == 0 && !matches!(layout.abi, urc_mir::layout::Abi::Uninhabited)
                }) =>
            {
                Memory::Shared(Arc::new(self.cx.empty_image(ty)?))
            }
            (_, None) => {
                return Err(format!(
                    "read of uninitialized constant {place:?} in {:?}",
                    self.body.source
                ));
            }
        };
        let mut offset = 0u64;
        let mut size = memory.bytes.len() as u64;
        for projection in &place.projection {
            if let PlaceElem::Downcast(variant) = projection {
                downcast = Some(*variant);
                continue;
            }
            if let PlaceElem::Deref = projection {
                let pointee = match *ty.kind() {
                    TyKind::Ref(pointee, _) | TyKind::RawPtr(pointee, _) => pointee,
                    _ => return Err("unsupported constant dereference".into()),
                };
                let pointer = memory.field(offset, self.cx.empty_image(ty)?)?;
                dynamic_len = if matches!(pointee.kind(), TyKind::Slice(_) | TyKind::Str) {
                    let metadata = pointer.bytes.get(8..16);
                    let metadata = metadata.ok_or("constant metadata missing")?;
                    Some(u64::from_le_bytes(metadata.try_into().unwrap()))
                } else {
                    None
                };
                (memory, offset, size) = match self.cx.pointee(&pointer, pointee)? {
                    Some((image, offset, size)) => (Memory::Shared(image), offset, size),
                    None => {
                        let empty = Arc::new(self.cx.empty_image(pointee)?);
                        (Memory::Shared(empty), 0, 0)
                    }
                };
                ty = pointee;
                continue;
            }
            let (part, part_ty, part_size) =
                if let PlaceElem::Subslice { from, to, .. } = projection {
                    let (element, len) = match *ty.kind() {
                        TyKind::Array(element, len) => (element, self.cx.eval_const(len)? as u64),
                        TyKind::Slice(element) => {
                            (element, dynamic_len.ok_or("constant slice length missing")?)
                        }
                        _ => return Err("constant subslice on a non-array/slice".into()),
                    };
                    let end = len.checked_sub(*to).ok_or("constant subslice underflow")?;
                    if *from > end || end > len {
                        return Err("constant subslice out of bounds".into());
                    }
                    let element = self.size_of(element)?;
                    dynamic_len = Some(end - from);
                    (
                        from.checked_mul(element)
                            .ok_or("constant subslice overflow")?,
                        self.ty(urc_mir::mono::projection_ty(self.cx.tcx, ty, projection)),
                        (end - from)
                            .checked_mul(element)
                            .ok_or("constant subslice overflow")?,
                    )
                } else {
                    let projection_ty = if let TyKind::Slice(element) = *ty.kind() {
                        let len = dynamic_len.ok_or("constant slice length missing")?;
                        Ty::array(
                            element,
                            Const::new(Ty::USIZE, ConstKind::Value(len as u128)),
                        )
                    } else {
                        ty
                    };
                    let (field, at) = if let (Some(variant), PlaceElem::Field(index, field)) =
                        (downcast.take(), projection)
                    {
                        let layout = self
                            .cx
                            .lcx
                            .layout_of(ty)
                            .map_err(|e| format!("constant variant: {e:?}"))?;
                        (
                            self.ty(*field),
                            self.cx
                                .lcx
                                .variant_layout(&layout, variant)
                                .field_offset(*index as usize),
                        )
                    } else {
                        self.projection(projection_ty, projection)?
                    };
                    dynamic_len = None;
                    (at, field, self.size_of(field)?)
                };
            if part.checked_add(part_size).is_none_or(|end| end > size) {
                return Err("constant projection outside allocation".into());
            }
            offset += part;
            size = part_size;
            ty = part_ty;
        }
        if offset == 0 && size == memory.bytes.len() as u64 {
            return Ok(memory.into_image());
        }
        let mut output = self.cx.empty_image(ty)?;
        output.bytes.resize(size as usize, 0);
        memory.field(offset, output)
    }
    fn size_of(&self, ty: Ty) -> Result<u64, String> {
        let layout = self.cx.lcx.layout_of(ty);
        Ok(layout
            .map_err(|e| format!("constant part layout: {e:?}"))?
            .size)
    }
    fn write_place(&mut self, place: &Place, value: Image) -> Result<(), String> {
        let expected = self.cx.empty_image(self.place_ty(place))?.bytes.len();
        if value.bytes.len() != expected {
            return Err("constant assignment size mismatch".into());
        }
        if place.projection.is_empty() {
            self.values[place.local.index()] = Some(value);
        } else if place.projection.contains(&PlaceElem::Deref) {
            // To wherever the pointer points: another local or an outer frame's.
            let output = Ty::ptr(self.place_ty(place), hir::Mutability::Mut);
            let pointer = self.address(place, output)?;
            return self.store(&pointer, &value);
        } else {
            // A const intrinsic or a nested frame may have written through a
            // pointer to this local since its last direct assignment.
            if let Some(symbol) = self.addresses[place.local.index()] {
                let current = self.cx.allocation_image(symbol)?;
                self.values[place.local.index()] = Some(Arc::unwrap_or_clone(current));
            }
            let mut ty = self.ty(self.body.local_ty(place.local));
            let mut offset = 0u64;
            for projection in &place.projection {
                let (field, field_offset) = self.projection(ty, projection)?;
                offset = offset
                    .checked_add(field_offset)
                    .ok_or("constant field offset overflow")?;
                ty = field;
            }
            self.values[place.local.index()]
                .as_mut()
                .ok_or("write through an uninitialized constant local")?
                .write(offset, &value)?;
        }
        if let Some(symbol) = self.addresses[place.local.index()] {
            let mut pool = self.cx.constants.lock().unwrap();
            let index = *pool
                .allocation_indices
                .get(&symbol)
                .ok_or("constant local allocation missing")?;
            pool.entries[index].1 = Arc::new(self.values[place.local.index()].clone().unwrap());
        }
        Ok(())
    }

    /// Writes through a pointer, which must point into a mutable local.
    fn store(&self, pointer: &Image, value: &Image) -> Result<(), String> {
        if value.bytes.is_empty() {
            return Ok(());
        }
        let target = pointer
            .relocs
            .iter()
            .find(|r| r.offset == 0)
            .ok_or("constant write through a pointer without provenance")?;
        let offset =
            u64::try_from(target.addend).map_err(|_| "negative constant pointer offset")?;
        let mut pool = self.cx.constants.lock().unwrap();
        if !pool.mutable_locals.contains(&target.symbol) {
            return Err("constant write to memory that isn't a mutable local".into());
        }
        let index = *pool
            .allocation_indices
            .get(&target.symbol)
            .ok_or("constant write outside known storage")?;
        Arc::make_mut(&mut pool.entries[index].1).write(offset, value)
    }

    /// `count` elements of `ty` behind a pointer.
    fn load_many(&self, pointer: &Image, ty: Ty, count: u128) -> Result<Image, String> {
        let len = Const::new(Ty::USIZE, ConstKind::Value(count));
        self.cx.deref_image(pointer, Ty::array(ty, len))
    }

    /// The symbol and byte offset a pointer has.
    fn pointer_parts(pointer: &Image) -> Option<(Name, i64)> {
        let reloc = pointer.relocs.iter().find(|r| r.offset == 0)?;
        Some((reloc.symbol, reloc.addend))
    }

    /// Intrinsics that read, write or compare memory, or ask about types.
    fn memory_intrinsic(
        &self,
        name: &str,
        args: Args,
        inputs: &[Image],
        ty: Ty,
    ) -> Result<Option<Image>, String> {
        let layout = |ty| {
            let layout = self.cx.lcx.layout_of(ty);
            layout.map_err(|e| format!("constant layout: {e:?}"))
        };
        let value = match (name, inputs) {
            // Constants are always evaluated with these checks.
            ("overflow_checks" | "ub_checks", []) => self.scalar(ty, 1)?,
            ("black_box", [value]) => value.clone(),
            ("forget" | "assert_mem_uninitialized_valid" | "cold_path", _) => {
                self.cx.empty_image(ty)?
            }
            ("unreachable", []) => {
                return Err("constant execution reached unreachable code".into());
            }
            ("size_of", []) => self.scalar(ty, layout(args.ty(0))?.size as u128)?,
            ("align_of" | "min_align_of", []) => {
                self.scalar(ty, layout(args.ty(0))?.align as u128)?
            }
            ("size_of_val" | "align_of_val", [pointer]) => {
                let pointee = args.ty(0);
                let (size, align) = match *pointee.kind() {
                    TyKind::Slice(element) => {
                        let element = layout(element)?;
                        let count = pointer.field(8, self.cx.empty_image(Ty::USIZE)?)?.bits();
                        let count = count.ok_or("constant metadata missing")?;
                        (count * element.size as u128, element.align)
                    }
                    TyKind::Str => {
                        let count = pointer.field(8, self.cx.empty_image(Ty::USIZE)?)?.bits();
                        (count.ok_or("constant metadata missing")?, 1)
                    }
                    _ if self.cx.lcx.pointee_metadata(pointee).is_some() => return Ok(None),
                    _ => (layout(pointee)?.size as u128, layout(pointee)?.align),
                };
                let wanted = if name == "size_of_val" {
                    size
                } else {
                    align as u128
                };
                self.scalar(ty, wanted)?
            }
            ("discriminant_value", [pointer]) => {
                let value = self.cx.deref_image(pointer, args.ty(0))?;
                self.scalar(ty, self.discriminant(&value, args.ty(0))?)?
            }
            ("variant_count", []) => {
                let TyKind::Adt(def, _) = *args.ty(0).kind() else {
                    return Ok(None);
                };
                self.scalar(ty, self.cx.tcx.adt_def(def).variants.len() as u128)?
            }
            ("read_via_copy", [pointer]) => self.cx.deref_image(pointer, ty)?,
            ("write_via_move", [pointer, value]) => {
                self.store(pointer, value)?;
                self.cx.empty_image(ty)?
            }
            ("copy" | "copy_nonoverlapping", [from, to, count]) => {
                let count = count.bits().ok_or("non-scalar constant copy count")?;
                if count != 0 && layout(args.ty(0))?.size != 0 {
                    let value = self.load_many(from, args.ty(0), count)?;
                    self.store(to, &value)?;
                }
                self.cx.empty_image(ty)?
            }
            ("compare_bytes", [left, right, count]) => {
                let count = count
                    .bits()
                    .ok_or("non-scalar constant comparison length")?;
                let mut order = std::cmp::Ordering::Equal;
                if count != 0 {
                    let left = self.load_many(left, Ty::U8, count)?;
                    let right = self.load_many(right, Ty::U8, count)?;
                    if !left.relocs.is_empty() || !right.relocs.is_empty() {
                        return Err("constant comparison of pointer bytes".into());
                    }
                    order = left.bytes.cmp(&right.bytes);
                }
                self.scalar(ty, order as i32 as u128)?
            }
            ("raw_eq", [left, right]) => {
                let left = self.cx.deref_image(left, args.ty(0))?;
                let right = self.cx.deref_image(right, args.ty(0))?;
                if !left.relocs.is_empty() || !right.relocs.is_empty() {
                    return Err("constant comparison of pointer bytes".into());
                }
                self.scalar(ty, (left.bytes == right.bytes) as u128)?
            }
            ("ptr_offset_from" | "ptr_offset_from_unsigned", [left, right]) => {
                let (Some((left, a)), Some((right, b))) =
                    (Self::pointer_parts(left), Self::pointer_parts(right))
                else {
                    // Addresses without a place are only as far apart as it takes to be equal.
                    if left.bits().is_some() && left.bits() == right.bits() {
                        return Ok(Some(self.scalar(ty, 0)?));
                    }
                    return Err("constant distance between addresses".into());
                };
                let size = layout(args.ty(0))?.size as i64;
                let distance = a.checked_sub(b);
                let distance = distance.filter(|by| left == right && size > 0 && by % size == 0);
                let Some(distance) = distance else {
                    return Err("constant distance between unrelated pointers".into());
                };
                if name.ends_with("unsigned") && a < b {
                    return Err("negative constant pointer distance".into());
                }
                self.scalar(ty, (distance / size) as i128 as u128)?
            }
            // 1: equal, 0: different, 2: unknown until run time.
            ("ptr_guaranteed_cmp", [left, right]) => {
                let known = match (Self::pointer_parts(left), Self::pointer_parts(right)) {
                    (Some(a), Some(b)) if a.0 == b.0 => (a.1 == b.1) as u128,
                    (None, None) => (left.bits() == right.bits()) as u128,
                    // Null is no object's address.
                    (Some(_), None) if right.bits() == Some(0) => 0,
                    (None, Some(_)) if left.bits() == Some(0) => 0,
                    _ => 2,
                };
                self.scalar(ty, known)?
            }
            ("three_way_compare", [left, right]) => {
                let (Some(a), Some(b)) = (left.bits(), right.bits()) else {
                    return Err("non-scalar constant comparison".into());
                };
                let width = self.cx.tcx.pointer_width;
                let order = if args.ty(0).is_signed() {
                    let signed = |bits| urc_ty::consteval::sext(bits, args.ty(0), width);
                    signed(a).cmp(&signed(b))
                } else {
                    a.cmp(&b)
                };
                self.scalar(ty, order as i32 as u128)?
            }
            _ => return Ok(None),
        };
        Ok(Some(value))
    }

    fn address(&mut self, place: &Place, output_ty: Ty) -> Result<Image, String> {
        let mut ty = self.ty(self.body.local_ty(place.local));
        let mut downcast = None;
        let symbol = if let Some(symbol) = self.addresses[place.local.index()] {
            symbol
        } else {
            let value = self.read_place(&Place::local(place.local))?;
            let symbol = self.cx.intern_const_image(value);
            if self.body.locals[place.local.index()].mutable {
                self.cx
                    .constants
                    .lock()
                    .unwrap()
                    .mutable_locals
                    .insert(symbol);
            }
            self.addresses[place.local.index()] = Some(symbol);
            symbol
        };
        let mut pointer = Image {
            bytes: vec![0; 8],
            align: 8,
            relocs: vec![Reloc {
                offset: 0,
                symbol,
                kind: RelocKind::Abs64,
                addend: 0,
            }],
        };
        for projection in &place.projection {
            let offset = match projection {
                PlaceElem::Downcast(variant) => {
                    downcast = Some(*variant);
                    continue;
                }
                PlaceElem::Deref => {
                    let pointee = match *ty.kind() {
                        TyKind::Ref(pointee, _) | TyKind::RawPtr(pointee, _) => pointee,
                        _ => return Err("constant address dereference requires a pointer".into()),
                    };
                    pointer = self.cx.deref_image(&pointer, ty)?;
                    ty = pointee;
                    continue;
                }
                PlaceElem::Subslice { from, to, .. } => {
                    let (element, len) = match *ty.kind() {
                        TyKind::Array(element, len) => (element, self.cx.eval_const(len)? as u64),
                        TyKind::Slice(element) => (
                            element,
                            u64::from_le_bytes(
                                pointer
                                    .bytes
                                    .get(8..16)
                                    .ok_or("constant metadata missing")?
                                    .try_into()
                                    .unwrap(),
                            ),
                        ),
                        _ => {
                            return Err(
                                "constant subslice address requires an array or slice".into()
                            );
                        }
                    };
                    let end = len.checked_sub(*to).ok_or("constant subslice underflow")?;
                    if *from > end || end > len {
                        return Err("constant subslice out of bounds".into());
                    }
                    let size = self
                        .cx
                        .lcx
                        .layout_of(element)
                        .map_err(|e| format!("constant address: {e:?}"))?
                        .size;
                    if matches!(ty.kind(), TyKind::Slice(_)) {
                        pointer.bytes[8..16].copy_from_slice(&(end - from).to_le_bytes());
                    } else {
                        // Of an array it is an array.
                        let part = PlaceElem::Subslice {
                            from: *from,
                            to: *to,
                            from_end: false,
                        };
                        ty = self.ty(urc_mir::mono::projection_ty(self.cx.tcx, ty, &part));
                    }
                    from.checked_mul(size).ok_or("constant address overflow")?
                }
                _ => {
                    let projection_ty = if let TyKind::Slice(element) = *ty.kind() {
                        let len = u64::from_le_bytes(
                            pointer
                                .bytes
                                .get(8..16)
                                .ok_or("constant metadata missing")?
                                .try_into()
                                .unwrap(),
                        );
                        Ty::array(
                            element,
                            Const::new(Ty::USIZE, ConstKind::Value(len as u128)),
                        )
                    } else {
                        ty
                    };
                    let (field, offset) = if let (Some(variant), PlaceElem::Field(index, field)) =
                        (downcast.take(), projection)
                    {
                        let layout = self
                            .cx
                            .lcx
                            .layout_of(ty)
                            .map_err(|e| format!("constant variant address: {e:?}"))?;
                        (
                            self.ty(*field),
                            self.cx
                                .lcx
                                .variant_layout(&layout, variant)
                                .field_offset(*index as usize),
                        )
                    } else {
                        self.projection(projection_ty, projection)?
                    };
                    ty = field;
                    // A DST tail field inherits its enclosing pointer's
                    // metadata (e.g. CStr.inner: [c_char]). Indexing a slice
                    // or selecting a sized field produces a thin pointer.
                    if self.cx.lcx.pointee_metadata(field).is_none() {
                        pointer.bytes.truncate(8);
                        pointer.relocs.retain(|reloc| reloc.offset < 8);
                    }
                    offset
                }
            };
            let reloc = pointer
                .relocs
                .iter_mut()
                .find(|r| r.offset == 0)
                .ok_or("constant address has no provenance")?;
            reloc.addend = reloc
                .addend
                .checked_add(i64::try_from(offset).map_err(|_| "constant address overflow")?)
                .ok_or("constant address overflow")?;
        }
        let output = self.cx.empty_image(output_ty)?;
        if output.bytes.len() != pointer.bytes.len() {
            return Err(format!(
                "constant address metadata mismatch: {place:?}, pointee `{ty}`, output `{output_ty}` ({} vs {} bytes)",
                pointer.bytes.len(),
                output.bytes.len()
            ));
        }
        pointer.align = output.align;
        Ok(pointer)
    }

    fn binary_bits(&self, op: BinOp, ty: Ty, a: u128, b: u128) -> Result<(u128, bool), String> {
        if ty.is_float() {
            return float_binary_bits(op, ty, a, b).map(|bits| (bits, false));
        }
        if !ty.is_integral() && ty != Ty::BOOL && ty != Ty::CHAR {
            return Err("non-integer constant arithmetic".into());
        }
        let width = urc_ty::consteval::int_bits(ty, self.cx.tcx.pointer_width);
        let mask = u128::MAX >> (128 - width);
        let overflow = if matches!(op, BinOp::Shl | BinOp::Shr) {
            b >= width as u128
        } else if ty.is_signed() {
            let a = urc_ty::consteval::sext(a, ty, self.cx.tcx.pointer_width);
            let b = urc_ty::consteval::sext(b, ty, self.cx.tcx.pointer_width);
            let min = if width == 128 {
                i128::MIN
            } else {
                -(1i128 << (width - 1))
            };
            let max = if width == 128 {
                i128::MAX
            } else {
                (1i128 << (width - 1)) - 1
            };
            match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul => {
                    let result = match op {
                        BinOp::Add => a.checked_add(b),
                        BinOp::Sub => a.checked_sub(b),
                        _ => a.checked_mul(b),
                    };
                    result.is_none_or(|value| value < min || value > max)
                }
                BinOp::Div | BinOp::Rem => a == min && b == -1,
                _ => false,
            }
        } else {
            match op {
                BinOp::Add => a.checked_add(b).is_none_or(|value| value > mask),
                BinOp::Sub => a < b,
                BinOp::Mul => a.checked_mul(b).is_none_or(|value| value > mask),
                _ => false,
            }
        };
        let hir_op = match op {
            BinOp::Add => hir::BinOpKind::Add,
            BinOp::Sub => hir::BinOpKind::Sub,
            BinOp::Mul => hir::BinOpKind::Mul,
            BinOp::Div => hir::BinOpKind::Div,
            BinOp::Rem => hir::BinOpKind::Rem,
            BinOp::BitAnd => hir::BinOpKind::BitAnd,
            BinOp::BitOr => hir::BinOpKind::BitOr,
            BinOp::BitXor => hir::BinOpKind::BitXor,
            BinOp::Shl => hir::BinOpKind::Shl,
            BinOp::Shr => hir::BinOpKind::Shr,
            BinOp::Eq => hir::BinOpKind::Eq,
            BinOp::Ne => hir::BinOpKind::Ne,
            BinOp::Lt => hir::BinOpKind::Lt,
            BinOp::Le => hir::BinOpKind::Le,
            BinOp::Gt => hir::BinOpKind::Gt,
            BinOp::Ge => hir::BinOpKind::Ge,
            _ => return Err("unsupported constant binary operation".into()),
        };
        let b = if matches!(op, BinOp::Shl | BinOp::Shr) {
            b % width as u128
        } else {
            b
        };
        let value =
            urc_ty::consteval::eval_binary_bits(hir_op, a, ty, b, self.cx.tcx.pointer_width)
                .ok_or("invalid constant arithmetic")?
                .0;
        Ok((value, overflow))
    }

    fn pointer_offset(
        &self,
        mut pointer: Image,
        pointee: Ty,
        index: i128,
        wrapping: bool,
    ) -> Result<Image, String> {
        let size = self
            .cx
            .lcx
            .layout_of(pointee)
            .map_err(|e| format!("constant pointer element: {e:?}"))?
            .size;
        let delta = if wrapping {
            index.wrapping_mul(size as i128)
        } else {
            index
                .checked_mul(size as i128)
                .ok_or("constant pointer offset overflow")?
        };
        if delta == 0 {
            return Ok(pointer);
        }
        if wrapping && let Some(address) = pointer.bits() {
            // An address without a place.
            let address = (address as u64).wrapping_add(delta as u64);
            pointer.bytes[..8].copy_from_slice(&address.to_le_bytes());
            return Ok(pointer);
        }
        let reloc = pointer
            .relocs
            .iter_mut()
            .find(|r| r.offset == 0)
            .ok_or("constant pointer has no provenance")?;
        if wrapping {
            reloc.addend = reloc.addend.wrapping_add(delta as i64);
        } else {
            let addend = delta
                .checked_add(reloc.addend as i128)
                .ok_or("constant pointer offset overflow")?;
            let len = self.cx.allocation_image(reloc.symbol)?.bytes.len();
            if addend < 0 || addend > len as i128 {
                return Err("constant pointer offset outside allocation".into());
            }
            reloc.addend = i64::try_from(addend).map_err(|_| "constant pointer offset overflow")?;
        }
        Ok(pointer)
    }

    /// The discriminant of a value of type `source_ty`, sign-extended if it's signed.
    fn discriminant(&self, value: &Image, source_ty: Ty) -> Result<u128, String> {
        use urc_mir::layout::{Primitive, TagEncoding, Variants};
        let TyKind::Adt(def, _) = *source_ty.kind() else {
            return Ok(0);
        };
        if !self.cx.tcx.adt_def(def).is_enum() {
            return Ok(0);
        }
        let layout = self
            .cx
            .lcx
            .layout_of(source_ty)
            .map_err(|e| format!("constant discriminant: {e:?}"))?;
        let discriminants = self.cx.lcx.discriminants(&self.cx.tcx.adt_def(def));
        let variant = match &layout.variants {
            Variants::Single { index } => *index,
            Variants::Multiple {
                tag,
                encoding,
                tag_offset,
                ..
            } => {
                let size = tag.prim.size(8);
                let raw = value.field(
                    *tag_offset,
                    Image {
                        bytes: vec![0; size as usize],
                        align: 1,
                        relocs: Vec::new(),
                    },
                )?;
                match encoding {
                    TagEncoding::Direct => {
                        let mut bits = raw.bits().ok_or("constant enum tag contains a pointer")?;
                        if matches!(tag.prim, Primitive::Int(_, true)) && size < 16 {
                            bits =
                                (((bits << (128 - size * 8)) as i128) >> (128 - size * 8)) as u128;
                        }
                        return Ok(bits);
                    }
                    TagEncoding::Niche {
                        untagged,
                        variants_start,
                        variants_end,
                        niche_start,
                    } => {
                        if !raw.relocs.is_empty() {
                            if !matches!(tag.prim, Primitive::Pointer)
                                || *niche_start != 0
                                || variants_start != variants_end
                            {
                                return Err(format!(
                                    "unsupported pointer niche constant for {source_ty}: {tag:?}, {encoding:?}"
                                ));
                            }
                            *untagged
                        } else {
                            let bits = raw.bits().ok_or("non-scalar constant enum niche")?;
                            let relative =
                                bits.wrapping_sub(*niche_start) & (u128::MAX >> (128 - size * 8));
                            if relative <= (*variants_end - *variants_start) as u128 {
                                *variants_start + relative as u32
                            } else {
                                *untagged
                            }
                        }
                    }
                }
            }
        };
        Ok(*discriminants
            .get(variant as usize)
            .ok_or("invalid constant enum variant")? as u128)
    }

    fn rvalue(&mut self, rv: &Rvalue, ty: Ty) -> Result<Image, String> {
        match rv {
            Rvalue::Use(op) => self.operand(op),
            Rvalue::BytesEq(left, right) => {
                let pointee = |ty: Ty| match *ty.kind() {
                    TyKind::Ref(t, _) | TyKind::RawPtr(t, _) => Ok(t),
                    _ => Err("constant byte comparison requires pointers".to_string()),
                };
                let lty = pointee(self.operand_ty(left))?;
                let rty = pointee(self.operand_ty(right))?;
                let left = self.operand(left)?;
                let right = self.operand(right)?;
                let left = self.cx.deref_image(&left, lty)?;
                let right = self.cx.deref_image(&right, rty)?;
                self.scalar(Ty::BOOL, (left.bytes == right.bytes) as u128)
            }
            Rvalue::CopyForDeref(place) => self.read_place(place),
            Rvalue::BinaryOp(op, left, right) | Rvalue::CheckedBinaryOp(op, left, right) => {
                let left_ty = self.operand_ty(left);
                if *op == BinOp::Offset {
                    let pointee = match *left_ty.kind() {
                        TyKind::RawPtr(pointee, _) | TyKind::Ref(pointee, _) => pointee,
                        _ => return Err("constant offset on a non-pointer".into()),
                    };
                    let right_ty = self.operand_ty(right);
                    let pointer = self.operand(left)?;
                    let index = self
                        .operand(right)?
                        .bits()
                        .ok_or("non-scalar constant pointer offset")?;
                    let index = if right_ty.is_signed() {
                        urc_ty::consteval::sext(index, right_ty, self.cx.tcx.pointer_width)
                    } else {
                        i128::try_from(index).map_err(|_| "constant pointer offset overflow")?
                    };
                    return self.pointer_offset(pointer, pointee, index, false);
                }
                let a = self
                    .operand(left)?
                    .bits()
                    .ok_or("non-scalar constant arithmetic")?;
                let b = self
                    .operand(right)?
                    .bits()
                    .ok_or("non-scalar constant arithmetic")?;
                let (bits, overflow) = self.binary_bits(*op, left_ty, a, b)?;
                if matches!(rv, Rvalue::CheckedBinaryOp(..)) {
                    let mut out = self.cx.empty_image(ty)?;
                    let layout = self
                        .cx
                        .lcx
                        .layout_of(ty)
                        .map_err(|e| format!("constant checked result: {e:?}"))?;
                    out.write(layout.field_offset(0), &self.scalar(left_ty, bits)?)?;
                    out.write(
                        layout.field_offset(1),
                        &self.scalar(Ty::BOOL, overflow as u128)?,
                    )?;
                    Ok(out)
                } else if overflow {
                    Err("constant arithmetic overflow".into())
                } else {
                    self.scalar(ty, bits)
                }
            }
            Rvalue::UnaryOp(op, input) => {
                let source = self.operand_ty(input);
                if matches!(op, UnOp::PtrMetadata) {
                    let value = self.operand(input)?;
                    return self.scalar(
                        ty,
                        if value.bytes.len() == 16 {
                            u64::from_le_bytes(value.bytes[8..16].try_into().unwrap()) as u128
                        } else {
                            0
                        },
                    );
                }
                let bits = self
                    .operand(input)?
                    .bits()
                    .ok_or("non-scalar constant unary operation")?;
                if matches!(op, UnOp::Neg) && matches!(source, Ty::F32 | Ty::F64) {
                    let sign = if source == Ty::F32 { 31 } else { 63 };
                    return self.scalar(ty, bits ^ (1u128 << sign));
                }
                if !source.is_integral() && source != Ty::BOOL {
                    return Err("unsupported constant unary type".into());
                }
                if matches!(op, UnOp::Neg)
                    && source.is_signed()
                    && bits
                        == 1u128
                            << (urc_ty::consteval::int_bits(source, self.cx.tcx.pointer_width) - 1)
                {
                    return Err("constant negation overflow".into());
                }
                self.scalar(
                    ty,
                    match op {
                        UnOp::Neg => bits.wrapping_neg(),
                        UnOp::Not if source == Ty::BOOL => (bits == 0) as u128,
                        UnOp::Not => !bits,
                        _ => return Err("unsupported constant unary operation".into()),
                    },
                )
            }
            Rvalue::Cast(
                CastKind::IntToFloat | CastKind::FloatToFloat | CastKind::FloatToInt,
                input,
                _,
            ) => {
                let source = self.operand_ty(input);
                self.cx.float_cast_image(self.operand(input)?, source, ty)
            }
            Rvalue::Cast(CastKind::IntToInt | CastKind::AddrToPtr, input, _) => {
                let source_ty = self.operand_ty(input);
                let value = self.operand(input)?;
                // An enum's storage is not its discriminant.
                if matches!(source_ty.kind(), TyKind::Adt(..)) {
                    let bits = self.discriminant(&value, source_ty)?;
                    return self.scalar(ty, bits);
                }
                let bits = value.bits().ok_or("non-scalar constant cast")?;
                let bits = if source_ty.is_signed() {
                    urc_ty::consteval::sext(bits, source_ty, self.cx.tcx.pointer_width) as u128
                } else {
                    bits
                };
                self.scalar(ty, bits)
            }
            Rvalue::Cast(CastKind::ReifyFnPointer, input, _) => {
                let TyKind::FnDef(def, args) = *self.operand_ty(input).kind() else {
                    return Err("constant function pointer without function item".into());
                };
                let instance = self
                    .cx
                    .resolve_pointer(def, args)
                    .ok_or("unresolved constant function pointer")?;
                self.cx.request(instance);
                let mut output = self.cx.empty_image(ty)?;
                output.relocs.push(Reloc {
                    offset: 0,
                    symbol: self.cx.symbol_for(instance),
                    kind: RelocKind::Abs64,
                    addend: 0,
                });
                Ok(output)
            }
            Rvalue::Cast(CastKind::ClosureFnPointer, input, _) => {
                let source = self.operand_ty(input);
                if !matches!(source.kind(), TyKind::Closure(..))
                    || !matches!(ty.kind(), TyKind::FnPtr(_))
                    || !self.operand(input)?.bytes.is_empty()
                {
                    return Err("constant function pointer requires a captureless closure".into());
                }
                let instance = Instance {
                    kind: InstanceKind::ClosureFnPointerShim,
                    args: Args::from_tys(&[source, ty]),
                };
                self.cx.request(instance);
                let mut output = self.cx.empty_image(ty)?;
                output.relocs.push(Reloc {
                    offset: 0,
                    symbol: self.cx.symbol_for(instance),
                    kind: RelocKind::Abs64,
                    addend: 0,
                });
                Ok(output)
            }
            Rvalue::Cast(CastKind::Unsize, input, _) => {
                self.cx
                    .unsize_image(self.operand(input)?, self.operand_ty(input), ty)
            }

            Rvalue::Cast(CastKind::PtrToPtr, input, _) => {
                self.operand(input)?.field(0, self.cx.empty_image(ty)?)
            }
            Rvalue::Cast(CastKind::Transmute, input, _) => {
                let mut value = self.operand(input)?;
                let output = self.cx.empty_image(ty)?;
                if value.bytes.len() != output.bytes.len() {
                    return Err("constant cast size mismatch".into());
                }
                value.align = output.align;
                Ok(value)
            }
            Rvalue::Repeat(input, count) => {
                let input = self.operand(input)?;
                let count = self.cx.eval_const(count.subst(self.args))?;
                let mut out = self.cx.empty_image(ty)?;
                if input.bytes.is_empty() {
                    return Ok(out);
                }
                for i in 0..count {
                    self.step()?;
                    out.write(i as u64 * input.bytes.len() as u64, &input)?;
                }
                Ok(out)
            }
            Rvalue::Aggregate(kind, inputs) => {
                let mut out = self.cx.empty_image(ty)?;
                let full_layout = self
                    .cx
                    .lcx
                    .layout_of(ty)
                    .map_err(|e| format!("constant aggregate: {e:?}"))?;
                let (layout, union) = match kind {
                    AggregateKind::Adt(_, variant, _, field) => {
                        (self.cx.lcx.variant_layout(&full_layout, *variant), *field)
                    }
                    _ => (full_layout.clone(), None),
                };
                if !matches!(
                    kind,
                    AggregateKind::Array(_)
                        | AggregateKind::Tuple
                        | AggregateKind::Adt(..)
                        | AggregateKind::Closure(..)
                        | AggregateKind::Coroutine(..)
                ) {
                    return Err("unsupported constant aggregate".into());
                }
                for (i, input) in inputs.iter().enumerate() {
                    let value = self.operand(input)?;
                    out.write(
                        layout.field_offset(union.map_or(i, |field| field as usize)),
                        &value,
                    )?;
                }
                if let AggregateKind::Adt(def, variant, _, _) = kind
                    && self.cx.tcx.adt_def(*def).is_enum()
                {
                    self.cx
                        .write_enum_tag(*def, *variant, &full_layout, &mut out)?;
                }
                Ok(out)
            }
            Rvalue::Discriminant(place) => {
                let source_ty = self.place_ty(place);
                let bits = if matches!(source_ty.kind(), TyKind::Adt(..)) {
                    self.discriminant(&self.read_place(place)?, source_ty)?
                } else {
                    0
                };
                self.scalar(ty, bits)
            }
            Rvalue::Len(place) => {
                let len = match *self.place_ty(place).kind() {
                    TyKind::Array(_, len) => self.cx.eval_const(len)?,
                    slice @ TyKind::Slice(_) => {
                        let slice = Ty::new(slice);
                        let pointer = Ty::reference(slice, hir::Mutability::Not);
                        let metadata = self.address(place, pointer)?;
                        let metadata = metadata.field(8, self.cx.empty_image(Ty::USIZE)?)?;
                        metadata.bits().ok_or("constant metadata missing")?
                    }
                    _ => return Err("constant length requires an array or slice".into()),
                };
                self.scalar(ty, len)
            }
            Rvalue::SizeOf(input) | Rvalue::AlignOf(input) => {
                let layout = self
                    .cx
                    .lcx
                    .layout_of(self.ty(*input))
                    .map_err(|e| format!("constant layout: {e:?}"))?;
                self.scalar(
                    ty,
                    if matches!(rv, Rvalue::SizeOf(_)) {
                        layout.size
                    } else {
                        layout.align
                    } as u128,
                )
            }
            Rvalue::OffsetOf(container, steps) => {
                self.scalar(ty, self.cx.offset_of(*container, steps, self.args)? as u128)
            }
            Rvalue::Ref(_, place) | Rvalue::RawPtr(_, place) => self.address(place, ty),
            _ => Err(format!("unsupported constant MIR rvalue {rv:?}")),
        }
    }

    fn call(
        &mut self,
        def: DefId,
        args: Args,
        inputs: Vec<Image>,
        ty: Ty,
        span: urc_span::Span,
    ) -> Result<Image, String> {
        let (def, args) = match self.cx.resolve(def, args) {
            Some(Instance {
                kind: InstanceKind::Item(def),
                args,
            }) => (def, args),
            _ => (def, args),
        };
        let tcx = self.cx.tcx;
        let literal_panic = tcx.lang_item("panic") == Some(def);
        // What `panic!` calls before edition 2021. It takes anything, but not in constants.
        let old_panic = tcx.lang_item("begin_panic") == Some(def);
        if old_panic
            && let argument = self.ty(args.ty(0))
            && !matches!(*argument.kind(), TyKind::Ref(text, _) if text == Ty::STR)
        {
            let message = "argument to `panic!()` in a const context must have type `&str`";
            super::failure::is(self.caller.unwrap_or(span), message.into());
            return Err(message.into());
        }
        let literal_panic = literal_panic || old_panic;
        if literal_panic
            || tcx.lang_item("panic_fmt") == Some(def)
            || tcx.lang_item("panic_display") == Some(def)
        {
            // Evaluation stops here. Executing core's runtime panic handler
            // would reach non-const hooks and obscure the original failure.
            let span = self.caller.unwrap_or(span);
            let mut reason = format!("constant evaluation failed at {span:?}: program panics");
            if literal_panic
                && let Some(message) = inputs.first()
                && let Ok(text) = self.cx.deref_image(message, Ty::STR)
                && let Ok(message) = std::str::from_utf8(&text.bytes)
            {
                reason.push_str(": ");
                reason.push_str(message);
            }
            let message = reason
                .split_once("program panics")
                .map_or("", |(_, rest)| rest);
            let message = match message.strip_prefix(": ") {
                Some(message) => format!("evaluation panicked: {message}"),
                None => match inputs.first().and_then(|input| self.panic_text(input)) {
                    Some(message) => format!("evaluation panicked: {message}"),
                    None => "evaluation panicked".to_owned(),
                },
            };
            super::failure::is(span, message);
            return Err(reason);
        }

        let Some(
            item @ hir::Item {
                kind: hir::ItemKind::Fn(f),
                ..
            },
        ) = self.cx.tcx.hir.get_item(def)
        else {
            return Err("constant call without a function".into());
        };
        if !f.sig.is_const && !item.attrs.rustc_intrinsic {
            return Err(format!("non-const call to `{}`", self.cx.tcx.def_path(def)));
        }
        if item.attrs.rustc_intrinsic
            && !urc_mir::mono::uses_intrinsic_fallback(self.cx.tcx, def, item)
        {
            let name = self.cx.tcx.hir.name(def);
            if let Some(value) = self.memory_intrinsic(name.as_str(), args, &inputs, ty)? {
                return Ok(value);
            }
            match name.as_str() {
                "assume" if inputs.len() == 1 => {
                    if inputs[0].bits() != Some(1) {
                        return Err("constant evaluation violated an intrinsic assumption".into());
                    }
                    return self.cx.empty_image(ty);
                }
                "disjoint_bitor" if inputs.len() == 2 => {
                    let a = inputs[0]
                        .bits()
                        .ok_or("non-scalar disjoint_bitor operand")?;
                    let b = inputs[1]
                        .bits()
                        .ok_or("non-scalar disjoint_bitor operand")?;
                    if a & b != 0 {
                        return Err(
                            "disjoint_bitor operands overlap during constant evaluation".into()
                        );
                    }
                    return self.scalar(ty, a | b);
                }
                "caller_location" if inputs.is_empty() => {
                    return self.cx.caller_location_image(self.caller.unwrap_or(span));
                }
                "assert_inhabited" if inputs.is_empty() => {
                    let layout = self
                        .cx
                        .lcx
                        .layout_of(args.ty(0))
                        .map_err(|e| format!("constant validity layout: {e:?}"))?;
                    if matches!(layout.abi, urc_mir::layout::Abi::Uninhabited) {
                        return Err("constant requires an inhabited type".into());
                    }
                    return self.cx.empty_image(ty);
                }
                "assert_zero_valid" if inputs.is_empty() => {
                    if !self.cx.zero_valid(args.ty(0))? {
                        return Err("constant requires a zero-valid type".into());
                    }
                    return self.cx.empty_image(ty);
                }
                "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "unchecked_add"
                | "unchecked_sub" | "unchecked_mul" | "unchecked_div" | "unchecked_rem"
                | "exact_div" | "unchecked_shl" | "unchecked_shr" | "add_with_overflow"
                | "sub_with_overflow" | "mul_with_overflow" | "saturating_add"
                | "saturating_sub"
                    if inputs.len() == 2 =>
                {
                    let name = self.cx.tcx.hir.name(def).as_str();
                    let input_ty = args.ty(0);
                    if !input_ty.is_integral() {
                        return Err("constant integer intrinsic on a non-integer".into());
                    }
                    let a = inputs[0]
                        .bits()
                        .ok_or("non-scalar constant integer intrinsic")?;
                    let b = inputs[1]
                        .bits()
                        .ok_or("non-scalar constant integer intrinsic")?;
                    let op = match name {
                        "wrapping_add" | "unchecked_add" | "add_with_overflow"
                        | "saturating_add" => BinOp::Add,
                        "wrapping_sub" | "unchecked_sub" | "sub_with_overflow"
                        | "saturating_sub" => BinOp::Sub,
                        "wrapping_mul" | "unchecked_mul" | "mul_with_overflow" => BinOp::Mul,
                        "unchecked_div" | "exact_div" => BinOp::Div,
                        "unchecked_rem" => BinOp::Rem,
                        "unchecked_shl" => BinOp::Shl,
                        _ => BinOp::Shr,
                    };
                    let (mut bits, overflow) = self.binary_bits(op, input_ty, a, b)?;
                    if name.ends_with("_with_overflow") {
                        let mut output = self.cx.empty_image(ty)?;
                        let layout = self
                            .cx
                            .lcx
                            .layout_of(ty)
                            .map_err(|e| format!("constant overflow tuple: {e:?}"))?;
                        output.write(layout.field_offset(0), &self.scalar(input_ty, bits)?)?;
                        output.write(
                            layout.field_offset(1),
                            &self.scalar(Ty::BOOL, overflow as u128)?,
                        )?;
                        return Ok(output);
                    }
                    if name.starts_with("saturating_") && overflow {
                        let width =
                            urc_ty::consteval::int_bits(input_ty, self.cx.tcx.pointer_width);
                        let mask = u128::MAX >> (128 - width);
                        bits = if input_ty.is_signed() {
                            let min = 1u128 << (width - 1);
                            if a & min != 0 { min } else { min - 1 }
                        } else if op == BinOp::Sub {
                            0
                        } else {
                            mask
                        };
                    } else if !name.starts_with("wrapping_") && overflow {
                        return Err("constant unchecked arithmetic overflow".into());
                    }
                    if name == "exact_div" && self.binary_bits(BinOp::Rem, input_ty, a, b)?.0 != 0 {
                        return Err("constant exact division has a remainder".into());
                    }
                    return self.scalar(ty, bits);
                }
                "ctlz" | "ctlz_nonzero" | "cttz" | "cttz_nonzero" | "ctpop"
                    if inputs.len() == 1 =>
                {
                    let name = self.cx.tcx.hir.name(def).as_str();
                    let input_ty = args.ty(0);
                    if !input_ty.is_integral() {
                        return Err("constant bit count requires an integer".into());
                    }
                    let bits = inputs[0].bits().ok_or("non-scalar constant bit count")?;
                    if bits == 0 && name.ends_with("_nonzero") {
                        return Err("constant nonzero bit count on zero".into());
                    }
                    let width = urc_ty::consteval::int_bits(input_ty, self.cx.tcx.pointer_width);
                    let count = match name {
                        "ctpop" => bits.count_ones(),
                        "ctlz" | "ctlz_nonzero" => bits.leading_zeros() - (128 - width),
                        _ => bits.trailing_zeros().min(width),
                    };
                    return self.scalar(ty, count as u128);
                }
                "offset" | "arith_offset" if inputs.len() == 2 => {
                    let wrapping = self.cx.tcx.hir.name(def).as_str() == "arith_offset";
                    let (pointee, count_ty) = if wrapping {
                        (args.ty(0), Ty::ISIZE)
                    } else {
                        (
                            args.ty(0)
                                .builtin_deref(true)
                                .ok_or("constant offset on a non-pointer")?
                                .0,
                            args.ty(1),
                        )
                    };
                    let bits = inputs[1]
                        .bits()
                        .ok_or("non-scalar constant pointer offset")?;
                    let count = if count_ty.is_signed() {
                        urc_ty::consteval::sext(bits, count_ty, self.cx.tcx.pointer_width)
                    } else {
                        i128::try_from(bits).map_err(|_| "constant pointer offset overflow")?
                    };
                    return self.pointer_offset(inputs[0].clone(), pointee, count, wrapping);
                }
                "write_bytes" if inputs.len() == 3 => {
                    let element = self
                        .cx
                        .lcx
                        .layout_of(args.ty(0))
                        .map_err(|e| format!("constant byte-write layout: {e:?}"))?;
                    let count = inputs[2]
                        .bits()
                        .ok_or("non-scalar constant byte-write count")?;
                    let size = count
                        .checked_mul(element.size as u128)
                        .and_then(|size| usize::try_from(size).ok())
                        .ok_or("constant byte-write size overflow")?;
                    let byte = inputs[1]
                        .bits()
                        .ok_or("non-scalar constant byte-write value")?
                        as u8;
                    if size == 0 {
                        let aligned = if let Some(pointer) =
                            inputs[0].relocs.iter().find(|r| r.offset == 0)
                        {
                            let image = self.cx.allocation_image(pointer.symbol)?;
                            image.align >= element.align
                                && pointer.addend.rem_euclid(element.align as i64) == 0
                        } else {
                            inputs[0].bits().is_some_and(|address| {
                                address != 0 && address % element.align as u128 == 0
                            })
                        };
                        if !aligned {
                            return Err(
                                "constant byte write requires a non-null aligned pointer".into()
                            );
                        }
                        return self.cx.empty_image(ty);
                    }
                    let pointer = inputs[0]
                        .relocs
                        .iter()
                        .find(|r| r.offset == 0)
                        .ok_or("constant byte write without a symbolic pointer")?;
                    let start = usize::try_from(pointer.addend)
                        .map_err(|_| "negative constant byte-write offset")?;
                    let end = start
                        .checked_add(size)
                        .ok_or("constant byte-write range overflow")?;
                    let mut pool = self.cx.constants.lock().unwrap();
                    if !pool.mutable_locals.contains(&pointer.symbol) {
                        return Err(
                            "constant byte write requires a mutable local allocation".into()
                        );
                    }
                    let index = *pool
                        .allocation_indices
                        .get(&pointer.symbol)
                        .ok_or("constant byte write outside known storage")?;
                    let image = Arc::make_mut(&mut pool.entries[index].1);
                    if image.align < element.align || start as u64 % element.align != 0 {
                        return Err("misaligned constant byte write".into());
                    }
                    image
                        .bytes
                        .get_mut(start..end)
                        .ok_or("constant byte write outside allocation")?
                        .fill(byte);
                    image
                        .relocs
                        .retain(|r| r.offset + 8 <= start as u64 || r.offset >= end as u64);
                    drop(pool);
                    return self.cx.empty_image(ty);
                }
                "needs_drop" if inputs.is_empty() => {
                    return self.scalar(ty, self.cx.needs_drop(args.ty(0)) as u128);
                }
                "type_name" if inputs.is_empty() => {
                    return self.cx.type_name_image(args.ty(0));
                }
                "fabs" if inputs.len() == 1 => {
                    let bits = inputs[0]
                        .bits()
                        .ok_or("non-scalar constant absolute value")?;
                    let mask = match ty {
                        Ty::F32 => 0x7fffffff,
                        Ty::F64 => 0x7fffffffffffffff,
                        _ => {
                            return Err("unsupported constant floating-point absolute value".into());
                        }
                    };
                    return self.scalar(ty, bits & mask);
                }
                name @ ("floor"
                | "floorf32"
                | "floorf64"
                | "ceil"
                | "ceilf32"
                | "ceilf64"
                | "round"
                | "roundf32"
                | "roundf64"
                | "trunc"
                | "truncf32"
                | "truncf64"
                | "round_ties_even"
                | "round_ties_even_f32"
                | "round_ties_even_f64")
                    if inputs.len() == 1 =>
                {
                    let bits = inputs[0]
                        .bits()
                        .ok_or("non-scalar constant rounding operand")?;
                    macro_rules! round_bits {
                        ($float:ty) => {{
                            let value = <$float>::from_bits(bits as _);
                            let rounded = match name {
                                "floor" | "floorf32" | "floorf64" => value.floor(),
                                "ceil" | "ceilf32" | "ceilf64" => value.ceil(),
                                "round" | "roundf32" | "roundf64" => value.round(),
                                "trunc" | "truncf32" | "truncf64" => value.trunc(),
                                "round_ties_even"
                                | "round_ties_even_f32"
                                | "round_ties_even_f64" => value.round_ties_even(),
                                _ => unreachable!("checked rounding intrinsic"),
                            };
                            rounded.to_bits() as u128
                        }};
                    }
                    let rounded = match ty {
                        Ty::F32 => round_bits!(f32),
                        Ty::F64 => round_bits!(f64),
                        _ => return Err("unsupported constant rounding operand type".into()),
                    };
                    return self.scalar(ty, rounded);
                }
                "copysignf32" | "copysignf64" if inputs.len() == 2 => {
                    let magnitude = inputs[0].bits().ok_or("non-scalar constant magnitude")?;
                    let sign = inputs[1].bits().ok_or("non-scalar constant sign")?;
                    let mask = match ty {
                        Ty::F32 => 1 << 31,
                        Ty::F64 => 1 << 63,
                        _ => return Err("unsupported constant copysign operand type".into()),
                    };
                    return self.scalar(ty, (magnitude & !mask) | (sign & mask));
                }
                "rotate_left" | "rotate_right" if inputs.len() == 2 => {
                    let bytes = inputs[0].bytes.len();
                    if !ty.is_integral() || !matches!(bytes, 1 | 2 | 4 | 8 | 16) {
                        return Err("constant rotation requires an 8–128 bit integer".into());
                    }
                    let value = inputs[0].bits().ok_or("non-scalar constant rotation")?;
                    let width = (bytes * 8) as u32;
                    let mut count = inputs[1]
                        .bits()
                        .ok_or("non-scalar constant rotation count")?
                        as u32
                        % width;
                    if self.cx.tcx.hir.name(def).as_str() == "rotate_left" {
                        count = count.wrapping_neg() % width;
                    }
                    let mask = u128::MAX >> (128 - width);
                    let result = if count == 0 {
                        value
                    } else {
                        (value >> count) | (value << (width - count))
                    };
                    return self.scalar(ty, result & mask);
                }
                "bswap" | "bitreverse" if inputs.len() == 1 => {
                    if !ty.is_integral() || !matches!(inputs[0].bytes.len(), 1 | 2 | 4 | 8 | 16) {
                        return Err("constant bit reversal requires an 8–128 bit integer".into());
                    }
                    let mut output = inputs[0].clone();
                    output.bytes.reverse();
                    if self.cx.tcx.hir.name(def).as_str() == "bitreverse" {
                        for byte in &mut output.bytes {
                            *byte = byte.reverse_bits();
                        }
                    }
                    return Ok(output);
                }
                "minimum_number_nsz_f32"
                | "minimum_number_nsz_f64"
                | "maximum_number_nsz_f32"
                | "maximum_number_nsz_f64"
                    if inputs.len() == 2 =>
                {
                    let a = inputs[0]
                        .bits()
                        .ok_or("non-scalar constant float minimum/maximum")?;
                    let b = inputs[1]
                        .bits()
                        .ok_or("non-scalar constant float minimum/maximum")?;
                    let maximum = self.cx.tcx.hir.name(def).as_str().starts_with("maximum");
                    let right = if ty == Ty::F32 {
                        let a = f32::from_bits(a as u32);
                        let b = f32::from_bits(b as u32);
                        a.is_nan() || if maximum { b >= a } else { b <= a }
                    } else if ty == Ty::F64 {
                        let a = f64::from_bits(a as u64);
                        let b = f64::from_bits(b as u64);
                        a.is_nan() || if maximum { b >= a } else { b <= a }
                    } else {
                        return Err("unsupported constant float minimum/maximum type".into());
                    };
                    return self.scalar(ty, if right { b } else { a });
                }
                "ptr_metadata" if inputs.len() == 1 => {
                    return self.scalar(
                        ty,
                        if inputs[0].bytes.len() == 16 {
                            u64::from_le_bytes(inputs[0].bytes[8..16].try_into().unwrap()) as u128
                        } else {
                            0
                        },
                    );
                }
                "const_eval_select" if inputs.len() == 3 => {
                    let tuple_ty = args.ty(0);
                    let TyKind::Tuple(fields) = *tuple_ty.kind() else {
                        return Err("constant selection requires a tuple".into());
                    };
                    let TyKind::FnDef(callee, callee_args) = *args.ty(1).kind() else {
                        return Err("constant selection requires a function item".into());
                    };
                    let layout = self
                        .cx
                        .lcx
                        .layout_of(tuple_ty)
                        .map_err(|e| format!("constant selection tuple: {e:?}"))?;
                    let parameters = fields
                        .as_slice()
                        .iter()
                        .enumerate()
                        .map(|(i, &ty)| {
                            inputs[0].field(layout.field_offset(i), self.cx.empty_image(ty)?)
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    return self.call(callee, callee_args, parameters, ty, span);
                }
                "type_id" if inputs.is_empty() => {
                    return self.scalar(ty, self.cx.type_id(args.ty(0))?);
                }
                "aggregate_raw_ptr" if inputs.len() == 2 => {
                    let mut output = self.cx.empty_image(ty)?;
                    if inputs[0].bytes.len() != 8
                        || !matches!(output.bytes.len(), 8 | 16)
                        || inputs[1].bytes.len() != output.bytes.len() - 8
                    {
                        return Err("constant raw pointer metadata size mismatch".into());
                    }
                    output.write(0, &inputs[0])?;
                    output.write(8, &inputs[1])?;
                    return Ok(output);
                }
                "type_id_eq" if inputs.len() == 2 => {
                    let left = inputs[0].bits().ok_or("non-scalar TypeId constant")?;
                    let right = inputs[1].bits().ok_or("non-scalar TypeId constant")?;
                    return self.scalar(ty, (left == right) as u128);
                }
                "transmute" | "transmute_unchecked" if inputs.len() == 1 => {
                    let mut value = inputs.into_iter().next().unwrap();
                    let output = self.cx.empty_image(ty)?;
                    if value.bytes.len() != output.bytes.len() {
                        return Err("constant transmute size mismatch".into());
                    }
                    value.align = output.align;
                    return Ok(value);
                }
                // What its fallback body computes.
                _ if f.body.is_some() && f.sig.is_const => {}
                _ => {
                    return Err(format!(
                        "unsupported constant intrinsic `{}`",
                        self.cx.tcx.def_path(def)
                    ));
                }
            }
        }
        let body = f.body.ok_or("constant function has no body")?;
        let mir = self.cx.mcx.mir(urc_mir::mono::MirKey::Body(body));
        Frame::run(
            self.cx,
            &mir,
            args,
            inputs,
            self.fuel,
            self.depth + 1,
            self.cx
                .tracked_definition(Instance::item(def, args))
                .map(|_| self.caller.unwrap_or(span)),
        )
    }
}

/// A number as messages write it: `5_u8`, or `u8::MAX`.
fn number(bits: u128, ty: Ty, pointer_width: u32) -> String {
    let width: u32 = match *ty.kind() {
        TyKind::Int(hir::IntTy::Isize) | TyKind::Uint(hir::UintTy::Usize) => pointer_width,
        TyKind::Int(_) | TyKind::Uint(_) => {
            let name = ty.to_string();
            name[1..].parse().unwrap_or(128)
        }
        _ => return bits.to_string(),
    };
    let unused = 128 - width;
    if ty.is_signed() {
        let value = ((bits << unused) as i128) >> unused;
        let most = i128::MAX >> unused;
        match value {
            _ if value == most => format!("{ty}::MAX"),
            _ if value == -most - 1 => format!("{ty}::MIN"),
            _ => format!("{value}_{ty}"),
        }
    } else if bits == u128::MAX >> unused {
        format!("{ty}::MAX")
    } else {
        format!("{bits}_{ty}")
    }
}
