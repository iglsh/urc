//! Native constant allocations. Pointer bytes stay symbolic until object emission;
//! never encode compiler-process addresses or merge allocations by bytes alone.
use super::*;
use hir::{BodyId, ExprId, ExprKind, LocalId, PatKind, QPath, Res};
use std::sync::Arc;
pub(crate) mod failure;
mod interpreter;
mod known;
mod validity;

pub(crate) use known::{Exchange, KnownConstants};

/// IEEE arithmetic shared by promoted HIR allocations and MIR const execution.
fn float_binary_bits(op: urc_mir::mir::BinOp, ty: Ty, a: u128, b: u128) -> Result<u128, String> {
    use urc_mir::mir::BinOp;
    let op = match op {
        BinOp::Add => hir::BinOpKind::Add,
        BinOp::Sub => hir::BinOpKind::Sub,
        BinOp::Mul => hir::BinOpKind::Mul,
        BinOp::Div => hir::BinOpKind::Div,
        BinOp::Rem => hir::BinOpKind::Rem,
        BinOp::Eq => hir::BinOpKind::Eq,
        BinOp::Ne => hir::BinOpKind::Ne,
        BinOp::Lt => hir::BinOpKind::Lt,
        BinOp::Le => hir::BinOpKind::Le,
        BinOp::Gt => hir::BinOpKind::Gt,
        BinOp::Ge => hir::BinOpKind::Ge,
        _ => return Err("unsupported constant floating-point operation".into()),
    };
    urc_ty::consteval::eval_float_binary(op, ty, a, b)
        .ok_or_else(|| "unsupported constant floating-point type".into())
}
thread_local! { static STATIC_READS: std::cell::RefCell<Vec<DefId>> = const { std::cell::RefCell::new(Vec::new()) }; }

#[derive(Clone)]
pub(crate) struct Image {
    pub bytes: Vec<u8>,
    pub align: u64,
    pub relocs: Vec<Reloc>,
}

impl Image {
    /// Emits the initial value of a thread-local.
    pub(crate) fn emit_thread_local(
        self,
        name: Name,
        obj: &mut Object,
        defined: &mut FxHashSet<Name>,
        apple: bool,
    ) {
        obj.thread_align = obj.thread_align.max(self.align);
        let offset = (obj.thread_data.len() as u64).next_multiple_of(self.align.max(1));
        obj.thread_data.resize(offset as usize, 0);
        let size = self.bytes.len() as u64;
        obj.thread_data.extend(self.bytes);
        if size == 0 {
            obj.thread_data.push(0);
        }
        for mut reloc in self.relocs {
            reloc.offset += offset;
            obj.relocs.push((Section::ThreadData, reloc));
        }
        let mut symbol = |name: Name, section, offset, size| {
            defined.insert(name);
            obj.symbols.push(Symbol {
                name,
                section,
                offset,
                size,
                global: false,
                kind: SymKind::ThreadLocal,
            });
        };
        if !apple {
            return symbol(name, Section::ThreadData, offset, size);
        }
        // Code reaches it through a descriptor: a function that finds this thread's copy,
        // that function's key, and what the copy starts as.
        let initial = Name::from(format!("{name}$tlv$init"));
        symbol(initial, Section::ThreadData, offset, size);
        let descriptor = obj.thread_vars.len() as u64;
        symbol(name, Section::ThreadVars, descriptor, 24);
        obj.thread_vars.extend([0; 24]);
        for (offset, symbol) in [(0, "_tlv_bootstrap".into()), (16, initial)] {
            obj.relocs.push((
                Section::ThreadVars,
                Reloc {
                    offset: descriptor + offset,
                    symbol,
                    kind: RelocKind::Abs64,
                    addend: 0,
                },
            ));
        }
    }

    pub(crate) fn emit(self, name: Name, obj: &mut Object, defined: &mut FxHashSet<Name>) {
        obj.data_align = obj.data_align.max(self.align);
        let offset = (obj.data.len() as u64).next_multiple_of(self.align.max(1));
        obj.data.resize(offset as usize, 0);
        let size = self.bytes.len() as u64;
        obj.data.extend(self.bytes);
        // Even an empty promoted allocation must have a non-null address.
        if size == 0 {
            obj.data.push(0);
        }
        for mut reloc in self.relocs {
            reloc.offset += offset;
            obj.relocs.push((Section::Data, reloc));
        }
        defined.insert(name);
        obj.symbols.push(Symbol {
            name,
            section: Section::Data,
            offset,
            size,
            global: false,
            kind: SymKind::Object,
        });
    }

    pub(crate) fn bits(&self) -> Option<u128> {
        if !self.relocs.is_empty() || self.bytes.len() > 16 {
            return None;
        }
        let mut bits = [0; 16];
        bits[..self.bytes.len()].copy_from_slice(&self.bytes);
        Some(u128::from_le_bytes(bits))
    }

    fn write(&mut self, offset: u64, value: &Self) -> Result<(), String> {
        let start = usize::try_from(offset).map_err(|_| "constant offset overflow")?;
        let end = start
            .checked_add(value.bytes.len())
            .ok_or("constant size overflow")?;
        self.bytes
            .get_mut(start..end)
            .ok_or("constant field outside allocation")?
            .copy_from_slice(&value.bytes);
        if value.bytes.is_empty() {
            return Ok(());
        }
        self.relocs
            .retain(|r| r.offset + 8 <= offset || r.offset >= end as u64);
        for mut reloc in value.relocs.clone() {
            reloc.offset += offset;
            self.relocs.push(reloc);
        }
        Ok(())
    }

    fn field(&self, offset: u64, mut value: Self) -> Result<Self, String> {
        let end = offset
            .checked_add(value.bytes.len() as u64)
            .ok_or("constant size overflow")?;
        value.bytes.copy_from_slice(
            self.bytes
                .get(offset as usize..end as usize)
                .ok_or("constant projection outside allocation")?,
        );
        if value.bytes.is_empty() {
            return Ok(value);
        }
        for reloc in &self.relocs {
            if reloc.offset >= offset && reloc.offset + 8 <= end {
                let mut reloc = reloc.clone();
                reloc.offset -= offset;
                value.relocs.push(reloc);
            } else if reloc.offset < end && reloc.offset + 8 > offset {
                return Err("constant projection splits a pointer".into());
            }
        }
        Ok(value)
    }
}

#[derive(Default)]
pub(crate) struct Pool {
    pub entries: Vec<(Name, Arc<Image>)>,
    allocation_indices: FxHashMap<Name, usize>,
    mutable_locals: urc_span::FxHashSet<Name>,
    values: FxHashMap<(DefId, Args, Ty), Image>,
    /// Those without a value, and why.
    failed: FxHashMap<(DefId, Args, Ty), (String, Option<(urc_span::Span, String)>)>,
    symbols: FxHashMap<(DefId, Args, Ty), Name>,
    expressions: FxHashMap<(BodyId, ExprId, Args, Ty), Image>,
    static_values: FxHashMap<DefId, Arc<Image>>,
    prebuilt_statics: FxHashMap<Name, Arc<Image>>,
    type_names: FxHashMap<Ty, Image>,
}

impl Pool {
    pub(crate) fn index_of(&self, symbol: Name) -> Option<usize> {
        self.allocation_indices.get(&symbol).copied()
    }
}

type Locals = FxHashMap<LocalId, (Ty, Image)>;

/// How many constants can need one another.
const MOST_CONSTANTS: usize = 256;
/// More than there is on any machine.
const MOST_BYTES: u64 = 1 << 40;
const TOO_LARGE: &str = "tried to allocate more memory than available to compiler";

thread_local! {
    static ACTIVE_CONSTS: std::cell::RefCell<Vec<(DefId, Args, Ty)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// A constant that's being evaluated on this thread.
struct ActiveConst;

impl ActiveConst {
    fn enter(of: (DefId, Args, Ty)) -> Option<ActiveConst> {
        ACTIVE_CONSTS.with_borrow_mut(|active| {
            if active.contains(&of) || active.len() > MOST_CONSTANTS {
                return None;
            }
            active.push(of);
            Some(ActiveConst)
        })
    }
}

impl Drop for ActiveConst {
    fn drop(&mut self) {
        ACTIVE_CONSTS.with_borrow_mut(|active| active.pop());
    }
}

impl CodegenCx<'_, '_> {
    fn float_cast_image(&self, value: Image, source: Ty, target: Ty) -> Result<Image, String> {
        let bits = value.bits().ok_or("non-scalar constant numeric cast")?;
        let result =
            urc_ty::consteval::cast_float_bits(bits, source, target, self.tcx.pointer_width)
                .ok_or("unsupported constant floating-point cast")?;
        let mut output = self.empty_image(target)?;
        let size = output.bytes.len();
        output.bytes.copy_from_slice(&result.to_le_bytes()[..size]);
        Ok(output)
    }
    pub(crate) fn caller_location_image(&self, mut span: urc_span::Span) -> Result<Image, String> {
        // Follow expansions to their invocation, including synthetic proc-macro files.
        for _ in 0..64 {
            let outer = span.ctxt.outer_expn();
            let origin = if outer != urc_span::hygiene::ExpnId::ROOT {
                Some(outer.data().call_site)
            } else {
                urc_span::source_map()
                    .file_of(span.lo)
                    .and_then(|file| file.expansion_origin.get().copied())
            };
            match origin {
                Some(origin) if !origin.is_dummy() && origin != span => span = origin,
                _ => break,
            }
        }
        let location = (!span.is_dummy())
            .then(|| urc_span::source_map().lookup(span.lo))
            .flatten();
        let (file, line, col) = location.as_ref().map_or(("", 0, 0), |loc| {
            (loc.file.name.as_str(), loc.line as u32, loc.col as u32)
        });
        let mut filename = file.as_bytes().to_vec();
        filename.push(0);
        let filename = self.intern_const_image(Image {
            bytes: filename,
            align: 1,
            relocs: Vec::new(),
        });
        let def = self
            .tcx
            .lang_item("panic_location")
            .ok_or("missing panic_location lang item")?;
        let location_ty = self.tcx.type_of(def);
        let layout = self
            .lcx
            .layout_of(location_ty)
            .map_err(|e| format!("panic location layout: {e:?}"))?;
        let mut image = self.empty_image(location_ty)?;
        let name = layout.field_offset(0) as usize;
        let line_offset = layout.field_offset(1) as usize;
        let col_offset = layout.field_offset(2) as usize;
        if !matches!(&layout.fields, urc_mir::layout::FieldsShape::Arbitrary { offsets } if offsets.len() >= 3)
            || name + 16 > image.bytes.len()
            || line_offset + 4 > image.bytes.len()
            || col_offset + 4 > image.bytes.len()
        {
            return Err("unsupported panic location layout".into());
        }
        image.relocs.push(Reloc {
            offset: name as u64,
            symbol: filename,
            kind: RelocKind::Abs64,
            addend: 0,
        });
        image.bytes[name + 8..name + 16].copy_from_slice(&(file.len() as u64).to_le_bytes());
        image.bytes[line_offset..line_offset + 4].copy_from_slice(&line.to_le_bytes());
        image.bytes[col_offset..col_offset + 4].copy_from_slice(&col.to_le_bytes());
        let symbol = self.intern_const_image(image);
        let mut pointer = self.empty_image(Ty::reference(location_ty, hir::Mutability::Not))?;
        pointer.relocs.push(Reloc {
            offset: 0,
            symbol,
            kind: RelocKind::Abs64,
            addend: 0,
        });
        Ok(pointer)
    }

    pub(crate) fn type_name_image(&self, ty: Ty) -> Result<Image, String> {
        if let Some(value) = self.constants.lock().unwrap().type_names.get(&ty).cloned() {
            return Ok(value);
        }
        let bytes = urc_ty::print::type_name(self.tcx, ty).into_bytes();
        let len = bytes.len() as u64;
        let symbol = self.intern_const_image(Image {
            bytes,
            align: 1,
            relocs: Vec::new(),
        });
        let mut value = self.empty_image(Ty::reference(Ty::STR, hir::Mutability::Not))?;
        value.relocs.push(Reloc {
            offset: 0,
            symbol,
            kind: RelocKind::Abs64,
            addend: 0,
        });
        value.bytes[8..16].copy_from_slice(&len.to_le_bytes());
        self.constants
            .lock()
            .unwrap()
            .type_names
            .insert(ty, value.clone());
        Ok(value)
    }

    fn empty_image(&self, ty: Ty) -> Result<Image, String> {
        let layout = self
            .lcx
            .layout_of(ty)
            .map_err(|e| format!("constant layout: {e:?}"))?;
        if layout.size > MOST_BYTES {
            return Err(TOO_LARGE.into());
        }
        Ok(Image {
            bytes: vec![0; layout.size as usize],
            align: layout.align,
            relocs: Vec::new(),
        })
    }

    /// Coercions in static initializers preserve symbolic data and vtable
    /// relocations, including transparent smart-pointer wrappers and DST tails.
    fn unsize_image(&self, value: Image, from: Ty, to: Ty) -> Result<Image, String> {
        if from == to {
            return Ok(value);
        }
        if let TyKind::Pat(base, _) = *from.kind() {
            return self.unsize_image(value, base, to);
        }
        if let TyKind::Pat(base, _) = *to.kind() {
            return self.unsize_image(value, from, base);
        }
        if let (TyKind::Adt(f, fa), TyKind::Adt(t, ta)) = (*from.kind(), *to.kind())
            && f == t
            && self.tcx.adt_def(f).is_struct()
        {
            let fl = self
                .lcx
                .layout_of(from)
                .map_err(|e| format!("constant unsizing: {e:?}"))?;
            let tl = self
                .lcx
                .layout_of(to)
                .map_err(|e| format!("constant unsizing: {e:?}"))?;
            let mut result = self.empty_image(to)?;
            for (i, field) in self
                .tcx
                .adt_def(f)
                .non_enum_variant()
                .fields
                .iter()
                .enumerate()
            {
                let source = urc_mir::normalize_erasing(self.tcx, field.ty.subst(fa));
                let target = urc_mir::normalize_erasing(self.tcx, field.ty.subst(ta));
                let part = value.field(fl.field_offset(i), self.empty_image(source)?)?;
                result.write(
                    tl.field_offset(i),
                    &self.unsize_image(part, source, target)?,
                )?;
            }
            return Ok(result);
        }
        let (mut source, mut target) = match (*from.kind(), *to.kind()) {
            (
                TyKind::Ref(f, _) | TyKind::RawPtr(f, _),
                TyKind::Ref(t, _) | TyKind::RawPtr(t, _),
            ) => (f, t),
            _ => {
                return Err(format!(
                    "unsupported constant unsizing from `{from}` to `{to}`"
                ));
            }
        };
        for _ in 0..64 {
            let (TyKind::Adt(f, fa), TyKind::Adt(t, ta)) = (*source.kind(), *target.kind()) else {
                break;
            };
            if f != t {
                break;
            }
            let adt = self.tcx.adt_def(f);
            if !adt.is_struct() {
                break;
            }
            let Some(field) = adt.non_enum_variant().fields.last() else {
                break;
            };
            source = urc_mir::normalize_erasing(self.tcx, field.ty.subst(fa));
            target = urc_mir::normalize_erasing(self.tcx, field.ty.subst(ta));
        }
        let mut result = self.empty_image(to)?;
        result.write(0, &value.field(0, self.empty_image(Ty::USIZE)?)?)?;
        let mut metadata = self.empty_image(Ty::USIZE)?;
        match (*source.kind(), *target.kind()) {
            (TyKind::Array(e, len), TyKind::Slice(t)) if e == t => {
                metadata
                    .bytes
                    .copy_from_slice(&(self.eval_const(len)? as u64).to_le_bytes());
            }
            (TyKind::Dynamic(src), TyKind::Dynamic(dst)) => {
                let principal = |p: urc_ty::PredList| {
                    p.as_slice()
                        .iter()
                        .filter(|p| !matches!(p, urc_ty::ExistentialPredicate::AutoTrait(_)))
                        .copied()
                        .collect::<Vec<_>>()
                };
                if principal(src) != principal(dst) {
                    return Err("constant trait-object upcasting isn't supported yet".into());
                }
                metadata = value.field(8, metadata)?;
            }
            (_, TyKind::Dynamic(object)) => {
                metadata.relocs.push(Reloc {
                    offset: 0,
                    symbol: self.vtable_symbol(source, object)?,
                    kind: RelocKind::Abs64,
                    addend: 0,
                });
            }
            _ => {
                return Err(format!(
                    "unsupported constant unsizing from `{from}` to `{to}`"
                ));
            }
        }
        result.write(8, &metadata)?;
        Ok(result)
    }

    pub(crate) fn intern_const_image(&self, value: Image) -> Name {
        let mut pool = self.constants.lock().unwrap();
        let name = Name::from(format!(".Lurc.const.{}", pool.entries.len()));
        let index = pool.entries.len();
        pool.allocation_indices.insert(name, index);
        pool.entries.push((name, Arc::new(value)));
        name
    }

    pub(crate) fn const_item_image(&self, def: DefId, args: Args, ty: Ty) -> Result<Image, String> {
        failure::forget();
        let result = self.item_image(def, args, ty, 0);
        if result.is_err() {
            self.note_failure(|| self.name_of_constant(def, args));
        }
        result
    }

    /// `S<2>::MAX`
    fn name_of_constant(&self, def: DefId, args: Args) -> String {
        let container = self.tcx.assoc_container(def);
        let name = self.tcx.hir.name(def);
        match container.filter(|&def| !self.tcx.is_trait(def)) {
            Some(imp) => format!("{}::{name}", self.tcx.type_of(imp).subst(args)),
            None if container.is_some() => format!("{}::{name}", args.ty(0)),
            None => name.to_string(),
        }
    }

    /// Keeps why the constant called `name()` can't be computed, if that's known.
    fn note_failure(&self, name: impl FnOnce() -> String) {
        if let Some((span, message)) = failure::take() {
            let failed = failure::Failed {
                span: crate::outermost(span),
                message,
                of: name(),
            };
            self.failures.lock().unwrap().push(failed);
        }
    }

    pub(crate) fn const_item_symbol(&self, def: DefId, args: Args, ty: Ty, value: Image) -> Name {
        let mut pool = self.constants.lock().unwrap();
        if let Some(name) = pool.symbols.get(&(def, args, ty)) {
            return *name;
        }
        let name = Name::from(format!(".Lurc.const.{}", pool.entries.len()));
        let index = pool.entries.len();
        pool.allocation_indices.insert(name, index);
        pool.entries.push((name, Arc::new(value)));
        pool.symbols.insert((def, args, ty), name);
        name
    }

    /// How many functions deep constants can call.
    fn deepest_call(&self) -> u32 {
        self.tcx.hir.recursion_limit.max(128)
    }

    fn item_image(&self, def: DefId, args: Args, ty: Ty, depth: u32) -> Result<Image, String> {
        if depth > self.deepest_call() {
            failure::is(
                self.tcx.hir.span(def),
                "queries overflow the depth limit!".into(),
            );
            return Err("constant evaluation recursion limit".into());
        }
        if let Some(value) = self
            .constants
            .lock()
            .unwrap()
            .values
            .get(&(def, args, ty))
            .cloned()
        {
            return Ok(value);
        }
        if let Some((error, why)) = (self.constants.lock().unwrap().failed).get(&(def, args, ty)) {
            if let Some((span, message)) = why {
                failure::is(*span, message.clone());
            }
            return Err(error.clone());
        }
        let result = self.compute_item_image(def, args, ty, depth);
        let mut constants = self.constants.lock().unwrap();
        match &result {
            Ok(value) => {
                (constants.values).insert((def, args, ty), value.clone());
            }
            Err(error) => {
                if error == TOO_LARGE {
                    failure::is(self.tcx.hir.span(def), error.clone());
                }
                let why = (error.clone(), failure::get());
                (constants.failed).insert((def, args, ty), why);
            }
        }
        result
    }

    fn compute_item_image(
        &self,
        def: DefId,
        args: Args,
        ty: Ty,
        depth: u32,
    ) -> Result<Image, String> {
        let _active = ActiveConst::enter((def, args, ty))
            .ok_or_else(|| format!("constant `{}` is defined by itself", self.tcx.def_path(def)))?;
        let mut value = self.empty_image(ty)?;
        // Preserve native scalar/intrinsic fast paths. Aggregates larger than
        // 128 bits must never be truncated to a scalar.
        if value.bytes.len() <= 16
            && let Ok(bits) = self.eval_const_item(def, args, ty)
        {
            let len = value.bytes.len();
            value.bytes.copy_from_slice(&bits.to_le_bytes()[..len]);
        } else {
            let Some(hir::Item {
                kind:
                    hir::ItemKind::Const {
                        body: Some(body), ..
                    },
                ..
            }) = self.tcx.hir.get_item(def)
            else {
                return Err(format!(
                    "constant `{}` has no initializer",
                    self.tcx.def_path(def)
                ));
            };
            let b = self.tcx.hir.body(*body);
            value = self
                .const_expr_image_at(*body, b.value, ty, args, depth + 1)
                .map_err(|e| match e.starts_with("constant `") {
                    true => e,
                    false => format!("constant `{}`: {e}", self.tcx.def_path(def)),
                })?;
        }
        Ok(value)
    }

    pub(crate) fn const_body_image(
        &self,
        body: BodyId,
        ty: Ty,
        args: Args,
    ) -> Result<Image, String> {
        let mut value = self.empty_image(ty)?;
        if value.bytes.len() <= 16
            && let Some(bits) = self.eval_const_body(body, ty, args).try_to_bits()
        {
            let len = value.bytes.len();
            value.bytes.copy_from_slice(&bits.to_le_bytes()[..len]);
            return Ok(value);
        }
        self.const_expr_image_at(body, self.tcx.hir.body(body).value, ty, args, 0)
    }

    pub(crate) fn const_expr_image(
        &self,
        body: BodyId,
        expr: ExprId,
        ty: Ty,
        args: Args,
    ) -> Result<Image, String> {
        failure::forget();
        let result = self.inline_expr_image_at(body, expr, ty, args, 0);
        if result.is_err() {
            self.note_failure(|| {
                let owner = self.tcx.def_path(self.tcx.hir.body(body).owner);
                let args = args.as_slice().iter().map(|arg| match arg {
                    urc_ty::GenericArg::Ty(ty) => ty.to_string(),
                    urc_ty::GenericArg::Const(c) => format!("{c:?}"),
                });
                match args.collect::<Vec<_>>() {
                    args if args.is_empty() => format!("{owner}::{{constant}}"),
                    args => format!("{owner}::<{}>::{{constant}}", args.join(", ")),
                }
            });
        }
        result
    }

    fn inline_expr_image_at(
        &self,
        body: BodyId,
        expr: ExprId,
        ty: Ty,
        args: Args,
        depth: u32,
    ) -> Result<Image, String> {
        if depth > self.deepest_call() {
            return Err("constant evaluation recursion limit".into());
        }
        let key = (body, expr, args, ty);
        if let Some(value) = self
            .constants
            .lock()
            .unwrap()
            .expressions
            .get(&key)
            .cloned()
        {
            return Ok(value);
        }
        if let Some(value) = self.known_constant(key) {
            return Ok(value);
        }
        let source = self.tcx.hir.body(body);
        let promoted_borrow = matches!(
            &source.expr(expr).kind,
            ExprKind::AddrOf(_, hir::Mutability::Not, _)
        ) || matches!(*ty.kind(), TyKind::Ref(pointee, hir::Mutability::Not)
            if self.mono_const_ty(self.tcx.typeck(body).expr_ty(expr), args) == pointee);
        let value = if promoted_borrow {
            // MIR represents a promoted borrow with this same constant
            // operand. Evaluate its symbolic allocation directly; interpreting
            // that operand as new MIR would recursively rebuild itself.
            self.image_expr(body, expr, ty, args, &Locals::default(), depth + 1)?
        } else {
            self.interpret_const_expr(body, expr, true, args, depth + 1)?
        };
        if value.bytes.len() != self.empty_image(ty)?.bytes.len() {
            return Err("constant expression size mismatch".into());
        }
        self.share_constant(key, &value);
        self.constants
            .lock()
            .unwrap()
            .expressions
            .insert(key, value.clone());
        Ok(value)
    }

    fn const_expr_image_at(
        &self,
        body: BodyId,
        expr: ExprId,
        ty: Ty,
        args: Args,
        depth: u32,
    ) -> Result<Image, String> {
        if depth > self.deepest_call() {
            return Err("constant evaluation recursion limit".into());
        }
        let key = (body, expr, args, ty);
        if let Some(value) = self
            .constants
            .lock()
            .unwrap()
            .expressions
            .get(&key)
            .cloned()
        {
            return Ok(value);
        }
        if let Some(value) = self.known_constant(key) {
            return Ok(value);
        }
        let value = self
            .image_expr(body, expr, ty, args, &Locals::default(), depth + 1)
            .or_else(|_| self.interpret_const_expr(body, expr, true, args, depth + 1))?;
        if value.bytes.len() != self.empty_image(ty)?.bytes.len() {
            return Err("constant expression size mismatch".into());
        }
        self.share_constant(key, &value);
        self.constants
            .lock()
            .unwrap()
            .expressions
            .insert(key, value.clone());
        Ok(value)
    }

    fn mono_const_ty(&self, ty: Ty, args: Args) -> Ty {
        urc_mir::monomorphize(self.tcx, args, ty)
    }

    fn deref_image(&self, pointer: &Image, ty: Ty) -> Result<Image, String> {
        let mut output = self.empty_image(ty)?;
        let Some((value, offset, size)) = self.pointee(pointer, ty)? else {
            return Ok(output);
        };
        output.bytes.resize(size as usize, 0);
        value.field(offset, output)
    }

    /// Where a pointer to `ty` leads: an allocation, and where in it and how large what it
    /// points to is. `None` if there's nothing to read: the pointer may dangle.
    fn pointee(&self, pointer: &Image, ty: Ty) -> Result<Option<(Arc<Image>, u64, u64)>, String> {
        let layout =
            |ty| (self.lcx.layout_of(ty)).map_err(|e| format!("constant dereference: {e:?}"));
        let element = match *ty.kind() {
            TyKind::Slice(element) => Some(layout(element)?.size),
            TyKind::Str => Some(1),
            _ => None,
        };
        let size = match element {
            Some(element) => {
                let count = pointer
                    .bytes
                    .get(8..16)
                    .ok_or("constant slice has no metadata")?;
                u64::from_le_bytes(count.try_into().unwrap())
                    .checked_mul(element)
                    .ok_or("constant slice size overflow")?
            }
            None => layout(ty)?.size,
        };
        if size == 0 {
            return Ok(None);
        }
        let reloc = pointer
            .relocs
            .iter()
            .find(|r| r.offset == 0)
            .ok_or("constant dereference without a symbolic pointer")?;
        let value = self.allocation_image(reloc.symbol)?;
        let offset = u64::try_from(reloc.addend).map_err(|_| "negative constant pointer offset")?;
        if offset
            .checked_add(size)
            .is_none_or(|end| end > value.bytes.len() as u64)
        {
            return Err("constant dereference outside allocation".into());
        }
        Ok(Some((value, offset, size)))
    }

    fn allocation_image(&self, symbol: Name) -> Result<Arc<Image>, String> {
        {
            let pool = self.constants.lock().unwrap();
            if let Some(&index) = pool.allocation_indices.get(&symbol) {
                return Ok(pool.entries[index].1.clone());
            }
            if let Some(image) = pool.prebuilt_statics.get(&symbol) {
                return Ok(image.clone());
            }
        }
        if let Some(image) = self.prebuilt.static_image(symbol) {
            let image = Arc::new(image.clone());
            let mut pool = self.constants.lock().unwrap();
            pool.prebuilt_statics.insert(symbol, image.clone());
            return Ok(image);
        }
        let def = (self.requested_statics.lock().unwrap())
            .named(symbol)
            .ok_or("constant dereference outside known storage")?;
        if let Some(value) = self
            .constants
            .lock()
            .unwrap()
            .static_values
            .get(&def)
            .cloned()
        {
            return Ok(value);
        }
        let Some(hir::Item {
            kind:
                hir::ItemKind::Static {
                    body: Some(body),
                    mutable: false,
                    foreign: false,
                    ..
                },
            ..
        }) = self.tcx.hir.get_item(def)
        else {
            return Err("constant read requires an immutable defined static".into());
        };
        let entered = STATIC_READS.with(|stack| {
            let mut stack = stack.borrow_mut();
            if stack.contains(&def) || stack.len() >= 64 {
                false
            } else {
                stack.push(def);
                true
            }
        });
        if !entered {
            return Err("cyclic constant static read".into());
        }
        let value = self.const_body_image(*body, self.tcx.type_of(def), Args::EMPTY);
        STATIC_READS.with(|stack| {
            stack.borrow_mut().pop();
        });
        let value = Arc::new(value?);
        self.constants
            .lock()
            .unwrap()
            .static_values
            .insert(def, value.clone());
        Ok(value)
    }

    fn bind_image(
        &self,
        body: BodyId,
        pat: hir::PatId,
        ty: Ty,
        value: Image,
        locals: &mut Locals,
    ) -> Result<(), String> {
        match self.tcx.hir.body(body).pat(pat).kind {
            PatKind::Wild => Ok(()),
            PatKind::Binding {
                mode: hir::BindingMode::Value { .. },
                local,
                sub: None,
            } => {
                locals.insert(local, (ty, value));
                Ok(())
            }
            _ => Err("unsupported constant binding pattern".into()),
        }
    }

    fn write_enum_tag(
        &self,
        def: DefId,
        variant: u32,
        layout: &urc_mir::layout::Layout,
        out: &mut Image,
    ) -> Result<(), String> {
        use urc_mir::layout::{TagEncoding, Variants};
        if let Variants::Multiple {
            tag,
            encoding,
            tag_offset,
            ..
        } = &layout.variants
        {
            let value = match encoding {
                TagEncoding::Direct => Some(
                    *self
                        .lcx
                        .discriminants(&self.tcx.adt_def(def))
                        .get(variant as usize)
                        .ok_or("invalid constant variant")? as u128,
                ),
                TagEncoding::Niche {
                    untagged,
                    variants_start,
                    niche_start,
                    ..
                } => {
                    if variant == *untagged {
                        None
                    } else {
                        Some(niche_start.wrapping_add((variant - *variants_start) as u128))
                    }
                }
            };
            if let Some(value) = value {
                let size = tag.prim.size(self.lcx.ptr);
                out.write(
                    *tag_offset,
                    &Image {
                        bytes: value.to_le_bytes()[..size as usize].to_vec(),
                        align: 1,
                        relocs: Vec::new(),
                    },
                )?;
            }
        }
        Ok(())
    }

    /// What a borrow of the place `expr` points into, and where: `&K[2]` and `&P.b` borrow a
    /// part of the whole constant, as in rustc, not a copy of that part.
    fn borrowed_allocation(
        &self,
        body: BodyId,
        mut expr: ExprId,
        args: Args,
    ) -> Result<(ExprId, u64), String> {
        let source = self.tcx.hir.body(body);
        let results = self.tcx.typeck(body);
        let mut offset = 0;
        loop {
            let base = match &source.expr(expr).kind {
                ExprKind::Field(base, _) | ExprKind::Index(base, ..) => *base,
                _ => return Ok((expr, offset)),
            };
            if (results.adjustments.get(&base)).is_some_and(|adjustments| !adjustments.is_empty())
                || results.overloaded.contains_key(&expr)
            {
                return Ok((expr, offset));
            }
            let base_ty = self.mono_const_ty(results.expr_ty(base), args);
            let part = match (&source.expr(expr).kind, *base_ty.kind()) {
                (ExprKind::Field(..), TyKind::Adt(..) | TyKind::Tuple(_)) => {
                    let layout = (self.lcx.layout_of(base_ty))
                        .map_err(|e| format!("constant field: {e:?}"))?;
                    (results.field_indices.get(&expr)).map(|&field| layout.field_offset(field))
                }
                (ExprKind::Index(_, index, _), TyKind::Array(element, len)) => {
                    let index = match &source.expr(*index).kind {
                        ExprKind::Lit(literal) => {
                            urc_ty::consteval::parse_int_lit(literal.symbol.as_str())
                        }
                        _ => None,
                    };
                    let stride = (self.lcx.layout_of(element))
                        .map_err(|e| format!("constant element: {e:?}"))?
                        .size;
                    (index.filter(|&index| len.try_to_bits().is_some_and(|len| index < len)))
                        .map(|index| index as u64 * stride)
                }
                _ => None,
            };
            let Some(part) = part else {
                return Ok((expr, offset));
            };
            offset += part;
            expr = base;
        }
    }

    fn image_expr(
        &self,
        body: BodyId,
        expr: ExprId,
        ty: Ty,
        args: Args,
        locals: &Locals,
        depth: u32,
    ) -> Result<Image, String> {
        if depth > self.deepest_call() {
            return Err("constant evaluation recursion limit".into());
        }
        let b = self.tcx.hir.body(body);
        let tr = self.tcx.typeck(body);
        let expr_ty = |e| self.mono_const_ty(tr.expr_ty(e), args);
        let mut out = self.empty_image(ty)?;

        // Apply an immutable receiver borrow inserted by type checking. The
        // allocation is evaluated data, never memory in the compiler process.
        if let TyKind::Ref(pointee, hir::Mutability::Not) = *ty.kind()
            && expr_ty(expr) == pointee
        {
            let value = self
                .image_expr(body, expr, pointee, args, locals, depth + 1)
                .or_else(|error| {
                    if locals.is_empty() {
                        self.interpret_const_expr(body, expr, false, args, depth + 1)
                    } else {
                        Err(error)
                    }
                })?;
            out.relocs.push(Reloc {
                offset: 0,
                symbol: self.intern_const_image(value),
                kind: RelocKind::Abs64,
                addend: 0,
            });
            return Ok(out);
        }

        if expr_ty(expr) != ty
            && tr.adjustments.get(&expr).is_some_and(|adjustments| {
                adjustments
                    .iter()
                    .any(|a| matches!(a.kind, urc_ty::typeck::Adjust::Unsize))
            })
        {
            // Re-enter with the unadjusted type to construct a thin pointer
            // first; then generate actual metadata rather than zero padding.
            let value = self.image_expr(body, expr, expr_ty(expr), args, locals, depth + 1)?;
            return self.unsize_image(value, expr_ty(expr), ty);
        }

        if let (TyKind::Ref(target, _), TyKind::Ref(source, _)) =
            (*ty.kind(), *expr_ty(expr).kind())
            && let (TyKind::Slice(element), TyKind::Array(source_element, len)) =
                (*target.kind(), *source.kind())
            && element == source_element
        {
            let mut value = self.image_expr(body, expr, expr_ty(expr), args, locals, depth + 1)?;
            value.bytes.resize(16, 0);
            value.bytes[8..16].copy_from_slice(&(self.eval_const(len)? as u64).to_le_bytes());
            return Ok(value);
        }

        // Bytes are only meaningful for byte arrays and string/byte references.
        if let Some(bytes) = self.tcx.const_byte_expr(body, expr) {
            match *ty.kind() {
                TyKind::Array(element, _)
                    if self.byte_array_compatible(element, &bytes)
                        && out.bytes.len() == bytes.len() =>
                {
                    out.bytes = bytes;
                    return Ok(out);
                }
                TyKind::Ref(pointee, _)
                    if matches!(pointee.kind(), TyKind::Str)
                        || matches!(pointee.kind(), TyKind::Array(t, _) | TyKind::Slice(t) if *t == Ty::U8) =>
                {
                    let len = bytes.len();
                    let symbol = self.intern_const_image(Image {
                        bytes,
                        align: 1,
                        relocs: Vec::new(),
                    });
                    out.relocs.push(Reloc {
                        offset: 0,
                        symbol,
                        kind: RelocKind::Abs64,
                        addend: 0,
                    });
                    if out.bytes.len() == 16 {
                        out.bytes[8..16].copy_from_slice(&(len as u64).to_le_bytes());
                    }
                    return Ok(out);
                }
                _ => {}
            }
        }

        // Delegate integer operations to the bounded scalar evaluator, including
        // actual local values. Pointer-bearing values cannot enter this path.
        if (ty.is_integral() || ty == Ty::BOOL || ty == Ty::CHAR)
            && !tr.overloaded.contains_key(&expr)
        {
            let scalar_locals: Vec<_> = locals
                .iter()
                .filter_map(|(&id, (ty, value))| {
                    (ty.is_integral() || *ty == Ty::BOOL || *ty == Ty::CHAR).then_some(())?;
                    Some((id, Const::new(*ty, ConstKind::Value(value.bits()?))))
                })
                .collect();
            if let Some(bits) =
                self.tcx
                    .eval_const_expr_with_layout(body, expr, ty, args, &scalar_locals, &|ty| {
                        self.lcx
                            .layout_of(ty)
                            .ok()
                            .map(|l| (l.size as u128, l.align as u128))
                    })
            {
                let len = out.bytes.len();
                out.bytes.copy_from_slice(&bits.to_le_bytes()[..len]);
                return Ok(out);
            }
        }

        match &b.expr(expr).kind {
            ExprKind::Cast(inner, _) if expr_ty(*inner) == ty => {
                return self.image_expr(body, *inner, ty, args, locals, depth + 1);
            }
            ExprKind::Cast(inner, _) if ty.is_float() || expr_ty(*inner).is_float() => {
                let source = expr_ty(*inner);
                let value = self.image_expr(body, *inner, source, args, locals, depth + 1)?;
                return self.float_cast_image(value, source, ty);
            }
            ExprKind::Lit(literal) if ty.is_float() => {
                let bits = urc_ty::consteval::parse_float_lit(literal.symbol.as_str(), ty)
                    .ok_or("unsupported or invalid floating-point constant")?;
                let len = out.bytes.len();
                out.bytes.copy_from_slice(&bits.to_le_bytes()[..len]);
                return Ok(out);
            }
            ExprKind::Unary(hir::UnOp::Deref, inner) => {
                let pointer =
                    self.image_expr(body, *inner, expr_ty(*inner), args, locals, depth + 1)?;
                return self.deref_image(&pointer, ty);
            }
            ExprKind::Unary(op, inner) if !tr.overloaded.contains_key(&expr) => {
                let inner_ty = expr_ty(*inner);
                if inner_ty.is_float() {
                    let bits = self
                        .image_expr(body, *inner, inner_ty, args, locals, depth + 1)?
                        .bits()
                        .ok_or("non-scalar floating-point unary operand")?;
                    let sign = match inner_ty {
                        Ty::F32 => 31,
                        Ty::F64 => 63,
                        _ => return Err("unsupported constant floating-point type".into()),
                    };
                    if *op != hir::UnOp::Neg {
                        return Err("unsupported floating-point unary operation".into());
                    }
                    let bits = bits ^ (1u128 << sign);
                    let len = out.bytes.len();
                    out.bytes.copy_from_slice(&bits.to_le_bytes()[..len]);
                    return Ok(out);
                }
                if !inner_ty.is_integral() && inner_ty != Ty::BOOL {
                    return Err("non-integer constant unary operation".into());
                }
                let bits = self
                    .image_expr(body, *inner, inner_ty, args, locals, depth + 1)?
                    .bits()
                    .ok_or("non-scalar constant unary operand")?;
                let bits = match op {
                    hir::UnOp::Neg => bits.wrapping_neg(),
                    hir::UnOp::Not if inner_ty == Ty::BOOL => (bits == 0) as u128,
                    hir::UnOp::Not => !bits,
                    _ => unreachable!(),
                };
                let len = out.bytes.len();
                out.bytes.copy_from_slice(&bits.to_le_bytes()[..len]);
                return Ok(out);
            }
            ExprKind::Binary(op, left, right) if !tr.overloaded.contains_key(&expr) => {
                let left_ty = expr_ty(*left);
                let a = self
                    .image_expr(body, *left, left_ty, args, locals, depth + 1)?
                    .bits()
                    .ok_or("non-scalar constant binary operand")?;
                if left_ty.is_float() {
                    if matches!(op, hir::BinOpKind::And | hir::BinOpKind::Or) {
                        return Err("invalid floating-point logical operation".into());
                    }
                    let b = self
                        .image_expr(body, *right, expr_ty(*right), args, locals, depth + 1)?
                        .bits()
                        .ok_or("non-scalar constant binary operand")?;
                    let bits =
                        float_binary_bits(urc_mir::mir::BinOp::from_hir(*op), left_ty, a, b)?;
                    let len = out.bytes.len();
                    out.bytes.copy_from_slice(&bits.to_le_bytes()[..len]);
                    return Ok(out);
                }
                let short =
                    (*op == hir::BinOpKind::And && a == 0) || (*op == hir::BinOpKind::Or && a != 0);
                let bits = if short {
                    (a != 0) as u128
                } else {
                    let c = self
                        .image_expr(body, *right, expr_ty(*right), args, locals, depth + 1)?
                        .bits()
                        .ok_or("non-scalar constant binary operand")?;
                    urc_ty::consteval::eval_binary_bits(*op, a, left_ty, c, self.tcx.pointer_width)
                        .ok_or("unsupported constant binary operation")?
                        .0
                };
                let len = out.bytes.len();
                out.bytes.copy_from_slice(&bits.to_le_bytes()[..len]);
                return Ok(out);
            }
            ExprKind::Path(path) => {
                let (res, item_args) = match path {
                    QPath::Resolved(_, p) => (
                        p.res,
                        tr.node_args
                            .get(&expr)
                            .copied()
                            .unwrap_or(Args::EMPTY)
                            .subst(args),
                    ),
                    QPath::TypeRelative(..) => {
                        let c = tr
                            .type_dependent
                            .get(&expr)
                            .ok_or("unresolved constant path")?;
                        // `T::ITEM` may need to see through an opaque type.
                        let own = c.args.subst(args);
                        let own: Vec<_> = (own.as_slice().iter())
                            .map(|&arg| match arg {
                                urc_ty::GenericArg::Ty(ty) => {
                                    urc_ty::GenericArg::Ty(self.mono_const_ty(ty, Args::EMPTY))
                                }
                                other => other,
                            })
                            .collect();
                        (
                            Res::Def(self.tcx.hir.def_kind(c.def), c.def),
                            Args::new(&own),
                        )
                    }
                    QPath::LangItem(name, _) => {
                        let def = self
                            .tcx
                            .lang_item(name.as_str())
                            .ok_or("unknown constant lang item")?;
                        (Res::Def(self.tcx.hir.def_kind(def), def), Args::EMPTY)
                    }
                };
                if let Res::Local(id) = res {
                    let value = locals
                        .get(&LocalId(id))
                        .map(|(_, v)| v.clone())
                        .ok_or("unbound constant local")?;
                    if value.bytes.len() != out.bytes.len() {
                        return Err("unsupported constant local coercion".into());
                    }
                    return Ok(value);
                }
                if let TyKind::FnDef(def, fn_args) = *expr_ty(expr).kind() {
                    if matches!(ty.kind(), TyKind::FnDef(..)) {
                        // A function item is a zero-sized value. Only its
                        // coercion to a function pointer needs a relocation.
                        return Ok(out);
                    }
                    if matches!(ty.kind(), TyKind::FnPtr(_)) {
                        let inst = self
                            .resolve_pointer(def, fn_args)
                            .ok_or("unresolved constant function pointer")?;
                        self.request(inst);
                        out.relocs.push(Reloc {
                            offset: 0,
                            symbol: self.symbol_for(inst),
                            kind: RelocKind::Abs64,
                            addend: 0,
                        });
                        return Ok(out);
                    }
                }
                if let Res::Def(hir::DefKind::Const | hir::DefKind::AssocConst, def) = res {
                    let (def, item_args) = match self.resolve(def, item_args) {
                        Some(Instance {
                            kind: InstanceKind::Item(def),
                            args,
                        }) => (def, args),
                        _ => (def, item_args),
                    };
                    return self.item_image(def, item_args, ty, depth + 1);
                }
                if let TyKind::Adt(def, _) = *ty.kind() {
                    let adt = self.tcx.adt_def(def);
                    if adt.is_enum() {
                        let variant = res.def_id().and_then(|def| adt.variant_index(def));
                        if let Some(variant) = variant
                            && adt.variants[variant].fields.is_empty()
                        {
                            let layout = self
                                .lcx
                                .layout_of(ty)
                                .map_err(|e| format!("constant unit variant: {e:?}"))?;
                            self.write_enum_tag(def, variant as u32, &layout, &mut out)?;
                            return Ok(out);
                        }
                    } else if adt.non_enum_variant().fields.is_empty() {
                        return Ok(out);
                    }
                }
            }
            ExprKind::AddrOf(_, _, inner) => {
                let pointee = match *ty.kind() {
                    TyKind::Ref(t, _) | TyKind::RawPtr(t, _) => t,
                    _ => return Err("constant borrow without pointer type".into()),
                };
                if let ExprKind::Path(QPath::Resolved(_, p)) = &b.expr(*inner).kind
                    && let Res::Def(hir::DefKind::Static { .. }, def) = p.res
                {
                    out.relocs.push(Reloc {
                        offset: 0,
                        symbol: self.request_static(def),
                        kind: RelocKind::Abs64,
                        addend: 0,
                    });
                    return Ok(out);
                }
                let actual_ty = expr_ty(*inner);
                let (base, offset) = self.borrowed_allocation(body, *inner, args)?;
                let value = self
                    .image_expr(body, base, expr_ty(base), args, locals, depth + 1)
                    .or_else(|error| {
                        // The interpreter can't see values bound by this walk.
                        if locals.is_empty() {
                            self.interpret_const_expr(body, base, true, args, depth + 1)
                        } else {
                            Err(error)
                        }
                    })?;
                let symbol = self.intern_const_image(value);
                out.relocs.push(Reloc {
                    offset: 0,
                    symbol,
                    kind: RelocKind::Abs64,
                    addend: offset as i64,
                });
                if matches!(pointee.kind(), TyKind::Slice(_)) {
                    let TyKind::Array(_, len) = *actual_ty.kind() else {
                        return Err("constant slice without an array allocation".into());
                    };
                    out.bytes[8..16].copy_from_slice(
                        &(len.try_to_bits().ok_or("unknown constant slice length")? as u64)
                            .to_le_bytes(),
                    );
                }
                return Ok(out);
            }
            ExprKind::Array(items) => {
                let TyKind::Array(element, len) = *ty.kind() else {
                    return Err("constant array type mismatch".into());
                };
                if len.try_to_bits() != Some(items.len() as u128) {
                    return Err("constant array length mismatch".into());
                }
                let stride = self
                    .lcx
                    .layout_of(element)
                    .map_err(|e| format!("constant element: {e:?}"))?
                    .size;
                for (i, &item) in items.iter().enumerate() {
                    let value = self.image_expr(body, item, element, args, locals, depth + 1)?;
                    out.write(i as u64 * stride, &value)?;
                }
                return Ok(out);
            }
            ExprKind::Repeat(item, _) => {
                let TyKind::Array(element, len) = *ty.kind() else {
                    return Err("constant repeat type mismatch".into());
                };
                let value = self.image_expr(body, *item, element, args, locals, depth + 1)?;
                let count = len.try_to_bits().ok_or("unknown constant repeat length")?;
                if value.bytes.is_empty() {
                    return Ok(out);
                }
                for i in 0..count {
                    out.write(i as u64 * value.bytes.len() as u64, &value)?;
                }
                return Ok(out);
            }
            ExprKind::Tuple(items) => {
                let TyKind::Tuple(fields) = *ty.kind() else {
                    return Err("constant tuple type mismatch".into());
                };
                if fields.as_slice().len() != items.len() {
                    return Err("constant tuple field count mismatch".into());
                }
                let layout = self
                    .lcx
                    .layout_of(ty)
                    .map_err(|e| format!("constant tuple: {e:?}"))?;
                for (i, (&item, &field)) in items.iter().zip(fields.as_slice()).enumerate() {
                    out.write(
                        layout.field_offset(i),
                        &self.image_expr(body, item, field, args, locals, depth + 1)?,
                    )?;
                }
                return Ok(out);
            }
            ExprKind::Struct { fields, tail, .. } => {
                let TyKind::Adt(def, adt_args) = *ty.kind() else {
                    return Err("constant struct type mismatch".into());
                };
                let adt = self.tcx.adt_def(def);
                if adt.is_enum() {
                    return Err("aggregate enum constants are not supported yet".into());
                }
                let layout = self
                    .lcx
                    .layout_of(ty)
                    .map_err(|e| format!("constant struct: {e:?}"))?;
                match tail {
                    hir::StructTail::Base(base) => {
                        out = self.image_expr(body, *base, ty, args, locals, depth + 1)?
                    }
                    hir::StructTail::Defaults | hir::StructTail::None => {}
                }
                let written = tr
                    .struct_fields
                    .get(&expr)
                    .ok_or("unknown constant field indices")?;
                let all_fields = &adt.non_enum_variant().fields;
                if fields.len() != written.len()
                    || (adt.is_union() && fields.len() != 1)
                    || (!adt.is_union()
                        && matches!(tail, hir::StructTail::None)
                        && fields.len() != all_fields.len())
                {
                    return Err("constant struct field count mismatch".into());
                }
                for (field, &index) in fields.iter().zip(written) {
                    let field_ty = self.mono_const_ty(all_fields[index].ty, adt_args);
                    let value =
                        self.image_expr(body, field.expr, field_ty, args, locals, depth + 1)?;
                    out.write(layout.field_offset(index), &value)?;
                }
                if matches!(tail, hir::StructTail::Defaults) {
                    for (index, field) in all_fields.iter().enumerate() {
                        if let Some(default) = field.default
                            && !written.contains(&index)
                        {
                            let field_ty = self.mono_const_ty(field.ty, adt_args);
                            let value = self.tcx.hir.body(default).value;
                            let value = self.inline_expr_image_at(
                                default,
                                value,
                                field_ty,
                                adt_args,
                                depth + 1,
                            )?;
                            out.write(layout.field_offset(index), &value)?;
                        }
                    }
                }
                return Ok(out);
            }
            ExprKind::Block(block, _) => {
                let mut locals = locals.clone();
                for stmt in &block.stmts {
                    match &stmt.kind {
                        hir::StmtKind::Let {
                            pat,
                            init: Some(init),
                            els: None,
                            ..
                        } => {
                            let local_ty = self.mono_const_ty(tr.pat_ty(*pat), args);
                            let value =
                                self.image_expr(body, *init, local_ty, args, &locals, depth + 1)?;
                            self.bind_image(body, *pat, local_ty, value, &mut locals)?;
                        }
                        hir::StmtKind::Expr(e) => {
                            self.image_expr(body, *e, expr_ty(*e), args, &locals, depth + 1)?;
                        }
                        _ => return Err("unsupported constant statement".into()),
                    }
                }
                return match block.tail {
                    Some(tail) => self.image_expr(body, tail, ty, args, &locals, depth + 1),
                    None if ty == Ty::UNIT => Ok(out),
                    _ => Err("constant block without a value".into()),
                };
            }
            ExprKind::ConstBlock(inner) | ExprKind::Type(inner, _) => {
                return self.image_expr(body, *inner, ty, args, locals, depth + 1);
            }
            ExprKind::If { cond, then, els } => {
                let condition = self
                    .image_expr(body, *cond, Ty::BOOL, args, locals, depth + 1)?
                    .bits()
                    .ok_or("non-scalar constant condition")?;
                return if condition != 0 {
                    self.image_expr(body, *then, ty, args, locals, depth + 1)
                } else if let Some(els) = els {
                    self.image_expr(body, *els, ty, args, locals, depth + 1)
                } else if ty == Ty::UNIT {
                    Ok(out)
                } else {
                    Err("constant conditional without a value".into())
                };
            }
            ExprKind::Call(callee, inputs) => {
                if let TyKind::FnDef(def, call_args) = *expr_ty(*callee).kind() {
                    if self.tcx.hir.def_kind(def) == hir::DefKind::Struct
                        && let TyKind::Adt(adt, adt_args) = *ty.kind()
                        && adt == def
                    {
                        let definition = self.tcx.adt_def(adt);
                        let fields = &definition.non_enum_variant().fields;
                        if inputs.len() != fields.len() {
                            return Err("constant constructor field count mismatch".into());
                        }
                        let layout = self
                            .lcx
                            .layout_of(ty)
                            .map_err(|e| format!("constant constructor: {e:?}"))?;
                        for (i, (&input, field)) in inputs.iter().zip(fields).enumerate() {
                            let field_ty = self.mono_const_ty(field.ty, adt_args);
                            out.write(
                                layout.field_offset(i),
                                &self.image_expr(body, input, field_ty, args, locals, depth + 1)?,
                            )?;
                        }
                        return Ok(out);
                    }
                    return self.image_call(
                        body,
                        def,
                        call_args,
                        inputs,
                        ty,
                        args,
                        locals,
                        depth + 1,
                    );
                }
            }
            ExprKind::MethodCall {
                receiver,
                args: inputs,
                ..
            } => {
                let callee = tr
                    .type_dependent
                    .get(&expr)
                    .ok_or("unresolved constant method")?;
                let mut call_inputs = vec![*receiver];
                // The receiver is an ordinary first parameter for const methods.
                call_inputs.extend_from_slice(inputs);
                return self.image_call(
                    body,
                    callee.def,
                    callee.args.subst(args),
                    &call_inputs,
                    ty,
                    args,
                    locals,
                    depth + 1,
                );
            }
            ExprKind::Field(base, _) => {
                let mut base_ty = expr_ty(*base);
                let mut value = self.image_expr(body, *base, base_ty, args, locals, depth + 1)?;
                while let TyKind::Ref(pointee, _) = *base_ty.kind() {
                    value = self.deref_image(&value, pointee)?;
                    base_ty = pointee;
                }
                let field = *tr
                    .field_indices
                    .get(&expr)
                    .ok_or("unknown constant field")?;
                let layout = self
                    .lcx
                    .layout_of(base_ty)
                    .map_err(|e| format!("constant field: {e:?}"))?;
                return value.field(layout.field_offset(field), out);
            }
            ExprKind::Cast(inner, _)
                if matches!(
                    ty.kind(),
                    TyKind::Ref(..) | TyKind::RawPtr(..) | TyKind::FnPtr(_)
                ) =>
            {
                let source = expr_ty(*inner);
                let value = self.image_expr(
                    body,
                    *inner,
                    if matches!(source.kind(), TyKind::FnDef(..)) {
                        ty
                    } else {
                        source
                    },
                    args,
                    locals,
                    depth + 1,
                )?;
                return value.field(0, out);
            }
            _ => {}
        }
        Err(format!(
            "unsupported constant expression {:?}",
            b.expr(expr).kind
        ))
    }

    fn image_call(
        &self,
        caller: BodyId,
        def: DefId,
        call_args: Args,
        inputs: &[ExprId],
        ty: Ty,
        args: Args,
        locals: &Locals,
        depth: u32,
    ) -> Result<Image, String> {
        let (def, call_args) = match self.resolve(def, call_args) {
            Some(Instance {
                kind: InstanceKind::Item(def),
                args,
            }) => (def, args),
            _ => (def, call_args),
        };
        let Some(
            item @ hir::Item {
                kind: hir::ItemKind::Fn(f),
                ..
            },
        ) = self.tcx.hir.get_item(def)
        else {
            return Err("constant call without function definition".into());
        };
        if !f.sig.is_const && !item.attrs.rustc_intrinsic {
            return Err(format!("non-const call to `{}`", self.tcx.def_path(def)));
        }
        if item.attrs.rustc_intrinsic
            || f.sig.abi == hir::Abi::Other(urc_span::Symbol::intern("rust-intrinsic"))
        {
            match self.tcx.hir.name(def).as_str() {
                "type_id" if inputs.is_empty() => {
                    let mut value = self.empty_image(ty)?;
                    if value.bytes.len() != 16 {
                        return Err("TypeId constant is not 128 bits".into());
                    }
                    value
                        .bytes
                        .copy_from_slice(&self.type_id(call_args.ty(0))?.to_le_bytes());
                    return Ok(value);
                }
                "transmute" | "transmute_unchecked" if inputs.len() == 1 => {
                    let source_ty = self.mono_const_ty(self.tcx.fn_sig(def).inputs()[0], call_args);
                    let mut value =
                        self.image_expr(caller, inputs[0], source_ty, args, locals, depth + 1)?;
                    let layout = self
                        .lcx
                        .layout_of(ty)
                        .map_err(|e| format!("constant transmute: {e:?}"))?;
                    if value.bytes.len() as u64 != layout.size {
                        return Err("constant transmute size mismatch".into());
                    }
                    value.align = layout.align;
                    return Ok(value);
                }
                _ => {
                    return Err(format!(
                        "unsupported const intrinsic `{}`",
                        self.tcx.def_path(def)
                    ));
                }
            }
        }
        let body = f
            .body
            .ok_or_else(|| format!("constant function `{}` has no body", self.tcx.def_path(def)))?;
        let b = self.tcx.hir.body(body);
        let sig = self.tcx.fn_sig(def);
        if inputs.len() != b.params.len() {
            return Err("constant function argument count mismatch".into());
        }
        let mut bindings = Locals::default();
        for ((&input, &pat), &param_ty) in inputs.iter().zip(&b.params).zip(sig.inputs()) {
            let param_ty = self.mono_const_ty(param_ty, call_args);
            let value = self.image_expr(caller, input, param_ty, args, locals, depth + 1)?;
            self.bind_image(body, pat, param_ty, value, &mut bindings)?;
        }
        self.image_expr(body, b.value, ty, call_args, &bindings, depth + 1)
    }
}
