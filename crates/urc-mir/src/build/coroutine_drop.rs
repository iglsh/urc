//! Initialization paths for suspended values. A partial move splits a live
//! aggregate into independently tracked fields, avoiding both double drops and
//! leaks when the future is cancelled between those moves.
use super::*;
#[derive(Clone)]
pub struct DropNode {
    pub place: Place,
    pub ty: Ty,
    pub children: Vec<usize>,
    variant: Option<u32>,
    field: u32,
    expanded: bool,
    shallow: bool,
    /// Whether dropping it may do anything: only then it has a flag.
    pub tracked: bool,
}
pub struct MovePaths<'a, 'h> {
    tcx: &'a TyCtxt<'h>,
    layout: crate::layout::LayoutCx<'a, 'h>,
    pub nodes: Vec<DropNode>,
    pub roots: usize,
    base: Place,
    flag_base: usize,
}
impl<'a, 'h> MovePaths<'a, 'h> {
    pub fn new(
        tcx: &'a TyCtxt<'h>,
        roots: Vec<(Place, Ty)>,
        base: Place,
        flag_base: usize,
    ) -> Self {
        let layout = crate::layout::LayoutCx::for_frame_drop_analysis(tcx);
        let nodes: Vec<_> = roots
            .into_iter()
            .map(|(place, ty)| DropNode {
                tracked: layout.needs_drop(ty),
                place,
                ty,
                children: Vec::new(),
                variant: None,
                field: 0,
                expanded: false,
                shallow: false,
            })
            .collect();
        Self {
            tcx,
            layout,
            roots: nodes.len(),
            nodes,
            base,
            flag_base,
        }
    }
    pub fn flag(&self, index: usize) -> Place {
        self.base.field((self.flag_base + index) as u32, Ty::BOOL)
    }
    fn set(&self, index: usize, value: bool, out: &mut Vec<Statement>, span: Span) {
        if !self.nodes[index].tracked {
            return;
        }
        out.push(Statement {
            kind: StatementKind::Assign(
                self.flag(index),
                Rvalue::Use(Operand::constant(
                    Ty::BOOL,
                    ConstValue::Scalar(value as u128),
                )),
            ),
            span,
        });
    }
    fn expand(&mut self, index: usize) {
        if self.nodes[index].expanded {
            return;
        }
        self.nodes[index].expanded = true;
        let (ty, place) = (self.nodes[index].ty, self.nodes[index].place.clone());
        let mut fields = Vec::new();
        match *ty.kind() {
            TyKind::Tuple(types) => {
                for (i, ty) in types.as_slice().iter().enumerate() {
                    fields.push((None, i as u32, *ty));
                }
            }
            TyKind::Adt(def, args) => {
                let adt = self.tcx.adt_def(def);
                if adt.is_box {
                    // When a pointee is moved the allocation stays owned
                    // by the frame. Drop remaining contents before freeing it.
                    for (child_place, child_ty, shallow) in
                        [(place.deref(), args.ty(0), false), (place, ty, true)]
                    {
                        let child = self.nodes.len();
                        self.nodes.push(DropNode {
                            tracked: self.layout.needs_drop(child_ty),
                            place: child_place,
                            ty: child_ty,
                            children: Vec::new(),
                            variant: None,
                            field: 0,
                            expanded: false,
                            shallow,
                        });
                        self.nodes[index].children.push(child);
                    }
                    return;
                }
                if adt.is_union() || adt.is_manually_drop {
                    return;
                }
                for (variant, v) in adt.variants.iter().enumerate() {
                    for (i, field) in v.fields.iter().enumerate() {
                        fields.push((
                            adt.is_enum().then_some(variant as u32),
                            i as u32,
                            crate::normalize_erasing(self.tcx, field.ty.subst(args)),
                        ));
                    }
                }
            }
            TyKind::Array(element, length) => {
                let length = length.try_to_usize().unwrap_or(0);
                for offset in 0..length {
                    let id = self.nodes.len();
                    self.nodes.push(DropNode {
                        tracked: self.layout.needs_drop(element),
                        place: place.project(PlaceElem::ConstantIndex {
                            offset,
                            min_length: length,
                            from_end: false,
                        }),
                        ty: element,
                        children: Vec::new(),
                        variant: None,
                        field: offset as u32,
                        expanded: false,
                        shallow: false,
                    });
                    self.nodes[index].children.push(id);
                }
                return;
            }
            _ => return,
        }
        for (variant, field, ty) in fields {
            let place = if let Some(v) = variant {
                place.project(PlaceElem::Downcast(v))
            } else {
                place.clone()
            }
            .field(field, ty);
            let id = self.nodes.len();
            self.nodes.push(DropNode {
                tracked: self.layout.needs_drop(ty),
                place,
                ty,
                children: Vec::new(),
                variant,
                field,
                expanded: false,
                shallow: false,
            });
            self.nodes[index].children.push(id);
        }
    }
    pub fn route(&mut self, root: usize, mut path: &[PlaceElem]) -> Option<Vec<usize>> {
        let mut route = vec![root];
        let mut node = root;
        while !path.is_empty() {
            if path[0] == PlaceElem::Deref {
                let TyKind::Adt(def, _) = *self.nodes[node].ty.kind() else {
                    return None;
                };
                if !self.tcx.adt_def(def).is_box {
                    return None;
                }
                self.expand(node);
                node = *self.nodes[node].children.first()?;
                route.push(node);
                path = &path[1..];
                continue;
            }
            let variant = if let Some(PlaceElem::Downcast(v)) = path.first() {
                path = &path[1..];
                Some(*v)
            } else {
                None
            };
            let field = match path.first() {
                Some(PlaceElem::Field(field, _)) => *field,
                Some(PlaceElem::ConstantIndex {
                    offset,
                    from_end: false,
                    ..
                }) if matches!(self.nodes[node].ty.kind(), TyKind::Array(..)) => *offset as u32,
                // Several elements: `consume` takes one after the other.
                Some(PlaceElem::Subslice { .. }) => {
                    self.expand(node);
                    return None;
                }
                _ => return None,
            };
            self.expand(node);
            node = *self.nodes[node].children.iter().find(|child| {
                self.nodes[**child].variant == variant && self.nodes[**child].field == field
            })?;
            route.push(node);
            path = &path[1..];
        }
        Some(route)
    }
    pub fn clear(&self, node: usize, out: &mut Vec<Statement>, span: Span) {
        self.set(node, false, out, span);
        for child in &self.nodes[node].children {
            self.clear(*child, out, span);
        }
    }
    /// The value at the end of `route` is there now. It has no flag of its own as long as that
    /// of what it's a part of is set: at most one is on the way to a value.
    pub fn initialize(&self, route: &[usize], out: &mut Vec<Statement>, span: Span) {
        let (&node, around) = route.split_last().unwrap();
        for child in &self.nodes[node].children {
            self.clear(*child, out, span);
        }
        self.set(node, true, out, span);
        if !self.nodes[node].tracked {
            return;
        }
        for &outer in around {
            let without = Rvalue::BinaryOp(
                BinOp::BitXor,
                Operand::Copy(self.flag(node)),
                Operand::Copy(self.flag(outer)),
            );
            out.push(Statement {
                kind: StatementKind::Assign(self.flag(node), without),
                span,
            });
        }
    }
    pub fn consume(
        &mut self,
        root: usize,
        path: &[PlaceElem],
        out: &mut Vec<Statement>,
        span: Span,
    ) {
        let Some(route) = self.route(root, path) else {
            if let Some((
                PlaceElem::Subslice {
                    from,
                    to,
                    from_end: false,
                },
                array,
            )) = path.split_last()
                && let Some(node) = self.route(root, array).and_then(|r| r.last().copied())
                && let TyKind::Array(_, length) = *self.nodes[node].ty.kind()
                && let Some(length) = length.try_to_usize()
            {
                for offset in *from..length - to {
                    let mut element = array.to_vec();
                    element.push(PlaceElem::ConstantIndex {
                        offset,
                        min_length: length,
                        from_end: false,
                    });
                    self.consume(root, &element, out, span);
                }
            }
            return;
        };
        for pair in route.windows(2) {
            let (parent, child) = (pair[0], pair[1]);
            for sibling in &self.nodes[parent].children {
                if self.nodes[*sibling].tracked
                    && self.nodes[*sibling].variant == self.nodes[child].variant
                {
                    out.push(Statement {
                        kind: StatementKind::Assign(
                            self.flag(*sibling),
                            Rvalue::BinaryOp(
                                BinOp::BitOr,
                                Operand::Copy(self.flag(*sibling)),
                                Operand::Copy(self.flag(parent)),
                            ),
                        ),
                        span,
                    });
                }
            }
            self.set(parent, false, out, span);
        }
        self.clear(*route.last().unwrap(), out, span);
    }
}

pub(super) struct Cleanup<'a> {
    pub nodes: &'a [DropNode],
    pub frame: Place,
    pub flag_base: usize,
    /// How long the path to the frame is in `nodes`' places.
    pub env_len: usize,
}

impl Cleanup<'_> {
    /// Drops what an assignment to `place` replaces, if it's there. `route` leads to it, or
    /// when it isn't the `whole` way, to the array it's an element of.
    #[allow(clippy::too_many_arguments)]
    pub fn replaced(
        &self,
        body: &mut Body,
        place: Place,
        route: &[usize],
        whole: bool,
        next: BasicBlock,
        span: Span,
        needs_drop: &impl Fn(Ty) -> bool,
    ) -> BasicBlock {
        let last = &self.nodes[*route.last().unwrap()];
        if !last.tracked || !needs_drop(last.ty) {
            return next;
        }
        let mut block = |body: &mut Body, kind| {
            let id = BasicBlock(body.blocks.len() as u32);
            body.blocks.push(BasicBlockData {
                scope: Scope::default(),
                stmts: Vec::new(),
                terminator: Some(Terminator { kind, span }),
            });
            id
        };
        // The flags stay: if this panics, the new value is stored all the same.
        let drop = TerminatorKind::Drop {
            place,
            target: next,
            shallow: false,
        };
        let drop = block(body, drop);
        let mut rest = next;
        if whole {
            for &child in last.children.iter().rev() {
                rest = self.node(body, child, rest, span, needs_drop);
            }
        }
        for &id in route {
            let flag = self.frame.field((self.flag_base + id) as u32, Ty::BOOL);
            let test = TerminatorKind::SwitchInt {
                discr: Operand::Copy(flag),
                targets: vec![(1, drop)],
                otherwise: rest,
            };
            rest = block(body, test);
        }
        rest
    }

    pub fn node(
        &self,
        body: &mut Body,
        id: usize,
        next: BasicBlock,
        span: Span,
        needs_drop: &impl Fn(Ty) -> bool,
    ) -> BasicBlock {
        let value = &self.nodes[id];
        // Most suspension slots are scalars, pointers or references. They
        // require neither cleanup branches nor downstream drop instances.
        if !value.tracked || !needs_drop(value.ty) {
            return next;
        }
        let mut partial = next;
        let array = matches!(value.ty.kind(), TyKind::Array(..)) && !value.children.is_empty();
        let mut children = value.children.clone();
        children.reverse();
        for child in children {
            partial = self.node(body, child, partial, span, needs_drop);
        }
        let flag = self.frame.field((self.flag_base + id) as u32, Ty::BOOL);
        let drop = BasicBlock(body.blocks.len() as u32);
        let store = |id: usize, value: bool| Statement {
            kind: StatementKind::Assign(
                self.frame.field((self.flag_base + id) as u32, Ty::BOOL),
                Rvalue::Use(Operand::constant(
                    Ty::BOOL,
                    ConstValue::Scalar(value as u128),
                )),
            ),
            span,
        };
        let mut stmts = vec![store(id, false)];
        if array {
            stmts.extend(value.children.iter().map(|&child| store(child, true)));
        }
        let mut place = self.frame.clone();
        place
            .projection
            .extend_from_slice(&value.place.projection[self.env_len..]);
        body.blocks.push(BasicBlockData {
            scope: Scope::default(),
            stmts,
            terminator: Some(Terminator {
                kind: if array {
                    TerminatorKind::Goto(partial)
                } else {
                    TerminatorKind::Drop {
                        place,
                        target: next,
                        shallow: value.shallow,
                    }
                },
                span,
            }),
        });
        let test = BasicBlock(body.blocks.len() as u32);
        body.blocks.push(BasicBlockData {
            scope: Scope::default(),
            stmts: Vec::new(),
            terminator: Some(Terminator {
                kind: TerminatorKind::SwitchInt {
                    discr: Operand::Copy(flag),
                    targets: vec![(1, drop)],
                    otherwise: partial,
                },
                span,
            }),
        });
        test
    }
}

pub fn body(
    tcx: &TyCtxt<'_>,
    c: ClosureRef,
    data: &super::coroutine::CoroutineBody,
    args: Args,
    layout: &crate::layout::LayoutCx<'_, '_>,
) -> Body {
    let ty = super::coroutine::future_ty(tcx, c);
    let span = data.body.span;
    let flag_base = data.captures + 1 + data.saved;
    let mut body = Body {
        source: MirSource::Shim(c.owner),
        arg_count: 1,
        c_variadic: false,
        unwind: None,
        required: Vec::new(),
        drop_order: Vec::new(),
        span,
        locals: vec![
            LocalDecl {
                ty: Ty::UNIT,
                mutable: true,
                name: None,
                span,
            },
            LocalDecl {
                ty: Ty::ptr(ty, Mutability::Mut),
                mutable: false,
                name: None,
                span,
            },
        ],
        blocks: vec![
            BasicBlockData {
                scope: Scope::default(),
                stmts: Vec::new(),
                terminator: None,
            },
            BasicBlockData {
                scope: Scope::default(),
                stmts: Vec::new(),
                terminator: Some(Terminator {
                    kind: TerminatorKind::Return,
                    span,
                }),
            },
        ],
    };
    let cleanup = Cleanup {
        nodes: &data.drops,
        frame: Place::local(Local(1)).deref(),
        flag_base,
        env_len: super::coroutine::env(tcx, ty).projection.len(),
    };
    let needs_drop = |ty| layout.needs_drop(crate::monomorphize(tcx, args, ty));
    // Values of the body go in reverse, then captured ones in order.
    let roots = (0..data.captures)
        .rev()
        .chain(data.captures..data.captures + data.saved);
    let owned: Vec<usize> = roots
        .filter(|&root| needs_drop(data.drops[root].ty))
        .collect();
    let all = |body: &mut Body, end| {
        owned.iter().fold(end, |next, &root| {
            cleanup.node(body, root, next, span, &needs_drop)
        })
    };
    let first = all(&mut body, BasicBlock(1));
    body.blocks[0].terminator = Some(Terminator {
        kind: TerminatorKind::Goto(first),
        span,
    });
    let parts = |&root: &usize| !data.drops[root].children.is_empty();
    if owned.len() > 1 || owned.iter().any(parts) {
        // One that panics leaves the others, whose flags are still set.
        let end = BasicBlock(body.blocks.len() as u32);
        body.blocks.push(BasicBlockData {
            scope: Scope::default(),
            stmts: Vec::new(),
            terminator: Some(Terminator {
                kind: TerminatorKind::Resume,
                span,
            }),
        });
        body.unwind = Some(all(&mut body, end));
    }
    body
}
