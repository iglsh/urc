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
}
pub struct MovePaths<'a, 'h> {
    tcx: &'a TyCtxt<'h>,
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
        let nodes: Vec<_> = roots
            .into_iter()
            .map(|(place, ty)| DropNode {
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
            let Some(PlaceElem::Field(field, _)) = path.first() else {
                return None;
            };
            self.expand(node);
            node = *self.nodes[node].children.iter().find(|child| {
                self.nodes[**child].variant == variant && self.nodes[**child].field == *field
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
    pub fn initialize(&self, node: usize, out: &mut Vec<Statement>, span: Span) {
        for child in &self.nodes[node].children {
            self.clear(*child, out, span);
        }
        self.set(node, true, out, span);
    }
    pub fn consume(
        &mut self,
        root: usize,
        path: &[PlaceElem],
        out: &mut Vec<Statement>,
        span: Span,
    ) {
        let Some(route) = self.route(root, path) else {
            // These require allocation/element move paths, rather than
            // retaining a whole-value drop flag after moving its contents.
            let mut ty = self.nodes[root].ty;
            for projection in path {
                match projection {
                    PlaceElem::Field(_, field) => ty = *field,
                    PlaceElem::Downcast(_) => {}
                    PlaceElem::Deref => break,
                    PlaceElem::ConstantIndex { .. } if matches!(ty.kind(), TyKind::Array(..)) => {
                        self.tcx.emit(
                            urc_span::Diag::error(
                                "partial array moves in async bodies aren't supported yet",
                            )
                            .span(span, ""),
                        );
                        break;
                    }
                    _ => break,
                }
            }
            return;
        };
        for pair in route.windows(2) {
            let (parent, child) = (pair[0], pair[1]);
            for sibling in &self.nodes[parent].children {
                if self.nodes[*sibling].variant == self.nodes[child].variant {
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
        if !needs_drop(value.ty) {
            return next;
        }
        let mut partial = next;
        for child in value.children.iter().rev() {
            partial = self.node(body, *child, partial, span, needs_drop);
        }
        let flag = self.frame.field((self.flag_base + id) as u32, Ty::BOOL);
        let drop = BasicBlock(body.blocks.len() as u32);
        let mut place = self.frame.clone();
        place
            .projection
            .extend_from_slice(&value.place.projection[self.env_len..]);
        body.blocks.push(BasicBlockData {
            scope: Scope::default(),
            stmts: vec![Statement {
                kind: StatementKind::Assign(
                    flag.clone(),
                    Rvalue::Use(Operand::constant(Ty::BOOL, ConstValue::Scalar(0))),
                ),
                span,
            }],
            terminator: Some(Terminator {
                kind: TerminatorKind::Drop {
                    place,
                    target: next,
                    shallow: value.shallow,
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
    let mut next = BasicBlock(1);
    for root in 0..data.captures + data.saved {
        next = cleanup.node(&mut body, root, next, span, &|ty| {
            layout.needs_drop(crate::monomorphize(tcx, args, ty))
        });
    }
    body.blocks[0].terminator = Some(Terminator {
        kind: TerminatorKind::Goto(next),
        span,
    });
    body
}
