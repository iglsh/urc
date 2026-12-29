//! Bodies as trees: what's directly inside an expression, and what it is there.

use urc_hir::*;
use urc_span::Span;

pub trait SpanExt {
    fn with_lo(self, lo: u32) -> Self;
    fn with_hi(self, hi: u32) -> Self;
}

impl SpanExt for Span {
    fn with_lo(self, lo: u32) -> Span {
        Span { lo, ..self }
    }

    fn with_hi(self, hi: u32) -> Span {
        Span { hi, ..self }
    }
}

/// What an expression is to the one around it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Role {
    /// The value of the whole body.
    Body,
    Stmt {
        semi: bool,
    },
    /// Of a `let` statement.
    Init,
    /// The value of a block.
    Tail,
    Cond,
    Then,
    Else,
    Scrutinee,
    Arm,
    Guard,
    Callee,
    Arg(u32),
    Receiver,
    Left,
    Right,
    /// Of an operator with one, a cast or a field access.
    Operand,
    /// The initializer of an `if let`.
    LetInit,
    Closure,
    Break,
    Return,
    /// The value of a field, or an element.
    Part,
    /// `..base`
    Base,
    Pattern,
    Format,
    Const,
    Other,
}

#[derive(Clone, Copy, Debug)]
pub struct Link {
    pub parent: Option<ExprId>,
    pub role: Role,
}

/// Calls `f` for the expressions in a pattern.
pub fn pattern_exprs(body: &Body, pat: PatId, f: &mut dyn FnMut(ExprId)) {
    match &body.pat(pat).kind {
        PatKind::Lit(e) => f(*e),
        PatKind::Range { lo, hi, .. } => lo.iter().chain(hi).for_each(|&e| f(e)),
        kind if matches!(kind, PatKind::Wild) => {}
        _ => {
            for child in body.pat_children(pat) {
                pattern_exprs(body, child, f);
            }
        }
    }
}

fn block_children(body: &Body, block: &Block, f: &mut dyn FnMut(ExprId, Role)) {
    for stmt in &block.stmts {
        match &stmt.kind {
            StmtKind::Let { pat, init, els, .. } => {
                if let Some(init) = init {
                    f(*init, Role::Init);
                }
                pattern_exprs(body, *pat, &mut |e| f(e, Role::Pattern));
                if let Some(els) = els {
                    block_children(body, els, f);
                }
            }
            StmtKind::Expr(e) => f(*e, Role::Stmt { semi: stmt.semi }),
        }
    }
    if let Some(tail) = block.tail {
        f(tail, Role::Tail);
    }
}

/// Calls `f` for the expressions directly inside `e`, in the order in which they are written.
pub fn children(body: &Body, e: ExprId, f: &mut dyn FnMut(ExprId, Role)) {
    match &body.expr(e).kind {
        ExprKind::Lit(_)
        | ExprKind::Path(_)
        | ExprKind::Continue { .. }
        | ExprKind::OffsetOf(..)
        | ExprKind::Err => {}
        ExprKind::Call(callee, args) => {
            f(*callee, Role::Callee);
            args.iter()
                .zip(0..)
                .for_each(|(&arg, i)| f(arg, Role::Arg(i)));
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            f(*receiver, Role::Receiver);
            args.iter()
                .zip(0..)
                .for_each(|(&arg, i)| f(arg, Role::Arg(i)));
        }
        ExprKind::Binary(_, a, b) | ExprKind::Assign(a, b) | ExprKind::AssignOp(_, a, b) => {
            f(*a, Role::Left);
            f(*b, Role::Right);
        }
        ExprKind::Index(a, b, _) => {
            f(*a, Role::Receiver);
            f(*b, Role::Right);
        }
        ExprKind::Unary(_, a)
        | ExprKind::Cast(a, _)
        | ExprKind::Type(a, _)
        | ExprKind::AddrOf(_, _, a)
        | ExprKind::Field(a, _)
        | ExprKind::Await(a) => f(*a, Role::Operand),
        ExprKind::Tuple(es) | ExprKind::Array(es) => es.iter().for_each(|&e| f(e, Role::Part)),
        ExprKind::Repeat(a, _) => f(*a, Role::Part),
        ExprKind::Struct { fields, tail, .. } => {
            fields.iter().for_each(|field| f(field.expr, Role::Part));
            if let StructTail::Base(base) = tail {
                f(*base, Role::Base);
            }
        }
        ExprKind::If { cond, then, els } => {
            f(*cond, Role::Cond);
            f(*then, Role::Then);
            if let Some(els) = els {
                f(*els, Role::Else);
            }
        }
        ExprKind::Let { pat, init } => {
            pattern_exprs(body, *pat, &mut |e| f(e, Role::Pattern));
            f(*init, Role::LetInit);
        }
        ExprKind::Loop { body: block, .. } | ExprKind::Block(block, _) => {
            block_children(body, block, f)
        }
        ExprKind::Match {
            scrutinee, arms, ..
        } => {
            f(*scrutinee, Role::Scrutinee);
            for arm in arms {
                pattern_exprs(body, arm.pat, &mut |e| f(e, Role::Pattern));
                if let Some(guard) = arm.guard {
                    f(guard, Role::Guard);
                }
                f(arm.body, Role::Arm);
            }
        }
        ExprKind::Break { value, .. } => value.iter().for_each(|&e| f(e, Role::Break)),
        ExprKind::Return(value) => value.iter().for_each(|&e| f(e, Role::Return)),
        ExprKind::Yield(value) => value.iter().for_each(|&e| f(e, Role::Other)),
        ExprKind::Become(e) => f(*e, Role::Return),
        ExprKind::Closure(id) => {
            let closure = &body.closures[id.index()];
            for &(pat, _) in &closure.params {
                pattern_exprs(body, pat, &mut |e| f(e, Role::Pattern));
            }
            f(closure.body, Role::Closure);
        }
        ExprKind::ConstBlock(e) => f(*e, Role::Const),
        ExprKind::FormatArgs(args) => args.args.iter().for_each(|&e| f(e, Role::Format)),
        ExprKind::InlineAsm(asm) => (asm.operands.iter())
            .flat_map(|operand| operand.kind.exprs())
            .for_each(|e| f(e, Role::Other)),
    }
}

/// Goes over `e` and everything in it until `f` returns true, and says whether it did.
pub fn any(body: &Body, e: ExprId, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
    if f(e) {
        return true;
    }
    let mut found = false;
    children(body, e, &mut |child, _| {
        found = found || any(body, child, f)
    });
    found
}

/// The same, without what's in closures.
pub fn any_here(body: &Body, e: ExprId, f: &mut dyn FnMut(ExprId) -> bool) -> bool {
    if f(e) {
        return true;
    }
    if matches!(body.expr(e).kind, ExprKind::Closure(_)) {
        return false;
    }
    let mut found = false;
    children(body, e, &mut |child, _| {
        found = found || any_here(body, child, f)
    });
    found
}

/// Which expressions are around which, and which were made up by desugaring.
pub struct Links {
    pub of: Vec<Link>,
    pub made_up: Vec<bool>,
}

pub fn links(body: &Body) -> Links {
    let unknown = Link {
        parent: None,
        role: Role::Other,
    };
    let mut links = Links {
        of: vec![unknown; body.exprs.len()],
        // What no expression leads to isn't looked at.
        made_up: vec![true; body.exprs.len()],
    };
    for &param in &body.params {
        pattern_exprs(body, param, &mut |e| {
            visit(body, e, unknown, false, &mut links)
        });
    }
    let root = Link {
        parent: None,
        role: Role::Body,
    };
    visit(body, body.value, root, false, &mut links);
    links
}

fn visit(body: &Body, e: ExprId, link: Link, made_up: bool, links: &mut Links) {
    links.of[e.index()] = link;
    links.made_up[e.index()] = made_up;
    let mut inside: Vec<(ExprId, Role, bool)> = Vec::new();
    children(body, e, &mut |child, role| {
        // Of a made up expression, only what's written is real: that has its own rules below.
        inside.push((child, role, false));
    });
    let (kind, parts) = (&body.expr(e).kind, &mut inside);
    match kind {
        ExprKind::Match {
            source: MatchSource::ForLoop | MatchSource::Try,
            ..
        } => {
            // The iterator's `into_iter` call or `?`'s `branch`; the loop; the arms' bodies.
            parts.iter_mut().for_each(|part| part.2 = true);
            if made_up && let [_, _, (_, _, body_made_up)] = parts.as_mut_slice() {
                // Inside of the loop: `next`, `break`, and the body as it's written.
                *body_made_up = matches!(
                    kind,
                    ExprKind::Match {
                        source: MatchSource::Try,
                        ..
                    }
                );
            }
        }
        ExprKind::Loop {
            source: LoopSource::ForLoop | LoopSource::While,
            ..
        } => parts.iter_mut().for_each(|part| part.2 = true),
        ExprKind::If { .. } if made_up => {
            // Of a `while`: its `break`.
            parts
                .iter_mut()
                .filter(|part| part.1 == Role::Else)
                .for_each(|part| part.2 = true);
        }
        ExprKind::Call(callee, _) => {
            let is_lang =
                |e: ExprId| matches!(&body.expr(e).kind, ExprKind::Path(QPath::LangItem(..)));
            if is_lang(*callee) {
                parts[0].2 = true;
                let is_next = made_up
                    && matches!(&body.expr(*callee).kind, ExprKind::Path(QPath::LangItem(name, _))
                        if matches!(name.as_str(), "next" | "from_residual" | "into_try_type"));
                parts.iter_mut().for_each(|part| part.2 |= is_next);
            }
        }
        ExprKind::AddrOf(..) | ExprKind::Return(_) | ExprKind::Break { .. } if made_up => {
            parts.iter_mut().for_each(|part| part.2 = true);
        }
        _ => {}
    }
    for (child, role, made_up) in inside {
        let link = Link {
            parent: Some(e),
            role,
        };
        visit(body, child, link, made_up, links);
    }
}
