//! Whether two pieces of code are the same, however they are spaced.

use crate::cx::BodyCx;
use std::cell::RefCell;
use urc_hir::*;

/// Compares code. Locals that it binds itself count as the same if they are bound in the same
/// place.
pub struct Same<'b, 'a> {
    cx: &'b BodyCx<'a>,
    bound: RefCell<Vec<(LocalId, LocalId)>>,
    loops: RefCell<Vec<(LoopId, LoopId)>>,
    /// Whether calls and the like, that could give something else each time, can be the same.
    pub effects: bool,
}

impl<'b, 'a> Same<'b, 'a> {
    pub fn new(cx: &'b BodyCx<'a>) -> Self {
        Same {
            cx,
            bound: RefCell::default(),
            loops: RefCell::default(),
            effects: true,
        }
    }

    pub fn without_effects(cx: &'b BodyCx<'a>) -> Self {
        Same {
            effects: false,
            ..Same::new(cx)
        }
    }

    /// Makes the locals of two patterns with the same names and types count as the same. Gives
    /// back whether they are all paired up.
    pub fn bind(&self, a: PatId, b: PatId) -> bool {
        let (a, b) = (self.cx.bindings(a), self.cx.bindings(b));
        let name = |local: LocalId| self.cx.body.local(local).name.name;
        let ty = |local: LocalId| self.cx.types.local_tys[local.index()];
        a.len() == b.len()
            && a.iter().all(|&a| {
                let other = b.iter().find(|&&b| name(a) == name(b) && ty(a) == ty(b));
                self.bound.borrow_mut().extend(other.map(|&b| (a, b)));
                other.is_some()
            })
    }

    fn all(&self, a: &[ExprId], b: &[ExprId]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(&a, &b)| self.exprs(a, b))
    }

    fn targets(&self, a: &Option<LoopId>, b: &Option<LoopId>) -> bool {
        match (a, b) {
            (Some(a), Some(b)) => a == b || self.loops.borrow().contains(&(*a, *b)),
            (a, b) => a == b,
        }
    }

    pub fn maybe(&self, a: Option<ExprId>, b: Option<ExprId>) -> bool {
        match (a, b) {
            (Some(a), Some(b)) => self.exprs(a, b),
            (None, None) => true,
            _ => false,
        }
    }

    pub fn exprs(&self, a: ExprId, b: ExprId) -> bool {
        use ExprKind as K;
        let (a, b) = (self.cx.peel_blocks(a), self.cx.peel_blocks(b));
        if self.cx.span(a).ctxt != self.cx.span(b).ctxt
            && self.cx.span(a).ctxt.outer_expn().data().name
                != self.cx.span(b).ctxt.outer_expn().data().name
        {
            return false;
        }
        match (self.cx.kind(a), self.cx.kind(b)) {
            (K::Lit(x), K::Lit(y)) => (x.kind, x.symbol, x.suffix) == (y.kind, y.symbol, y.suffix),
            (K::Path(x), K::Path(y)) => self.qpaths(x, y),
            (K::Unary(o, x), K::Unary(p, y)) => o == p && self.exprs(*x, *y),
            (K::Binary(o, x1, x2), K::Binary(p, y1, y2)) => {
                o == p && self.exprs(*x1, *y1) && self.exprs(*x2, *y2)
                    || o.is_comparison()
                        && crate::rules::operators::mirror(*o) == *p
                        && self.cx.is_pure(*x1)
                        && self.cx.is_pure(*x2)
                        && self.exprs(*x1, *y2)
                        && self.exprs(*x2, *y1)
            }
            (K::AssignOp(o, x1, x2), K::AssignOp(p, y1, y2)) => {
                self.effects && o == p && self.exprs(*x1, *y1) && self.exprs(*x2, *y2)
            }
            (K::Assign(x1, x2), K::Assign(y1, y2)) => {
                self.effects && self.exprs(*x1, *y1) && self.exprs(*x2, *y2)
            }
            (K::Field(x, f), K::Field(y, g)) => f.name == g.name && self.exprs(*x, *y),
            (K::Index(x1, x2, _), K::Index(y1, y2, _)) => {
                self.exprs(*x1, *y1) && self.exprs(*x2, *y2)
            }
            (K::AddrOf(k, m, x), K::AddrOf(l, n, y)) => k == l && m == n && self.exprs(*x, *y),
            (K::Cast(x, t), K::Cast(y, u)) => self.types(t, u) && self.exprs(*x, *y),
            (K::Tuple(x), K::Tuple(y)) | (K::Array(x), K::Array(y)) => self.all(x, y),
            (K::Call(f, x), K::Call(g, y)) => {
                let is_ctor = matches!(self.cx.path_res(*f), Some(Res::Def(DefKind::Ctor(..), _)));
                (self.effects || is_ctor) && self.exprs(*f, *g) && self.all(x, y)
            }
            (
                K::MethodCall {
                    receiver: x,
                    segment: s,
                    args: v,
                },
                K::MethodCall {
                    receiver: y,
                    segment: t,
                    args: w,
                },
            ) => {
                self.effects
                    && s.ident.name == t.ident.name
                    && s.args.is_none()
                    && t.args.is_none()
                    && self.exprs(*x, *y)
                    && self.all(v, w)
            }
            (
                K::If {
                    cond: c,
                    then: t,
                    els: e,
                },
                K::If {
                    cond: d,
                    then: u,
                    els: f,
                },
            ) => self.exprs(*c, *d) && self.exprs(*t, *u) && self.maybe(*e, *f),
            (K::Let { pat: p, init: x }, K::Let { pat: q, init: y }) => {
                self.exprs(*x, *y) && self.pats(*p, *q)
            }
            (K::Block(x, None), K::Block(y, None)) => self.blocks(x, y),
            (
                K::Match {
                    scrutinee: x,
                    arms: v,
                    source: s,
                },
                K::Match {
                    scrutinee: y,
                    arms: w,
                    source: t,
                },
            ) => {
                s == t
                    && *s != MatchSource::ForLoop
                    && v.len() == w.len()
                    && self.exprs(*x, *y)
                    && v.iter().zip(w).all(|(a, b)| {
                        self.pats(a.pat, b.pat)
                            && self.maybe(a.guard, b.guard)
                            && self.exprs(a.body, b.body)
                    })
            }
            (
                K::Loop {
                    body: x,
                    source: s,
                    id: i,
                    ..
                },
                K::Loop {
                    body: y,
                    source: t,
                    id: j,
                    ..
                },
            ) => {
                self.loops.borrow_mut().push((*i, *j));
                s == t && self.blocks(x, y)
            }
            (K::Return(x), K::Return(y)) => self.effects && self.maybe(*x, *y),
            (
                K::Break {
                    target: t,
                    value: x,
                },
                K::Break {
                    target: u,
                    value: y,
                },
            ) => self.targets(t, u) && self.maybe(*x, *y),
            (K::Continue { target: t }, K::Continue { target: u }) => self.targets(t, u),
            (
                K::Struct {
                    path: p,
                    fields: f,
                    tail: s,
                },
                K::Struct {
                    path: q,
                    fields: g,
                    tail: t,
                },
            ) => {
                let tails = match (s, t) {
                    (StructTail::Base(x), StructTail::Base(y)) => self.exprs(*x, *y),
                    (StructTail::None, StructTail::None) => true,
                    _ => false,
                };
                tails
                    && self.qpaths(p, q)
                    && f.len() == g.len()
                    && f.iter()
                        .zip(g)
                        .all(|(f, g)| f.name.name == g.name.name && self.exprs(f.expr, g.expr))
            }
            (K::FormatArgs(x), K::FormatArgs(y)) => {
                let pieces = |args: &FormatArgs| format!("{:?}", args.template);
                pieces(x) == pieces(y) && self.all(&x.args, &y.args)
            }
            (K::Closure(x), K::Closure(y)) => {
                let (x, y) = (
                    &self.cx.body.closures[x.index()],
                    &self.cx.body.closures[y.index()],
                );
                self.effects
                    && x.kind == y.kind
                    && x.by_move == y.by_move
                    && x.params.len() == y.params.len()
                    && x.params
                        .iter()
                        .zip(&y.params)
                        .all(|(p, q)| self.pats(p.0, q.0))
                    && self.exprs(x.body, y.body)
            }
            _ => false,
        }
    }

    pub fn blocks(&self, a: &Block, b: &Block) -> bool {
        a.scope.is_none()
            && b.scope.is_none()
            && a.unsafe_ == b.unsafe_
            && a.stmts.len() == b.stmts.len()
            && a.stmts.iter().zip(&b.stmts).all(|(a, b)| self.stmts(a, b))
            && self.maybe(a.tail, b.tail)
    }

    pub fn stmts(&self, a: &Stmt, b: &Stmt) -> bool {
        match (&a.kind, &b.kind) {
            (
                StmtKind::Let {
                    pat: p,
                    ty: t,
                    init: x,
                    els: e,
                    ..
                },
                StmtKind::Let {
                    pat: q,
                    ty: u,
                    init: y,
                    els: f,
                    ..
                },
            ) => {
                let types = match (t, u) {
                    (Some(t), Some(u)) => self.types(t, u),
                    (None, None) => true,
                    _ => false,
                };
                let els = match (e, f) {
                    (Some(e), Some(f)) => self.blocks(e, f),
                    (None, None) => true,
                    _ => false,
                };
                types && els && self.maybe(*x, *y) && self.pats(*p, *q)
            }
            (StmtKind::Expr(x), StmtKind::Expr(y)) => a.semi == b.semi && self.exprs(*x, *y),
            _ => false,
        }
    }

    pub fn pats(&self, a: PatId, b: PatId) -> bool {
        use PatKind as P;
        let all = |a: &[PatId], b: &[PatId]| {
            a.len() == b.len() && a.iter().zip(b).all(|(&a, &b)| self.pats(a, b))
        };
        match (self.cx.pat(a), self.cx.pat(b)) {
            (P::Wild, P::Wild) => true,
            (
                P::Binding {
                    mode: m,
                    local: x,
                    sub: s,
                },
                P::Binding {
                    mode: n,
                    local: y,
                    sub: t,
                },
            ) => {
                let names = |local: &LocalId| self.cx.body.local(*local).name.name;
                let subs = match (s, t) {
                    (Some(s), Some(t)) => self.pats(*s, *t),
                    (None, None) => true,
                    _ => false,
                };
                self.bound.borrow_mut().push((*x, *y));
                let same_types =
                    self.cx.types.local_tys[x.index()] == self.cx.types.local_tys[y.index()];
                m == n && subs && names(x) == names(y) && same_types
            }
            (
                P::Struct {
                    path: p,
                    fields: f,
                    rest: r,
                },
                P::Struct {
                    path: q,
                    fields: g,
                    rest: s,
                },
            ) => {
                r == s
                    && self.qpaths(p, q)
                    && f.len() == g.len()
                    && f.iter()
                        .zip(g)
                        .all(|(f, g)| f.name.name == g.name.name && self.pats(f.pat, g.pat))
            }
            (
                P::TupleStruct {
                    path: p,
                    pats: v,
                    rest: r,
                },
                P::TupleStruct {
                    path: q,
                    pats: w,
                    rest: s,
                },
            ) => r == s && self.qpaths(p, q) && all(v, w),
            (P::Tuple { pats: v, rest: r }, P::Tuple { pats: w, rest: s }) => r == s && all(v, w),
            (P::Path(p), P::Path(q)) => self.qpaths(p, q),
            (P::Lit(x), P::Lit(y)) => self.exprs(*x, *y),
            (P::Ref(p, m), P::Ref(q, n)) => m == n && self.pats(*p, *q),
            (P::Box(p), P::Box(q)) => self.pats(*p, *q),
            (P::Or(v), P::Or(w)) => all(v, w),
            (
                P::Range {
                    lo: a,
                    hi: b,
                    end: e,
                },
                P::Range {
                    lo: c,
                    hi: d,
                    end: f,
                },
            ) => e == f && self.maybe(*a, *c) && self.maybe(*b, *d),
            (
                P::Slice {
                    before: a,
                    rest: r,
                    after: b,
                    has_rest: h,
                },
                P::Slice {
                    before: c,
                    rest: s,
                    after: d,
                    has_rest: i,
                },
            ) => {
                h == i
                    && all(a, c)
                    && all(b, d)
                    && match (r, s) {
                        (Some(r), Some(s)) => self.pats(*r, *s),
                        (None, None) => true,
                        _ => false,
                    }
            }
            _ => false,
        }
    }

    fn qpaths(&self, a: &QPath, b: &QPath) -> bool {
        match (a, b) {
            (QPath::Resolved(s, a), QPath::Resolved(t, b)) => {
                let selves = match (s, t) {
                    (Some(s), Some(t)) => self.types(s, t),
                    (None, None) => true,
                    _ => false,
                };
                let args = |a: &Path, b: &Path| {
                    a.segments.len() == b.segments.len()
                        && a.segments
                            .iter()
                            .zip(&b.segments)
                            .all(|(a, b)| self.segments(a, b))
                };
                match (a.res, b.res) {
                    (Res::Local(a), Res::Local(b)) => {
                        a == b || self.bound.borrow().contains(&(LocalId(a), LocalId(b)))
                    }
                    (Res::Err, _) => false,
                    (x, y) => {
                        let plain = |path: &Path| path.segments.iter().all(|s| s.args.is_none());
                        selves && x == y && (args(a, b) || (plain(a) && plain(b)))
                    }
                }
            }
            (QPath::TypeRelative(t, s), QPath::TypeRelative(u, r)) => {
                self.types(t, u) && self.segments(s, r)
            }
            (QPath::LangItem(a, _), QPath::LangItem(b, _)) => a == b,
            _ => false,
        }
    }

    fn segments(&self, a: &PathSegment, b: &PathSegment) -> bool {
        a.ident.name == b.ident.name
            && match (&a.args, &b.args) {
                (None, None) => true,
                (Some(a), Some(b)) => {
                    a.constraints.is_empty()
                        && b.constraints.is_empty()
                        && a.args.len() == b.args.len()
                        && a.args.iter().zip(&b.args).all(|pair| match pair {
                            (GenericArg::Type(a), GenericArg::Type(b)) => self.types(a, b),
                            (GenericArg::Infer, GenericArg::Infer) => true,
                            _ => false,
                        })
                }
                _ => false,
            }
    }

    pub fn types(&self, a: &Ty, b: &Ty) -> bool {
        match (&a.kind, &b.kind) {
            (TyKind::Path(a), TyKind::Path(b)) => self.qpaths(a, b),
            (TyKind::Ref(_, m, a), TyKind::Ref(_, n, b)) => m == n && self.types(a, b),
            (TyKind::Ptr(m, a), TyKind::Ptr(n, b)) => m == n && self.types(a, b),
            (TyKind::Slice(a), TyKind::Slice(b)) => self.types(a, b),
            (TyKind::Tup(a), TyKind::Tup(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| self.types(a, b))
            }
            (TyKind::Never, TyKind::Never) | (TyKind::Infer, TyKind::Infer) => true,
            _ => false,
        }
    }
}
