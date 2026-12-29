//! The pass over the expanded syntax tree: it finds out which lint levels hold where, and runs
//! the rules that go by how code is written.

use crate::Inputs;
use crate::attrs;
use crate::diag::{Applicability, Finding, Report};
use crate::lint::levels::{Levels, Msrv, SetId, Source};
use crate::lint::{self, Level, LintId};
use crate::rules;
use urc_resolve::{CrateNum, DefId, DefKind, ItemNode, Resolver};
use urc_span::{Edition, FxHashMap, Span, Symbol, source_map};
use urc_syntax::ast::*;

pub struct EarlyCx<'a> {
    pub inputs: &'a Inputs<'a>,
    pub r: &'a Resolver<'a>,
    pub levels: Levels,
    pub reports: Vec<Report>,
    pub set: SetId,
    /// The item being looked at.
    pub def: DefId,
    pub in_test: bool,
    /// How deep the walk is in bodies: 0 outside of them.
    pub in_body: u32,
    /// The expressions around the one being looked at, innermost last.
    pub around: Vec<*const Expr>,
    /// The labels around.
    pub scopes: Vec<rules::Scope>,
    uses: FxHashMap<DefId, Vec<&'a Item>>,
}

/// Where a function is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FnPlace {
    Free,
    Trait,
    Impl { of_trait: bool },
    Foreign,
}

impl<'a> EarlyCx<'a> {
    pub fn new(inputs: &'a Inputs<'a>, levels: Levels) -> Self {
        let mut uses: FxHashMap<DefId, Vec<&Item>> = FxHashMap::default();
        for (module, item) in &inputs.resolver.uses {
            if inputs.resolver.def(*module).krate == inputs.krate {
                uses.entry(*module).or_default().push(item);
            }
        }
        EarlyCx {
            inputs,
            r: inputs.resolver,
            levels,
            reports: Vec::new(),
            set: Levels::ROOT,
            def: inputs.root,
            in_test: false,
            in_body: 0,
            around: Vec::new(),
            scopes: Vec::new(),
            uses,
        }
    }

    pub fn is_on(&self, lint: LintId) -> bool {
        !self.levels.is_silent(lint) && self.levels.is_on(self.set, lint)
    }

    pub fn msrv(&self, major: u32, minor: u32) -> bool {
        self.levels
            .msrv(self.set)
            .is_none_or(|msrv| msrv >= Msrv(major, minor))
    }

    pub fn emit(&mut self, finding: Finding) {
        if self.levels.is_silent(finding.lint) || !crate::is_reportable(self.inputs, finding.span) {
            return;
        }
        if let Some(level) = self.levels.report(self.set, finding.lint) {
            self.reports.push(Report { finding, level });
        }
    }

    pub fn text(&self, span: Span) -> &'static str {
        urc_span::source_map().snippet(span).unwrap_or_default()
    }

    pub fn item_of(&self, def: DefId) -> Option<&'a Item> {
        match &self.r.nodes[def.0 as usize] {
            ItemNode::Item(item) => Some(item),
            _ => None,
        }
    }

    /// Reports that something should be written another way.
    pub fn replace(
        &mut self,
        lint: LintId,
        span: Span,
        message: &str,
        help: &str,
        text: impl Into<String>,
    ) {
        self.emit(Finding::new(lint, span, message).suggest(
            help,
            span,
            text,
            Applicability::Exact,
        ));
    }

    /// Runs `f` with the levels that these attributes set.
    fn with<R>(
        &mut self,
        attributes: &[Attribute],
        span: Span,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let before = (self.set, self.in_test);
        self.enter(attributes);
        self.in_test |= attrs::is_test(attributes);
        if self.set != before.0 {
            self.levels.record_node(span, self.set);
        }
        let result = f(self);
        (self.set, self.in_test) = before;
        result
    }

    /// Makes a set for what's inside, if the attributes say something about lints.
    fn enter(&mut self, attributes: &[Attribute]) {
        let outer = self.set;
        for attribute in attributes {
            let AttrKind::Normal(item) = &attribute.kind else {
                continue;
            };
            let name = item.path.segments[0].ident.as_str();
            if name == "clippy" {
                if attrs::path(attribute).as_deref() == Some("clippy::msrv")
                    && let Some(msrv) =
                        attrs::value(attribute).and_then(|v| Msrv::parse(v.as_str()))
                {
                    if self.set == outer {
                        self.set = self.levels.child(outer);
                    }
                    self.levels.set_msrv(self.set, msrv);
                }
                continue;
            }
            if item.path.segments.len() != 1 {
                continue;
            }
            let Some(level) = Level::parse(name).filter(|level| *level != Level::ForceWarn) else {
                continue;
            };
            let mut names = attrs::list(attribute);
            let reason = names.iter().position(|meta| meta.path == "reason");
            let reason: Option<Symbol> = reason.and_then(|at| names.remove(at).value);
            for meta in names {
                if self.set == outer {
                    self.set = self.levels.child(outer);
                }
                let source = Source::Attribute(meta.span, meta.path.clone(), reason);
                let is_known = self.levels.set(self.set, level, &meta.path, source, reason);
                let tool = meta.path.split_once("::").map(|(tool, _)| tool);
                if !is_known
                    && meta.path != "unknown_lints"
                    && matches!(tool, None | Some("clippy"))
                {
                    self.emit(Finding::new(
                        lint::UNKNOWN_LINTS,
                        meta.span,
                        format!("unknown lint: `{}`", meta.path),
                    ));
                }
            }
        }
    }

    /// Goes over the whole crate.
    pub fn check_crate(&mut self) {
        let attributes = self.inputs.attributes;
        self.enter(attributes);
        self.levels.record_def(self.inputs.root, self.set);
        rules::early_crate(self, attributes);
        self.in_test = false;
        self.children(self.inputs.root);
    }

    pub fn edition(&self) -> Edition {
        self.inputs.tcx.hir.edition_of(self.inputs.root)
    }

    /// The whole of the crate's first file.
    pub fn root_file(&self) -> Option<Span> {
        let items = (self.r.children(self.inputs.root).iter()).filter_map(|child| {
            match &self.r.nodes[child.0 as usize] {
                ItemNode::Item(item) => Some(item.span),
                _ => None,
            }
        });
        let mut spans = self
            .inputs
            .attributes
            .iter()
            .map(|attribute| attribute.span)
            .chain(items);
        let span = spans.find(|span| !span.from_expansion())?;
        let file = source_map().file_of(span.lo)?;
        Some(Span {
            lo: file.start,
            hi: file.start + file.src.len() as u32,
            ..span
        })
    }

    fn children(&mut self, parent: DefId) {
        for &child in self.r.children(parent) {
            self.definition(child);
        }
        for item in self.uses.get(&parent).cloned().unwrap_or_default() {
            self.with(&item.attrs, item.span, |cx| {
                rules::early_attributes(cx, &item.attrs, item.span);
                rules::early_item(cx, item);
            });
        }
    }

    fn definition(&mut self, def: DefId) {
        if self.r.def(def).krate != self.inputs.krate {
            return;
        }
        let outer = self.def;
        self.def = def;
        match &self.r.nodes[def.0 as usize] {
            ItemNode::None | ItemNode::DeriveInput(_) => {}
            ItemNode::Item(item) => self.with(&item.attrs, item.span, |cx| {
                cx.record(def);
                cx.item(item);
            }),
            ItemNode::Assoc(item) => self.with(&item.attrs, item.span, |cx| {
                cx.record(def);
                cx.assoc_item(item);
            }),
            ItemNode::Foreign(item) => self.with(&item.attrs, item.span, |cx| {
                cx.record(def);
                rules::early_attributes(cx, &item.attrs, item.span);
                if let ForeignItemKind::Fn(f) = &item.kind {
                    cx.function(f, item.ident, item.span, FnPlace::Foreign);
                }
            }),
        }
        self.def = outer;
    }

    fn record(&mut self, def: DefId) {
        self.levels.record_def(def, self.set);
        if self.in_test {
            self.levels.record_test(def);
        }
    }

    fn item(&mut self, item: &'a Item) {
        rules::early_attributes(self, &item.attrs, item.span);
        rules::early_item(self, item);
        match &item.kind {
            ItemKind::Static(s) => {
                self.ty(&s.ty);
                self.body(s.expr.as_deref());
            }
            ItemKind::Const(c) => {
                self.generics(&c.generics);
                self.ty(&c.ty);
                self.body(c.expr.as_deref());
            }
            ItemKind::Fn(f) => self.function(f, item.ident, item.span, FnPlace::Free),
            ItemKind::TyAlias(t) => {
                self.generics(&t.generics);
                if let Some(ty) = &t.ty {
                    self.ty(ty);
                }
            }
            ItemKind::Enum(def, generics) => {
                self.generics(generics);
                for variant in &def.variants {
                    self.with(&variant.attrs, variant.span, |cx| {
                        rules::early_attributes(cx, &variant.attrs, variant.span);
                        rules::early_variant(cx, variant);
                        cx.fields(&variant.data);
                        if let Some(value) = &variant.disr_expr {
                            cx.body(Some(&value.value));
                        }
                    });
                }
            }
            ItemKind::Struct(data, generics) | ItemKind::Union(data, generics) => {
                self.generics(generics);
                self.fields(data);
            }
            ItemKind::Trait(t) => {
                self.generics(&t.generics);
                self.bounds(&t.bounds);
            }
            ItemKind::Impl(i) => {
                self.generics(&i.generics);
                self.ty(&i.self_ty);
                if let Some(of_trait) = &i.of_trait {
                    self.path(&of_trait.path);
                }
            }
            _ => {}
        }
        self.children(self.def);
        // Items in the bodies of functions, consts and statics.
        self.blocks(self.def);
    }

    /// The items of the blocks in `owner`'s body.
    fn blocks(&mut self, owner: DefId) {
        let Some(blocks) = self.inputs.blocks.get(&owner) else {
            return;
        };
        for &block in blocks {
            self.children(block);
        }
    }

    fn assoc_item(&mut self, item: &'a AssocItem) {
        rules::early_attributes(self, &item.attrs, item.span);
        let place = match self
            .r
            .def(self.def)
            .parent
            .map(|parent| self.r.def_kind(parent))
        {
            Some(DefKind::Impl { of_trait }) => FnPlace::Impl { of_trait },
            _ => FnPlace::Trait,
        };
        rules::early_assoc_item(self, item, place);
        match &item.kind {
            AssocItemKind::Const(c) => {
                self.ty(&c.ty);
                self.body(c.expr.as_deref());
            }
            AssocItemKind::Fn(f) => self.function(f, item.ident, item.span, place),
            AssocItemKind::Type(t) => {
                self.generics(&t.generics);
                if let Some(ty) = &t.ty {
                    self.ty(ty);
                }
            }
            AssocItemKind::MacCall(_) => {}
        }
        self.blocks(self.def);
    }

    fn function(&mut self, f: &'a Fn, name: urc_span::Ident, span: Span, place: FnPlace) {
        rules::early_fn(self, f, name, span, place);
        self.generics(&f.generics);
        self.declaration(&f.sig.decl);
        if let Some(body) = &f.body {
            let around = std::mem::take(&mut self.around);
            self.in_body += 1;
            self.block(body);
            self.in_body -= 1;
            self.around = around;
        }
    }

    fn declaration(&mut self, decl: &'a FnDecl) {
        for param in &decl.inputs {
            self.with(&param.attrs, param.span, |cx| {
                cx.pat(&param.pat);
                cx.ty(&param.ty);
            });
        }
        if let FnRetTy::Ty(ty) = &decl.output {
            self.ty(ty);
        }
    }

    fn fields(&mut self, data: &'a VariantData) {
        for field in data.fields() {
            self.with(&field.attrs, field.span, |cx| {
                rules::early_attributes(cx, &field.attrs, field.span);
                rules::early_field(cx, field);
                cx.ty(&field.ty);
            });
        }
    }

    fn body(&mut self, value: Option<&'a Expr>) {
        if let Some(value) = value {
            let around = std::mem::take(&mut self.around);
            self.in_body += 1;
            self.expr(value);
            self.in_body -= 1;
            self.around = around;
        }
    }

    fn generics(&mut self, generics: &'a Generics) {
        rules::early_generics(self, generics);
        for param in &generics.params {
            self.bounds(&param.bounds);
            match &param.kind {
                GenericParamKind::Type { default: Some(ty) } => self.ty(ty),
                GenericParamKind::Const { ty, .. } => self.ty(ty),
                _ => {}
            }
        }
        for predicate in &generics.where_clause.predicates {
            if let WherePredicateKind::Bound {
                bounded_ty, bounds, ..
            } = &predicate.kind
            {
                self.ty(bounded_ty);
                self.bounds(bounds);
            }
        }
    }

    fn bounds(&mut self, bounds: &'a [GenericBound]) {
        for bound in bounds {
            if let GenericBound::Trait(bound) = bound {
                self.path(&bound.trait_ref.path);
            }
        }
    }

    fn path(&mut self, path: &'a Path) {
        for segment in &path.segments {
            match segment.args.as_deref() {
                Some(GenericArgs::AngleBracketed { args, .. }) => {
                    for arg in args {
                        match arg {
                            AngleBracketedArg::Arg(GenericArg::Type(ty)) => self.ty(ty),
                            AngleBracketedArg::Constraint(constraint) => match &constraint.kind {
                                AssocItemConstraintKind::Equality(Term::Ty(ty)) => self.ty(ty),
                                AssocItemConstraintKind::Bound(bounds) => self.bounds(bounds),
                                _ => {}
                            },
                            _ => {}
                        }
                    }
                }
                Some(GenericArgs::Parenthesized { inputs, output, .. }) => {
                    for ty in inputs {
                        self.ty(ty);
                    }
                    if let FnRetTy::Ty(ty) = output {
                        self.ty(ty);
                    }
                }
                _ => {}
            }
        }
    }

    pub fn ty(&mut self, ty: &'a Ty) {
        rules::early_ty(self, ty);
        match &ty.kind {
            TyKind::Slice(t) | TyKind::Paren(t) | TyKind::Array(t, _) | TyKind::Pat(t, _) => {
                self.ty(t)
            }
            TyKind::Ptr(m) | TyKind::Ref(_, m) | TyKind::PinnedRef(_, m) => self.ty(&m.ty),
            TyKind::BareFn(f) => self.declaration(&f.decl),
            TyKind::Tup(types) => types.iter().for_each(|ty| self.ty(ty)),
            TyKind::Path(_, path) => self.path(path),
            TyKind::TraitObject(bounds, _) | TyKind::ImplTrait(_, bounds) => self.bounds(bounds),
            _ => {}
        }
    }

    fn pat(&mut self, pat: &'a Pat) {
        rules::early_pat(self, pat);
        if self.set != self.base_set() {
            self.levels.record_node(pat.span, self.set);
        }
        match &pat.kind {
            PatKind::Ident(_, _, Some(p))
            | PatKind::Box(p)
            | PatKind::Deref(p)
            | PatKind::Ref(p, _)
            | PatKind::Paren(p) => self.pat(p),
            PatKind::Struct(_, _, fields, _) => {
                for field in fields {
                    self.with(&field.attrs, field.span, |cx| cx.pat(&field.pat));
                }
            }
            PatKind::TupleStruct(_, _, pats)
            | PatKind::Or(pats)
            | PatKind::Tuple(pats)
            | PatKind::Slice(pats) => pats.iter().for_each(|pat| self.pat(pat)),
            PatKind::Expr(e) => self.expr(e),
            PatKind::Range(lo, hi, _) => {
                lo.iter().chain(hi).for_each(|e| self.expr(e));
            }
            PatKind::Guard(p, e) => {
                self.pat(p);
                self.expr(e);
            }
            _ => {}
        }
    }

    /// The levels of the item around.
    fn base_set(&self) -> SetId {
        self.levels.of_def(self.def).unwrap_or(Levels::ROOT)
    }

    pub fn block(&mut self, block: &'a Block) {
        rules::early_block(self, block);
        if self.set != self.base_set() {
            self.levels.record_node(block.span, self.set);
        }
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Let(local) => self.with(&local.attrs, local.span, |cx| {
                    if cx.set != cx.base_set() {
                        cx.levels.record_node(stmt.span, cx.set);
                    }
                    rules::early_attributes(cx, &local.attrs, local.span);
                    rules::early_local(cx, local);
                    cx.pat(&local.pat);
                    if let Some(ty) = &local.ty {
                        cx.ty(ty);
                    }
                    match &local.kind {
                        LocalKind::Decl => {}
                        LocalKind::Init(e) => cx.expr(e),
                        LocalKind::InitElse(e, block) => {
                            cx.expr(e);
                            cx.block(block);
                        }
                    }
                }),
                StmtKind::Expr(e) | StmtKind::Semi(e) => self.expr(e),
                _ => {}
            }
        }
    }

    pub fn expr(&mut self, e: &'a Expr) {
        if e.attrs.is_empty() {
            return self.expr_inside(e);
        }
        self.levels.record_attributes(e.span);
        self.with(&e.attrs, e.span, |cx| {
            rules::early_attributes(cx, &e.attrs, e.span);
            cx.expr_inside(e);
        })
    }

    /// The expression around the one being looked at.
    pub fn parent(&self, up: usize) -> Option<&'a Expr> {
        let at = self.around.len().checked_sub(up + 1)?;
        // SAFETY: they are nodes of the resolver's tree, which is borrowed for `'a`.
        Some(unsafe { &*self.around[at] })
    }

    fn expr_inside(&mut self, e: &'a Expr) {
        if self.set != self.base_set() {
            self.levels.record_node(e.span, self.set);
        }
        match is_mixed(e) {
            true => self.levels.record_mixed(e.span),
            false => rules::early_expr(self, e),
        }
        self.around.push(e);
        rules::jump(e, &mut self.scopes);
        match rules::enter(e) {
            Some(scope) => {
                self.scopes.push(scope);
                self.expr_children(e);
                if let Some(scope) = self.scopes.pop() {
                    rules::leave(self, scope);
                }
            }
            None => self.expr_children(e),
        }
        self.around.pop();
    }

    fn expr_children(&mut self, e: &'a Expr) {
        match &e.kind {
            ExprKind::Array(es) | ExprKind::Tup(es) => es.iter().for_each(|e| self.expr(e)),
            ExprKind::ConstBlock(c) => self.expr(&c.value),
            ExprKind::Call(f, args) => {
                self.expr(f);
                args.iter().for_each(|e| self.expr(e));
            }
            ExprKind::MethodCall(call) => {
                self.expr(&call.receiver);
                call.args.iter().for_each(|e| self.expr(e));
            }
            ExprKind::Binary(_, a, b)
            | ExprKind::Assign(a, b, _)
            | ExprKind::AssignOp(_, a, b)
            | ExprKind::Index(a, b, _) => {
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Unary(_, a)
            | ExprKind::Await(a, _)
            | ExprKind::Use(a, _)
            | ExprKind::Field(a, _)
            | ExprKind::AddrOf(_, _, a)
            | ExprKind::Paren(a)
            | ExprKind::Try(a)
            | ExprKind::Become(a) => self.expr(a),
            ExprKind::Cast(a, ty) | ExprKind::Type(a, ty) => {
                self.expr(a);
                self.ty(ty);
            }
            ExprKind::Let(pat, value, _) => {
                self.pat(pat);
                self.expr(value);
            }
            ExprKind::If(cond, then, els) => {
                self.expr(cond);
                self.block(then);
                if let Some(els) = els {
                    self.expr(els);
                }
            }
            ExprKind::While(cond, body, _) => {
                self.expr(cond);
                self.block(body);
            }
            ExprKind::ForLoop {
                pat, iter, body, ..
            } => {
                self.pat(pat);
                self.expr(iter);
                self.block(body);
            }
            ExprKind::Loop(body, _) | ExprKind::TryBlock(body) | ExprKind::Gen(_, body, _) => {
                self.block(body)
            }
            ExprKind::Block(body, _) => self.block(body),
            ExprKind::Match(scrutinee, arms, _) => {
                self.expr(scrutinee);
                for arm in arms {
                    self.with(&arm.attrs, arm.span, |cx| {
                        cx.pat(&arm.pat);
                        if let Some(guard) = &arm.guard {
                            cx.expr(guard);
                        }
                        if let Some(body) = &arm.body {
                            cx.expr(body);
                        }
                    });
                }
            }
            ExprKind::Closure(c) => {
                self.declaration(&c.fn_decl);
                self.expr(&c.body);
            }
            ExprKind::Range(a, b, _) => a.iter().chain(b).for_each(|e| self.expr(e)),
            ExprKind::Break(_, value)
            | ExprKind::Ret(value)
            | ExprKind::Yield(value)
            | ExprKind::Yeet(value) => value.iter().for_each(|e| self.expr(e)),
            ExprKind::Struct(s) => {
                for field in &s.fields {
                    self.with(&field.attrs, field.span, |cx| cx.expr(&field.expr));
                }
                if let StructRest::Base(base) = &s.rest {
                    self.expr(base);
                }
            }
            ExprKind::Repeat(value, count) => {
                self.expr(value);
                self.expr(&count.value);
            }
            ExprKind::FormatArgs(f) => f.args.iter().for_each(|arg| self.expr(&arg.expr)),
            ExprKind::OffsetOf(ty, _) => self.ty(ty),
            ExprKind::Path(_, path) => self.path(path),
            _ => {}
        }
    }
}

/// Whether a macro put it together from parts that are written elsewhere.
fn is_mixed(e: &Expr) -> bool {
    let token = match &e.kind {
        ExprKind::MethodCall(call) => call.seg.ident.span,
        ExprKind::Binary(op, ..) | ExprKind::AssignOp(op, ..) => op.span,
        ExprKind::Assign(_, _, span) | ExprKind::Index(_, _, span) => *span,
        ExprKind::Field(_, name) => name.span,
        ExprKind::Call(f, args) => {
            let is_whole = args.iter().all(|arg| {
                arg.span.ctxt != e.span.ctxt || e.span.lo <= arg.span.lo && arg.span.hi < e.span.hi
            });
            return !is_whole || f.span.ctxt == e.span.ctxt && f.span.lo != e.span.lo;
        }
        _ => return false,
    };
    token.ctxt != e.span.ctxt
}

/// The definitions that are blocks, by what they are in the body of.
pub fn blocks(r: &Resolver<'_>, krate: CrateNum) -> urc_span::FxHashMap<DefId, Vec<DefId>> {
    let mut blocks: urc_span::FxHashMap<DefId, Vec<DefId>> = Default::default();
    for (index, def) in r.defs.iter().enumerate().skip(r.base.defs) {
        if def.krate == krate
            && def.kind == DefKind::Block
            && let Some(parent) = def.parent
        {
            blocks.entry(parent).or_default().push(DefId(index as u32));
        }
    }
    blocks
}
