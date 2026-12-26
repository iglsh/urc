//! Test entry points are generated after item macros, separately for each
//! producer. Dependencies do not inherit the consumer's `cfg(test)`.
use crate::cfg::attr_item;
use crate::paths::Lookup;
use crate::{CrateNum, DefId, DefKind, FragmentKind, ItemNode, Ns, Res, Resolver, ScopeId, Vis};
use urc_span::hygiene::ExpnId;
use urc_span::session::PanicStrategy;
use urc_span::{Diag, Ident, Span, Symbol, kw};
use urc_syntax::ast::{self, ItemKind};
use urc_syntax::token::{LitKind, TokenKind};

pub(crate) fn named(attr: &ast::Attribute, name: &str) -> bool {
    attr_item(attr).is_some_and(|a| {
        let segments = a.path.segments.as_slice();
        let absolute = segments
            .first()
            .is_some_and(|s| s.ident.name == kw::PathRoot);
        let segments = if absolute { &segments[1..] } else { segments };
        ((!absolute && segments.len() == 1)
            || segments
                .first()
                .is_some_and(|s| matches!(s.ident.as_str(), "core" | "std")))
            && segments.last().is_some_and(|s| s.ident.as_str() == name)
    })
}
fn quoted(text: &str) -> String {
    format!("\"{}\"", crate::macros::builtin::escape_str(text))
}

/// `text` of `#[attr = "text"]` or `#[attr(expected = "text")]`.
fn string_argument(attr: &ast::Attribute) -> Option<String> {
    let (text, raw) = match &attr_item(attr)?.args {
        ast::AttrArgs::Delimited(args) => args.tokens.tokens().iter().find_map(|token| match token
            .kind
        {
            TokenKind::Literal(LitKind::Str) => Some((token.sym, false)),
            TokenKind::Literal(LitKind::StrRaw(_)) => Some((token.sym, true)),
            _ => None,
        }),
        ast::AttrArgs::Eq(_, value) => match &value.kind {
            ast::ExprKind::Lit(literal) => match literal.kind {
                LitKind::Str => Some((literal.symbol, false)),
                LitKind::StrRaw(_) => Some((literal.symbol, true)),
                _ => None,
            },
            _ => None,
        },
        ast::AttrArgs::Empty => None,
    }?;
    crate::macros::builtin::unescape_str(text.as_str(), raw)
}

impl Resolver<'_> {
    pub(crate) fn inject_test_harnesses(&mut self) -> bool {
        let roots: Vec<_> = self
            .crate_roots
            .iter()
            .copied()
            .filter(|root| {
                let krate = self.defs[root.0 as usize].krate;
                self.checked_crates.contains(&krate)
                    && if krate == CrateNum::LOCAL {
                        self.sess.opts.test
                    } else {
                        self.crate_cfgs
                            .get(&krate)
                            .is_some_and(|cfg| cfg.contains(&(Symbol::intern("test"), None)))
                    }
            })
            .collect();
        if roots.is_empty() {
            return false;
        }
        let previous = self.current_krate;
        for root in roots {
            self.current_krate = self.defs[root.0 as usize].krate;
            let tests: Vec<_> = self
                .defs
                .iter()
                .enumerate()
                .skip(self.base.defs)
                .filter_map(|(index, def)| {
                    if def.krate != self.current_krate {
                        return None;
                    }
                    let ItemNode::Item(item) = &self.nodes[index] else {
                        return None;
                    };
                    // Those in bodies can't be named from out here: rustc only warns.
                    let parent = def.parent?;
                    if self.defs[parent.0 as usize].kind != DefKind::Mod {
                        return None;
                    }
                    if !item
                        .attrs
                        .iter()
                        .any(|a| named(a, "test") || named(a, "bench"))
                    {
                        return None;
                    }
                    Some((DefId(index as u32), item.clone()))
                })
                .collect();
            self.generated(root, "extern crate std as __urc_test_std;", Span::DUMMY);
            let bundled = self
                .extern_crate_for(Symbol::intern("std"), root)
                .and_then(|std| self.modules.get(&std))
                .is_some_and(|module| {
                    module.resolutions.contains_key(&(
                        Symbol::intern("__urc_test"),
                        Ns::Type,
                        urc_span::SyntaxContext::ROOT,
                    ))
                });
            if !bundled {
                self.libtest_harness(root, tests);
                continue;
            }
            let driver = "crate::__urc_test_std::__urc_test";
            let mut descriptions = String::new();
            for (index, (def, item)) in tests.into_iter().enumerate() {
                if item.attrs.iter().any(|a| named(a, "bench")) {
                    self.sess.dcx.emit(
                        Diag::error("the bundled standard library can't run #[bench] functions")
                            .span(item.span, ""),
                    );
                    continue;
                }
                let ItemKind::Fn(function) = &item.kind else {
                    self.sess
                        .dcx
                        .emit(Diag::error("#[test] requires a free function").span(item.span, ""));
                    continue;
                };
                if !self.testable(&item, function, 0) {
                    continue;
                }
                let module = self.parent_module(def);
                let wrapper = format!("__urc_test_call_{index}");
                self.generated(
                    module,
                    &format!(
                        "pub(crate) fn {wrapper}() -> i32 {{ {driver}::outcome(r#{}()) }}",
                        item.ident.as_str()
                    ),
                    item.span,
                );
                let alias = format!("__urc_test_alias_{index}");
                if !self.root_alias(root, module, &wrapper, &alias, item.span) {
                    continue;
                }
                let path = self.def_path_str(def);
                let name = path.split_once("::").map_or(path.as_str(), |(_, p)| p);
                let ignored = item.attrs.iter().any(|a| named(a, "ignore"));
                let panic_attr = item.attrs.iter().find(|a| named(a, "should_panic"));
                let expected = panic_attr.and_then(string_argument);
                let expected = expected.map_or_else(
                    || "crate::__urc_test_std::option::Option::None".to_owned(),
                    |s| {
                        format!(
                            "crate::__urc_test_std::option::Option::Some({})",
                            quoted(&s)
                        )
                    },
                );
                descriptions.push_str(&format!("{driver}::Test {{ name:{}, function:{alias}, ignored:{ignored}, should_panic:{}, expected:{expected} }},",quoted(name),panic_attr.is_some()));
            }
            self.generated(
                root,
                &format!("fn __urc_test_main() {{ {driver}::run(&[{descriptions}]); }}"),
                Span::DUMMY,
            );
            self.set_test_entry(root);
        }
        self.current_krate = previous;
        true
    }
    /// What rustc generates: a description of each test, next to it, and an entry point that
    /// hands them to the toolchain's libtest.
    fn libtest_harness(&mut self, root: DefId, tests: Vec<(DefId, Box<ast::Item>)>) {
        let Some(libtest) = self.libtest() else {
            let error = Diag::error("can't find crate for `test`").code("E0463");
            self.sess.dcx.emit(error);
            return;
        };
        self.define_def(
            root,
            Ident::new(Symbol::intern("__urc_test"), Span::DUMMY),
            Ns::Type,
            Res::Def(DefKind::Mod, libtest),
            Vis::Restricted(root),
        );
        // libtest searches them by name.
        let mut tests: Vec<_> = tests
            .into_iter()
            .map(|(def, item)| {
                let path = self.def_path_str(def);
                let modern = self.edition_of(def) >= urc_span::Edition::E2018;
                let name: Vec<_> = path
                    .split("::")
                    .skip(1)
                    .map(|name| {
                        let raw = Symbol::intern(name).is_reserved(modern);
                        format!("{}{name}", if raw { "r#" } else { "" })
                    })
                    .collect();
                (name.join("::"), def, item)
            })
            .collect();
        tests.sort_by(|a, b| a.0.cmp(&b.0));
        let mut descriptions = String::new();
        for (index, (name, def, item)) in tests.into_iter().enumerate() {
            let ItemKind::Fn(function) = &item.kind else {
                self.sess.dcx.emit(
                    Diag::error("the `#[test]` attribute may only be used on a free function")
                        .span(item.span, ""),
                );
                continue;
            };
            let bench = item.attrs.iter().any(|a| named(a, "bench"));
            if !self.testable(&item, function, usize::from(bench)) {
                continue;
            }
            let function = format!("r#{}", item.ident.as_str());
            let call = if bench {
                format!("StaticBenchFn(|b| crate::__urc_test::assert_test_result({function}(b)))")
            } else {
                format!("StaticTestFn(|| crate::__urc_test::assert_test_result({function}()))")
            };
            let ignore = item.attrs.iter().find(|a| named(a, "ignore"));
            let message = ignore.and_then(string_argument).map_or_else(
                || "None".to_owned(),
                |message| format!("Some({})", quoted(&message)),
            );
            let should_panic = match item.attrs.iter().find(|a| named(a, "should_panic")) {
                None => "No".to_owned(),
                Some(attr) => string_argument(attr).map_or_else(
                    || "Yes".to_owned(),
                    |expected| format!("YesWithMessage({})", quoted(&expected)),
                ),
            };
            let map = urc_span::source_map();
            let (mut file, mut lines) = (String::new(), [(0, 0); 2]);
            if let Some(source) = map.file_of(item.ident.span.lo) {
                file.clone_from(&source.name);
                lines = [item.ident.span.lo, item.ident.span.hi].map(|at| source.line_col(at));
            }
            let [(start_line, start_col), (end_line, end_col)] = lines;
            let test_type = match file.split('/').next() {
                Some("src") => "UnitTest",
                Some("tests") => "IntegrationTest",
                _ => "Unknown",
            };
            let module = self.parent_module(def);
            let constant = format!("__URC_TEST_{index}");
            self.generated(
                module,
                &format!(
                    "pub(crate) const {constant}: crate::__urc_test::TestDescAndFn = \
                     crate::__urc_test::TestDescAndFn {{ \
                     desc: crate::__urc_test::TestDesc {{ \
                     name: crate::__urc_test::StaticTestName({}), \
                     ignore: {}, \
                     ignore_message: crate::__urc_test_std::option::Option::{message}, \
                     source_file: {}, \
                     start_line: {start_line}, start_col: {start_col}, \
                     end_line: {end_line}, end_col: {end_col}, \
                     should_panic: crate::__urc_test::ShouldPanic::{should_panic}, \
                     compile_fail: false, no_run: false, \
                     test_type: crate::__urc_test::TestType::{test_type} }}, \
                     testfn: crate::__urc_test::{call} }};",
                    quoted(&name),
                    ignore.is_some(),
                    quoted(&file),
                ),
                item.span,
            );
            let alias = format!("__URC_TEST_ALIAS_{index}");
            if self.root_alias(root, module, &constant, &alias, item.span) {
                descriptions.push_str(&format!("&{alias},"));
            }
        }
        // Newer libtests read the arguments themselves and hand back the exit code.
        let returns_code = matches!(
            self.lookup_in_module(libtest, Symbol::intern("test_main_env_args"), Ns::Value),
            Lookup::Found(_)
        );
        let (runner, result) = if returns_code {
            ("test_main_env_args", "crate::__urc_test::ExitCode")
        } else {
            ("test_main_static", "()")
        };
        let abort = match self.sess.opts.panic {
            PanicStrategy::Abort => "_abort",
            PanicStrategy::Unwind => "",
        };
        self.generated(
            root,
            &format!(
                "fn __urc_test_main() -> {result} {{ \
                 crate::__urc_test::{runner}{abort}(&[{descriptions}]) }}"
            ),
            Span::DUMMY,
        );
        self.set_test_entry(root);
    }
    fn testable(&self, item: &ast::Item, function: &ast::Fn, parameters: usize) -> bool {
        let header = &function.sig.header;
        let message = if header.coroutine_kind.is_some() {
            "async functions cannot be used for tests"
        } else if matches!(header.safety, ast::Safety::Unsafe(_)) {
            "unsafe functions cannot be used for tests"
        } else if parameters == 0 && !function.sig.decl.inputs.is_empty() {
            "functions used as tests can not have any arguments"
        } else if function.sig.decl.inputs.len() != parameters {
            "functions used as benches must have signature `fn(&mut Bencher) -> impl Termination`"
        } else if function
            .generics
            .params
            .iter()
            .any(|param| !matches!(param.kind, ast::GenericParamKind::Lifetime))
        {
            "functions used as tests can not have any non-lifetime generic parameters"
        } else {
            return true;
        };
        self.sess.dcx.emit(Diag::error(message).span(item.span, ""));
        false
    }
    /// Makes the generated value `name` of `module` known to the crate root as `alias`.
    fn root_alias(
        &mut self,
        root: DefId,
        module: DefId,
        name: &str,
        alias: &str,
        span: Span,
    ) -> bool {
        let Some(binding) = self.modules[&module]
            .resolutions
            .get(&(
                Symbol::intern(name),
                Ns::Value,
                urc_span::SyntaxContext::ROOT,
            ))
            .cloned()
        else {
            return false;
        };
        self.define_def(
            root,
            Ident::new(Symbol::intern(alias), span),
            Ns::Value,
            binding.res,
            Vis::Restricted(root),
        );
        true
    }
    fn set_test_entry(&mut self, root: DefId) {
        if let Some(binding) = self.modules[&root].resolutions.get(&(
            Symbol::intern("__urc_test_main"),
            Ns::Value,
            urc_span::SyntaxContext::ROOT,
        )) && let Res::Def(DefKind::Fn, entry) = binding.res
        {
            self.test_harnesses.insert(root, entry);
        }
    }
    pub(crate) fn generated(&mut self, module: DefId, source: &str, span: Span) {
        self.collect_fragment(
            crate::expand::tokens_of(source, span),
            FragmentKind::Items,
            module,
            ScopeId::EMPTY,
            ExpnId::ROOT,
            self.edition_of(module),
            span,
            crate::expand::MadeFrom::Call,
        );
    }
}
