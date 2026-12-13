//! Test entry points are generated after item macros, separately for each
//! producer. Dependencies do not inherit the consumer's `cfg(test)`.
use crate::cfg::{attr_item, attr_str_value};
use crate::{CrateNum, DefId, DefKind, FragmentKind, ItemNode, Ns, Res, Resolver, ScopeId, Vis};
use urc_span::hygiene::ExpnId;
use urc_span::{Diag, Ident, Span, Symbol, kw};
use urc_syntax::ast::{self, ItemKind};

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

// Each wrapper runs in the isolated child. Upstream std reports its panic
// through the same pipe as the bundled panic handler.
const UPSTREAM_HOOK: &str = r#"
use crate::__urc_test_std as std;
pub(crate) fn install_hook() {
    std::panic::set_hook(std::boxed::Box::new(|info| {
        match info.payload_as_str() {
            Some(message) => { record_panic(Some(core::format_args!("{message}"))); }
            None => { record_panic(None); }
        }
    }));
}
"#;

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
                .filter_map(|(index, def)| {
                    if def.krate != self.current_krate {
                        return None;
                    }
                    let ItemNode::Item(item) = &self.nodes[index] else {
                        return None;
                    };
                    if item.attrs.iter().any(|a| named(a, "bench")) {
                        self.sess.dcx.emit(
                            Diag::error("native #[bench] execution is not implemented")
                                .span(item.span, ""),
                        );
                    }
                    if !item.attrs.iter().any(|a| named(a, "test")) {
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
            let (driver, setup) =
                if !bundled && let Some(source) = self.sess.opts.upstream_test_driver {
                    self.generated(
                        root,
                        &format!("mod __urc_test_driver {{ {source}\n{UPSTREAM_HOOK} }}"),
                        Span::DUMMY,
                    );
                    (
                        "crate::__urc_test_driver",
                        "crate::__urc_test_driver::install_hook();",
                    )
                } else {
                    ("crate::__urc_test_std::__urc_test", "")
                };
            let mut descriptions = String::new();
            for (index, (def, item)) in tests.into_iter().enumerate() {
                let ItemKind::Fn(function) = &item.kind else {
                    self.sess
                        .dcx
                        .emit(Diag::error("#[test] requires a free function").span(item.span, ""));
                    continue;
                };
                if !function.sig.decl.inputs.is_empty()
                    || !function.generics.params.is_empty()
                    || function.sig.header.coroutine_kind.is_some()
                    || matches!(function.sig.header.safety, ast::Safety::Unsafe(_))
                {
                    self.sess.dcx.emit(Diag::error("test functions must be safe, synchronous and have no arguments or generic parameters").span(item.span,""));
                    continue;
                }
                let module = self.parent_module(def);
                let wrapper = format!("__urc_test_call_{index}");
                self.generated(
                    module,
                    &format!(
                        "pub(crate) fn {wrapper}() -> i32 {{ {setup} {driver}::outcome(r#{}()) }}",
                        item.ident.as_str()
                    ),
                    item.span,
                );
                let symbol = Symbol::intern(&wrapper);
                let Some(binding) = self.modules[&module]
                    .resolutions
                    .get(&(symbol, Ns::Value, urc_span::SyntaxContext::ROOT))
                    .cloned()
                else {
                    continue;
                };
                let alias = format!("__urc_test_alias_{index}");
                self.define_def(
                    root,
                    Ident::new(Symbol::intern(&alias), item.span),
                    Ns::Value,
                    binding.res,
                    Vis::Restricted(root),
                );
                let path = self.def_path_str(def);
                let name = path.split_once("::").map_or(path.as_str(), |(_, p)| p);
                let ignored = item.attrs.iter().any(|a| named(a, "ignore"));
                let panic_attr = item.attrs.iter().find(|a| named(a, "should_panic"));
                let expected = panic_attr.and_then(|attr| match &attr_item(attr)?.args {
                    ast::AttrArgs::Delimited(args) => args
                        .tokens
                        .tokens()
                        .iter()
                        .find(|t| {
                            matches!(
                                t.kind,
                                urc_syntax::token::TokenKind::Literal(
                                    urc_syntax::token::LitKind::Str
                                        | urc_syntax::token::LitKind::StrRaw(_)
                                )
                            )
                        })
                        .map(|t| t.sym.as_str().to_string()),
                    _ => attr_str_value(attr).map(|s| s.as_str().to_string()),
                });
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
            if let Some(binding) = self.modules[&root].resolutions.get(&(
                Symbol::intern("__urc_test_main"),
                Ns::Value,
                urc_span::SyntaxContext::ROOT,
            )) && let Res::Def(DefKind::Fn, entry) = binding.res
            {
                self.test_harnesses.insert(root, entry);
            }
        }
        self.current_krate = previous;
        true
    }
    fn generated(&mut self, module: DefId, source: &str, span: Span) {
        self.collect_fragment(
            crate::expand::tokens_of(source, span),
            FragmentKind::Items,
            module,
            ScopeId::EMPTY,
            ExpnId::ROOT,
            self.edition_of(module),
            span,
            None,
        );
    }
}
