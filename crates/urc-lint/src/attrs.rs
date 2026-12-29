//! Reading attributes.

use urc_span::{Span, Symbol};
use urc_syntax::ast::{AttrArgs, AttrKind, Attribute};
use urc_syntax::token::{Delim, LitKind, Token, TokenKind};

/// A part of an attribute's list: `clippy::all`, `reason = "…"`, `test`, `any(…)`.
#[derive(Debug)]
pub struct Meta<'a> {
    /// With `::` between its segments.
    pub path: String,
    pub span: Span,
    /// What follows `=`, if it's a literal.
    pub value: Option<Symbol>,
    pub list: Option<&'a [Token]>,
}

impl Meta<'_> {
    pub fn items(&self) -> Vec<Meta<'_>> {
        self.list.map(metas).unwrap_or_default()
    }
}

/// An attribute's path, as in `clippy::msrv`.
pub fn path(attribute: &Attribute) -> Option<String> {
    let AttrKind::Normal(item) = &attribute.kind else {
        return None;
    };
    let names: Vec<&str> = item
        .path
        .segments
        .iter()
        .map(|s| s.ident.as_str())
        .collect();
    Some(names.join("::"))
}

pub fn has(attributes: &[Attribute], name: &str) -> bool {
    find(attributes, name).is_some()
}

pub fn find<'a>(attributes: &'a [Attribute], name: &str) -> Option<&'a Attribute> {
    let is_it = |attribute: &&Attribute| match &attribute.kind {
        AttrKind::Normal(item) => {
            let mut wanted = name.split("::");
            item.path
                .segments
                .iter()
                .all(|s| wanted.next() == Some(s.ident.as_str()))
                && wanted.next().is_none()
        }
        AttrKind::DocComment(..) => false,
    };
    attributes.iter().find(is_it)
}

/// The parts of `#[name(a, b = "c", d(e))]`.
pub fn list(attribute: &Attribute) -> Vec<Meta<'_>> {
    match &attribute.kind {
        AttrKind::Normal(item) => match &item.args {
            AttrArgs::Delimited(args) => metas(args.tokens.tokens()),
            _ => Vec::new(),
        },
        AttrKind::DocComment(..) => Vec::new(),
    }
}

/// The string of `#[name = "…"]`.
pub fn value(attribute: &Attribute) -> Option<Symbol> {
    urc_resolve::cfg::attr_str_value(attribute)
}

fn group_end(tokens: &[Token], open: usize) -> usize {
    let mut depth = 0;
    for (at, token) in tokens.iter().enumerate().skip(open) {
        match token.kind {
            TokenKind::Open(_) => depth += 1,
            TokenKind::Close(_) => {
                depth -= 1;
                if depth == 0 {
                    return at;
                }
            }
            _ => {}
        }
    }
    tokens.len()
}

fn metas(tokens: &[Token]) -> Vec<Meta<'_>> {
    urc_resolve::cfg::split_commas(tokens)
        .into_iter()
        .filter_map(meta)
        .collect()
}

fn meta(tokens: &[Token]) -> Option<Meta<'_>> {
    let first = tokens.first()?;
    let mut meta = Meta {
        path: String::new(),
        span: first.span.to(tokens.last()?.span),
        value: None,
        list: None,
    };
    for (at, token) in tokens.iter().enumerate() {
        match token.kind {
            TokenKind::Ident | TokenKind::RawIdent => meta.path.push_str(token.sym.as_str()),
            TokenKind::PathSep => meta.path.push_str("::"),
            TokenKind::Literal(_) if at == 0 => meta.value = Some(token.sym),
            TokenKind::Eq => {
                meta.value = tokens.get(at + 1).and_then(|value| {
                    let is_text = matches!(
                        value.kind,
                        TokenKind::Literal(LitKind::Str | LitKind::StrRaw(_))
                    );
                    is_text.then_some(value.sym)
                });
                return Some(meta);
            }
            TokenKind::Open(Delim::Paren) => {
                meta.list = Some(&tokens[at + 1..group_end(tokens, at)]);
                return Some(meta);
            }
            _ => return Some(meta),
        }
    }
    Some(meta)
}

/// Whether code with these attributes is only there when testing.
pub fn is_test(attributes: &[Attribute]) -> bool {
    attributes.iter().any(|attribute| match attribute.name() {
        Some(name) if name.as_str() == "test" => true,
        Some(name) if name.as_str() == "cfg" => list(attribute).iter().any(names_test),
        _ => false,
    })
}

fn names_test(meta: &Meta<'_>) -> bool {
    match meta.path.as_str() {
        "test" => true,
        "all" | "any" => meta.items().iter().any(names_test),
        _ => false,
    }
}
