//! Procedural macros: those that URC compiled run right here, those of rustc's in the server
//! of its toolchain.

mod bridge;
mod export;
mod legacy;
mod tree;

pub use export::supported;
use std::path::{Path, PathBuf};
use tree::Tree;
use urc_span::hygiene::{ExpnId, Transparency};
use urc_span::session::Session;
use urc_span::{Diag, DiagCtxt, Edition, FxHashMap, FxHashSet, Span, kw};
use urc_syntax::token::{AttrStyle, Delim, Token, TokenKind};

/// An invocation of a procedural macro.
struct Call<'a> {
    library: &'a Path,
    name: &'a str,
    input: Vec<Tree>,
    /// Those of an attribute.
    arguments: Option<Vec<Tree>>,
    environment: &'a [(String, String)],
    call_site: Span,
    /// Names of the macro's own resolve where it is used, except for local variables and
    /// labels with this one.
    mixed_site: Span,
}

/// The macros of a library: their names, kinds (`CustomDerive`, `Attr`, `FuncLike`), and the
/// helper attributes of derives.
pub(crate) struct Macros {
    pub macros: Vec<(String, String)>,
    pub helpers: FxHashMap<urc_span::Symbol, FxHashSet<urc_span::Symbol>>,
    pub edition: Edition,
    /// The macros with `#[allow_internal_unstable]`.
    pub unstable: FxHashSet<urc_span::Symbol>,
}

/// What macros said their output depends on (`proc_macro::tracked`).
#[derive(Default)]
pub(crate) struct Reads {
    pub variables: Vec<String>,
    pub files: Vec<PathBuf>,
}

pub(crate) fn load(sysroot: Option<&Path>, library: &Path) -> Result<Macros, String> {
    if let Some(native) = bridge::library(library)? {
        return Ok(native.macros());
    }
    let (helpers, unstable) = declarations(library);
    Ok(Macros {
        macros: legacy::list(sysroot, library)?,
        helpers,
        unstable,
        edition: edition(library),
    })
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn expand(
    sess: &Session,
    environment: &[(String, String)],
    library: &Path,
    name: &str,
    body: &[Token],
    attributes: Option<&[Token]>,
    span: Span,
    expn: ExpnId,
    reads: &mut Reads,
) -> Result<Vec<Token>, Diag> {
    let mut run = || -> Result<Vec<Token>, String> {
        let marked = |transparency| span.with_ctxt(span.ctxt.apply_mark(expn, transparency));
        let call = Call {
            library,
            name,
            input: tree::from_tokens(body),
            arguments: attributes.map(tree::from_tokens),
            environment,
            call_site: marked(Transparency::Transparent),
            mixed_site: marked(Transparency::SemiTransparent),
        };
        let trees = match bridge::library(library)? {
            Some(native) => native.expand(&call, &sess.dcx, reads)?,
            None => legacy::expand(sess.opts.sysroot.as_deref(), &call)?,
        };
        let mut output = tokens(name, span, &trees)?;
        if sess.opts.lint {
            keep_places(&mut output, &trees);
        }
        Ok(output)
    };
    run().map_err(|error| Diag::error(error).span(span, "procedural macro expansion failed"))
}

/// The tokens of a macro's output, positioned in a file with its text.
fn tokens(name: &str, span: Span, trees: &[Tree]) -> Result<Vec<Token>, String> {
    let source = tree::Source::new(trees)?;
    let file =
        urc_span::source_map().add_file(format!("<expansion of {name}!>"), None, source.text);
    let _ = file.expansion_origin.set(span);
    let dcx = DiagCtxt::buffered();
    let mut tokens = urc_syntax::tokenize(file.src, file.start, &dcx);
    if let Some(diag) = dcx.take().first() {
        return Err(diag.message.clone());
    }
    tokens.pop();
    let mut output = Vec::with_capacity(tokens.len() + source.groups.len());
    let mut groups = source.groups.into_iter().peekable();
    let mut names = source.names.into_iter().peekable();
    let mut tokens = tokens.into_iter();
    while let Some(mut token) = tokens.next() {
        let lifetime = matches!(token.kind, TokenKind::Lifetime | TokenKind::RawLifetime);
        let name_offset = (token.span.lo - file.start) as usize + usize::from(lifetime);
        if let Some((_, context, dollar_crate)) =
            names.next_if(|(offset, _, _)| *offset == name_offset)
        {
            // The context a token came with stays; its position is the one in the output
            // file, for diagnostics and source recovery.
            token.span.ctxt = context;
            if dollar_crate {
                let keyword = tokens.next().ok_or("missing keyword after $")?;
                if token.kind != TokenKind::Dollar || keyword.sym != kw::Crate {
                    return Err("invalid $crate token from procedural macro".into());
                }
                token.kind = TokenKind::Ident;
                token.sym = kw::DollarCrate;
                token.span.hi = keyword.span.hi;
                token.joint = keyword.joint;
            }
        }
        while groups
            .peek()
            .is_some_and(|(offset, _)| file.start + *offset as u32 <= token.span.lo)
        {
            let (offset, mark) = groups.next().unwrap();
            let mut group_span = token.span.shrink_to_lo();
            group_span.lo = file.start + offset as u32;
            group_span.hi = group_span.lo;
            output.push(Token {
                span: group_span,
                ..mark
            });
        }
        output.push(token);
    }
    if names.next().is_some() {
        return Err("unmatched token in procedural macro output".into());
    }
    for (offset, mark) in groups {
        let mut group_span = span;
        group_span.lo = file.start + offset as u32;
        group_span.hi = group_span.lo;
        output.push(Token {
            span: group_span,
            ..mark
        });
    }
    Ok(output)
}

/// Gives the tokens that come from the source as they are their places there, for lints.
fn keep_places(output: &mut [Token], trees: &[Tree]) {
    let mut given = Vec::with_capacity(output.len());
    tree::to_tokens(trees, &mut given);
    if given.len() != output.len() {
        return;
    }
    for (token, given) in output.iter_mut().zip(given) {
        let text = urc_syntax::token::token_text(token);
        let mut span = given.span;
        span.hi = span.lo + text.len() as u32;
        if !span.from_expansion()
            && given.kind == token.kind
            && urc_span::source_map().snippet(span) == Some(&text)
        {
            token.span = span;
        }
    }
}

/// The main source file of a procedural macro crate, which rustc's dep-info names first.
pub fn source_of(library: &Path) -> Option<PathBuf> {
    let filename = library.file_stem()?.to_str()?;
    let filename = filename.strip_prefix("lib").unwrap_or(filename);
    let dep_info = std::fs::read_to_string(library.with_file_name(format!("{filename}.d"))).ok()?;
    let (_, sources) = dep_info.lines().next()?.split_once(": ")?;
    let mut source = String::new();
    let mut chars = sources.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' if chars.as_str().starts_with(' ') => source.extend(chars.next()),
            ' ' => break,
            _ => source.push(c),
        }
    }
    Some(source.into())
}

/// The edition of a procedural macro crate: what it produces is code of that edition. Its
/// library has it only in rustc's own format, so it comes from the package's manifest.
fn edition(library: &Path) -> Edition {
    let from_manifest = || {
        let source = source_of(library)?;
        let manifest =
            |directory: &Path| std::fs::read_to_string(directory.join("Cargo.toml")).ok();
        let mut directories = source.ancestors().skip(1);
        let package = directories.find_map(manifest)?;
        let value = |manifest: &str, section: &str| {
            let mut lines = manifest.lines().map(str::trim);
            lines.find(|line| *line == section)?;
            lines
                .take_while(|line| !line.starts_with('['))
                .find_map(|line| {
                    let (key, value) = line.split_once('=')?;
                    let key = key.trim();
                    let value = value.split('#').next()?.trim().trim_matches(['"', '\'']);
                    (key == "edition" || key == "edition.workspace").then(|| value.to_owned())
                })
        };
        let edition = value(&package, "[lib]").or_else(|| value(&package, "[package]"));
        let Some(edition) = edition else {
            return Some(Edition::E2015);
        };
        // Else it's `workspace = true`.
        Edition::parse(&edition).or_else(|| {
            let mut workspaces = directories.filter_map(manifest);
            workspaces
                .find_map(|manifest| Edition::parse(&value(&manifest, "[workspace.package]")?))
        })
    };
    from_manifest().unwrap_or(Edition::E2021)
}

type Names = FxHashSet<urc_span::Symbol>;

/// Helper attributes, and which macros may use what's unstable, are absent from the host
/// server's macro list. Recover the declarations from the producer source named by rustc's
/// dep-info.
fn declarations(library: &Path) -> (FxHashMap<urc_span::Symbol, Names>, Names) {
    let Some(source) = source_of(library).and_then(|path| std::fs::read_to_string(path).ok())
    else {
        return Default::default();
    };
    let dcx = DiagCtxt::buffered();
    let tokens = urc_syntax::tokenize(&source, 0, &dcx);
    let mut helpers = FxHashMap::<_, FxHashSet<_>>::default();
    let mut unstable = Names::default();
    // The name of a derive isn't that of its function.
    let (mut allows, mut derive) = (false, None);
    for (i, token) in tokens.iter().enumerate() {
        if token.is_ident() && token.sym.as_str() == "allow_internal_unstable" {
            allows = true;
        }
        if token.is_ident() && token.sym.as_str() == "fn" {
            if std::mem::take(&mut allows) {
                unstable.extend(derive.or(tokens.get(i + 1).map(|name| name.sym)));
            }
            derive = None;
        }
        if !token.is_ident() || token.sym.as_str() != "proc_macro_derive" {
            continue;
        }
        let [open, name, tail @ ..] = &tokens[i + 1..] else {
            continue;
        };
        if open.kind != TokenKind::Open(Delim::Paren) || !name.is_ident() {
            continue;
        }
        derive = Some(name.sym);
        let names = match tail {
            [comma, attributes, open, rest @ ..]
                if comma.kind == TokenKind::Comma
                    && attributes.sym.as_str() == "attributes"
                    && open.kind == TokenKind::Open(Delim::Paren) =>
            {
                rest.iter()
                    .take_while(|token| token.kind != TokenKind::Close(Delim::Paren))
                    .filter(|token| token.is_ident())
                    .map(|token| token.sym)
                    .collect()
            }
            _ => FxHashSet::default(),
        };
        // If cfg_attr declares different sets, keep the names guaranteed
        // across declarations when the producer's cfg is unavailable.
        helpers
            .entry(name.sym)
            .and_modify(|previous| previous.retain(|name| names.contains(name)))
            .or_insert(names);
    }
    (helpers, unstable)
}

/// Serialize the configured attributes rather than passing the original
/// `cfg_attr` spelling to a procedural macro, which cannot evaluate cfg itself.
pub(crate) fn item_input<K>(
    item: &urc_syntax::ast::Item<K>,
    // A free item's kind: its generics and fields without the ones `#[cfg]` removed.
    kind: Option<&urc_syntax::ast::ItemKind>,
    skip: impl Fn(usize, &urc_syntax::ast::Attribute) -> bool,
    dcx: &DiagCtxt,
) -> Result<Vec<Token>, Diag> {
    use urc_syntax::ast::{AttrArgs, AttrKind, ExprKind};
    let direct_tokens;
    let tokens = if let Some(tokens) = &item.expanded_tokens {
        tokens.tokens()
    } else {
        let source = urc_span::source_map().snippet(item.span).ok_or_else(|| {
            Diag::error("cannot recover procedural macro input").span(item.span, "")
        })?;
        direct_tokens = urc_syntax::tokenize(source, item.span.lo, dcx);
        &direct_tokens
    };
    let mut removed = Vec::new();
    fn removed_fields(
        original: &urc_syntax::ast::VariantData,
        configured: &urc_syntax::ast::VariantData,
        removed: &mut Vec<Span>,
    ) {
        for field in original.fields() {
            if !configured
                .fields()
                .iter()
                .any(|kept| kept.span == field.span)
            {
                removed.push(field.span);
            }
        }
    }
    let parse_dcx = DiagCtxt::buffered();
    let mut parser = urc_syntax::Parser::new(tokens, urc_span::Edition::E2024, &parse_dcx);
    parser.parse_outer_attributes().map_err(|err| *err.0)?;
    let body_start = parser.consumed().unwrap_or(0);
    if let Some(kind) = kind
        && let Ok(Some(original)) = parser.parse_item()
    {
        use urc_syntax::ast::ItemKind;
        fn adt_generics(kind: &ItemKind) -> Option<&urc_syntax::ast::Generics> {
            match kind {
                ItemKind::Struct(_, generics)
                | ItemKind::Union(_, generics)
                | ItemKind::Enum(_, generics) => Some(generics),
                _ => None,
            }
        }
        if let (Some(original), Some(configured)) =
            (adt_generics(&original.kind), adt_generics(kind))
        {
            for param in &original.params {
                if !configured.params.iter().any(|kept| kept.span == param.span) {
                    removed.push(
                        param
                            .attrs
                            .first()
                            .map_or(param.span, |attr| attr.span.to(param.span)),
                    );
                }
            }
        }
        match (&original.kind, kind) {
            (
                ItemKind::Struct(a, _) | ItemKind::Union(a, _),
                ItemKind::Struct(b, _) | ItemKind::Union(b, _),
            ) => removed_fields(a, b, &mut removed),
            (ItemKind::Enum(a, _), ItemKind::Enum(b, _)) => {
                for variant in &a.variants {
                    if let Some(kept) = b
                        .variants
                        .iter()
                        .find(|kept| kept.ident.name == variant.ident.name)
                    {
                        removed_fields(&variant.data, &kept.data, &mut removed);
                    } else {
                        removed.push(variant.span);
                    }
                }
            }
            _ => {}
        }
    }
    // Find the token ranges before removing fields. Expanded tokens can
    // originate in different parts of the macro definition and invocation.
    let mut removed_ranges = Vec::new();
    for span in removed {
        let Some(start) = tokens.iter().position(|token| token.span.lo == span.lo) else {
            continue;
        };
        let Some(last) = tokens[start..]
            .iter()
            .position(|token| token.span.hi == span.hi)
        else {
            continue;
        };
        let mut end = start + last + 1;
        if tokens
            .get(end)
            .is_some_and(|token| token.kind == TokenKind::Comma)
        {
            end += 1;
        }
        removed_ranges.push(start..end);
    }
    let mut output = Vec::new();
    let named = |kind, sym, span| Token {
        sym,
        ..Token::new(kind, span)
    };
    for (attr_index, attr) in item.attrs.iter().enumerate() {
        // The resolver already tested cfg on this item. Host macros see
        // the configured item without its consumed outer cfg attributes.
        if skip(attr_index, attr)
            || attr.name().is_some_and(|name| {
                name.as_str() == "cfg" || name.as_str() == crate::collect::EXPANDED_DERIVE
            })
        {
            continue;
        }
        let data = match &attr.kind {
            AttrKind::DocComment(comment, text) => {
                let kind = TokenKind::DocComment(AttrStyle::Outer, *comment);
                output.push(named(kind, *text, attr.span));
                continue;
            }
            AttrKind::Normal(data) => data,
        };
        let end = attr.span.shrink_to_hi();
        output.push(Token::new(TokenKind::Pound, attr.span.shrink_to_lo()));
        output.push(Token::new(TokenKind::Open(Delim::Bracket), attr.span));
        for (index, segment) in data.path.segments.iter().enumerate() {
            let ident = segment.ident;
            if index != 0 {
                output.push(Token::new(TokenKind::PathSep, ident.span));
            }
            if ident.name != kw::PathRoot {
                let source = urc_span::source_map().snippet(ident.span);
                let raw = source.is_some_and(|source| source.starts_with("r#"));
                let kind = if raw {
                    TokenKind::RawIdent
                } else {
                    TokenKind::Ident
                };
                output.push(named(kind, ident.name, ident.span));
            }
        }
        match &data.args {
            AttrArgs::Empty => {}
            AttrArgs::Delimited(args) => {
                if let Some(name) = output.last_mut() {
                    name.joint = name.span.hi == args.open.lo;
                }
                output.push(Token::new(TokenKind::Open(args.delim), args.open));
                output.extend(
                    args.tokens
                        .tokens()
                        .iter()
                        .filter(|t| t.kind != TokenKind::Eof),
                );
                output.push(Token::new(TokenKind::Close(args.delim), args.close));
            }
            AttrArgs::Eq(eq, expr) => {
                output.push(Token::new(TokenKind::Eq, *eq));
                if let ExprKind::Lit(lit) = &expr.kind {
                    output.push(Token {
                        suffix: lit.suffix,
                        ..named(TokenKind::Literal(lit.kind), lit.symbol, lit.span)
                    });
                } else if let Some(source) = urc_span::source_map().snippet(expr.span) {
                    let mut value = urc_syntax::tokenize(source, expr.span.lo, dcx);
                    value.pop();
                    output.extend(value);
                }
            }
        }
        output.push(Token::new(TokenKind::Close(Delim::Bracket), end));
    }
    output.extend(
        tokens
            .iter()
            .copied()
            .enumerate()
            .skip(body_start)
            .filter_map(|(i, token)| {
                (token.kind != TokenKind::Eof
                    && !removed_ranges.iter().any(|range| range.contains(&i)))
                .then_some(token)
            }),
    );
    Ok(output)
}
