//! Host procedural macros through rust-analyzer's toolchain-matched macro server.
//!
//! Wire format: rust-analyzer `proc-macro-api/src/legacy_protocol/msg`:
//! <https://github.com/rust-lang/rust-analyzer/tree/master/crates/proc-macro-api/src/legacy_protocol>.
//! Versions 5 and 6 share the flat token layout. They differ in the AST IDs of the span
//! data, which only have to come back as they were sent.

use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Mutex, OnceLock};
use urc_span::hygiene::{ExpnId, Transparency};
use urc_span::{Diag, DiagCtxt, Edition, FxHashMap, Span, SyntaxContext, kw};
use urc_syntax::token::{AttrStyle, Delim, LitKind, Token, TokenKind, token_text};

struct Server {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Server {
    fn start(path: &Path) -> Result<Self, String> {
        let mut child = Command::new(path)
            .args(["--format", "json-legacy"])
            .env("RUST_ANALYZER_INTERNALS_DO_NOT_USE", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("cannot start macro server `{}`: {e}", path.display()))?;
        let mut server = Self {
            input: child.stdin.take().unwrap(),
            output: BufReader::new(child.stdout.take().unwrap()),
            child,
        };
        let version = server.request(json!({"ApiVersionCheck": {}}))?;
        if !matches!(version["ApiVersionCheck"].as_u64(), Some(5 | 6)) {
            return Err(format!(
                "unsupported procedural macro server protocol: {version}; expected version 5 or 6"
            ));
        }
        // Spans with their positions and hygiene rather than numbers, which `resolved_at`,
        // `join` and the like would lose.
        server.request(json!({"SetConfig": {"span_mode": "RustAnalyzer"}}))?;
        Ok(server)
    }

    fn request(&mut self, request: Value) -> Result<Value, String> {
        serde_json::to_writer(&mut self.input, &request).map_err(|e| e.to_string())?;
        self.input.write_all(b"\n").map_err(|e| e.to_string())?;
        self.input.flush().map_err(|e| e.to_string())?;
        let mut line = String::new();
        loop {
            line.clear();
            if self
                .output
                .read_line(&mut line)
                .map_err(|e| e.to_string())?
                == 0
            {
                return Err("procedural macro server closed its output".into());
            }
            if let Ok(value) = serde_json::from_str(&line) {
                return Ok(value);
            }
            // A macro's stdout is not part of the protocol.
            eprint!("{line}");
        }
    }
}

fn host_sysroot() -> Result<PathBuf, String> {
    // Rustup can select different toolchains for different workspace jobs.
    // Cache successful discovery for each producer directory.
    static ROOTS: OnceLock<Mutex<FxHashMap<PathBuf, PathBuf>>> = OnceLock::new();
    let directory = std::env::current_dir().map_err(|e| e.to_string())?;
    let mut roots = ROOTS
        .get_or_init(Mutex::default)
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    if let Some(root) = roots.get(&directory) {
        return Ok(root.clone());
    }
    let result = Command::new("rustc")
        .args(["--print", "sysroot"])
        .current_dir(&directory)
        .output()
        .map_err(|e| e.to_string())?;
    if !result.status.success() {
        return Err("cannot locate the host Rust toolchain's macro server".into());
    }
    let root = PathBuf::from(String::from_utf8_lossy(&result.stdout).trim());
    roots.insert(directory, root.clone());
    Ok(root)
}

fn request(sysroot: Option<&Path>, message: Value) -> Result<Value, String> {
    static SERVER: OnceLock<Mutex<Option<(PathBuf, Server)>>> = OnceLock::new();
    let server_name = format!(
        "rust-analyzer-proc-macro-srv{}",
        std::env::consts::EXE_SUFFIX
    );
    // A target source sysroot contains library interfaces, not host tools.
    // Proc macros still use the installed rustc toolchain's server and ABI.
    let root = match sysroot.filter(|path| path.join("libexec").join(&server_name).is_file()) {
        Some(path) => path.to_path_buf(),
        None => host_sysroot()?,
    };
    let path = root.join("libexec").join(server_name);
    let mut slot = SERVER
        .get_or_init(|| Mutex::new(None))
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    if slot.as_ref().is_none_or(|(old, _)| old != &path) {
        *slot = Some((path.clone(), Server::start(&path)?));
    }
    let result = slot.as_mut().unwrap().1.request(message);
    if result.is_err() {
        *slot = None;
    }
    result
}

pub(crate) fn list(
    sysroot: Option<&Path>,
    library: &Path,
) -> Result<Vec<(String, String)>, String> {
    let reply = request(sysroot, json!({"ListMacros": {"dylib_path": library}}))?;
    let result = &reply["ListMacros"];
    let entries = result["Ok"]
        .as_array()
        .ok_or_else(|| format!("cannot load procedural macros: {}", result["Err"]))?;
    entries
        .iter()
        .map(|entry| {
            Ok((
                entry[0].as_str().ok_or("invalid macro name")?.to_string(),
                entry[1].as_str().ok_or("invalid macro kind")?.to_string(),
            ))
        })
        .collect()
}

/// The spans of a macro's input, which the server's tokens name by index.
struct SpanTable {
    entries: Vec<[u32; 5]>,
    indices: FxHashMap<[u32; 5], u32>,
    file: Option<std::sync::Arc<urc_span::SourceFile>>,
}

/// Marks nothing special for the server in either protocol version: neither a file's root
/// nor one of rust-analyzer's own repairs.
const AST_ID: u32 = 1;

impl SpanTable {
    fn new() -> SpanTable {
        SpanTable {
            entries: Vec::new(),
            indices: FxHashMap::default(),
            file: None,
        }
    }

    /// The server has each span once, so its index must be that of the first.
    fn index(&mut self, span: Span) -> u32 {
        let holds = |file: &urc_span::SourceFile| file.start <= span.lo && span.hi <= file.end();
        if !self.file.as_deref().is_some_and(holds) {
            self.file = urc_span::source_map().file_of(span.lo);
        }
        let entry = match self.file.as_deref().filter(|file| holds(file)) {
            Some(file) => [
                file.id.0,
                AST_ID,
                span.lo - file.start,
                span.hi - file.start,
                span.ctxt.0,
            ],
            None => [0, AST_ID, span.lo, span.hi.max(span.lo), span.ctxt.0],
        };
        *self.indices.entry(entry).or_insert_with(|| {
            self.entries.push(entry);
            self.entries.len() as u32 - 1
        })
    }
}

#[derive(Default)]
struct FlatTree {
    subtree: Vec<u32>,
    literal: Vec<u32>,
    punct: Vec<u32>,
    ident: Vec<u32>,
    token_tree: Vec<u32>,
    text: Vec<String>,
}

impl FlatTree {
    fn text(&mut self, text: String) -> u32 {
        let index = self.text.len() as u32;
        self.text.push(text);
        index
    }

    fn ident(&mut self, text: String, raw: bool, span_id: u32) -> u32 {
        let index = self.ident.len() as u32 / 3;
        let text = self.text(text);
        self.ident.extend([span_id, text, raw as u32]);
        (index << 2) | 3
    }

    fn punct(&mut self, character: char, joint: bool, span_id: u32) -> u32 {
        let index = self.punct.len() as u32 / 3;
        self.punct.extend([span_id, character as u32, joint as u32]);
        (index << 2) | 2
    }

    fn group(
        &mut self,
        tokens: &[Token],
        position: &mut usize,
        kind: u32,
        delimited: bool,
        spans: &mut SpanTable,
    ) -> u32 {
        let index = self.subtree.len() as u32 / 5;
        // The caller is past the opening delimiter.
        let open = match position.checked_sub(1) {
            Some(before) if delimited => spans.index(tokens[before].span),
            _ => 0,
        };
        self.subtree.extend([open, open, kind, 0, 0]);
        let children = self.trees(tokens, position, delimited, spans);
        let offset = index as usize * 5;
        if delimited && let Some(close) = tokens.get(*position - 1) {
            self.subtree[offset + 1] = spans.index(close.span);
        }
        let start = self.token_tree.len() as u32;
        self.token_tree.extend(children);
        self.subtree[offset + 3] = start;
        self.subtree[offset + 4] = self.token_tree.len() as u32;
        index << 2
    }

    /// The token trees up to the end or, in a group, its closing delimiter.
    fn trees(
        &mut self,
        tokens: &[Token],
        position: &mut usize,
        delimited: bool,
        spans: &mut SpanTable,
    ) -> Vec<u32> {
        let mut children = Vec::new();
        while let Some(token) = tokens.get(*position) {
            *position += 1;
            let span_id = spans.index(token.span);
            match token.kind {
                TokenKind::Eof => break,
                TokenKind::Close(_) if delimited => break,
                TokenKind::Open(delim) => {
                    let kind = match delim {
                        Delim::Invisible => 0,
                        Delim::Paren => 1,
                        Delim::Brace => 2,
                        Delim::Bracket => 3,
                    };
                    children.push(self.group(tokens, position, kind, true, spans));
                }
                TokenKind::Ident | TokenKind::RawIdent => {
                    children.push(self.ident(
                        token.sym.to_string(),
                        token.kind == TokenKind::RawIdent,
                        span_id,
                    ));
                }
                TokenKind::Lifetime | TokenKind::RawLifetime => {
                    children.push(self.punct('\'', true, span_id));
                    children.push(self.ident(
                        token.sym.as_str().trim_start_matches('\'').to_string(),
                        token.kind == TokenKind::RawLifetime,
                        span_id,
                    ));
                }
                TokenKind::Literal(kind) => {
                    let (kind, text) = match kind {
                        LitKind::Byte => (1, token.sym.to_string()),
                        LitKind::Char => (2, token.sym.to_string()),
                        LitKind::Integer => (3, token.sym.to_string()),
                        LitKind::Float => (4, token.sym.to_string()),
                        LitKind::Str => (5, token.sym.to_string()),
                        LitKind::StrRaw(n) => (6 | ((n as u32) << 8), token.sym.to_string()),
                        LitKind::ByteStr => (7, token.sym.to_string()),
                        LitKind::ByteStrRaw(n) => (8 | ((n as u32) << 8), token.sym.to_string()),
                        LitKind::CStr => (9, token.sym.to_string()),
                        LitKind::CStrRaw(n) => (10 | ((n as u32) << 8), token.sym.to_string()),
                        LitKind::Bool => {
                            children.push(self.ident(token.sym.to_string(), false, span_id));
                            continue;
                        }
                        LitKind::Err => (0, token_text(token)),
                    };
                    let text = self.text(text);
                    let suffix = if token.suffix.as_str().is_empty() {
                        u32::MAX
                    } else {
                        self.text(token.suffix.to_string())
                    };
                    let literal = self.literal.len() as u32 / 4;
                    self.literal.extend([span_id, text, kind, suffix]);
                    children.push((literal << 2) | 1);
                }
                TokenKind::DocComment(style, _) => {
                    let inner = if style == AttrStyle::Inner { "!" } else { "" };
                    let source = format!("#{inner}[doc = {:?}]", token.sym.as_str());
                    let dcx = DiagCtxt::buffered();
                    let mut doc = urc_syntax::tokenize(&source, 0, &dcx);
                    doc.iter_mut().for_each(|part| part.span = token.span);
                    children.extend(self.trees(&doc, &mut 0, false, spans));
                }
                _ => {
                    let text = token_text(token);
                    let mut chars = text.chars().peekable();
                    while let Some(c) = chars.next() {
                        children.push(self.punct(
                            c,
                            chars.peek().is_some() || token.joint,
                            span_id,
                        ));
                    }
                }
            }
        }
        children
    }

    fn encode(tokens: &[Token], spans: &mut SpanTable) -> Value {
        let mut tree = Self::default();
        tree.group(tokens, &mut 0, 0, false, spans);
        json!({"subtree": tree.subtree, "literal": tree.literal,
            "punct": tree.punct, "ident": tree.ident,
            "token_tree": tree.token_tree, "text": tree.text})
    }
}

#[derive(Default)]
struct ExpansionSource {
    text: String,
    groups: Vec<(usize, TokenKind)>,
    /// Where each identifier and literal starts, its span's number, whether it is `$crate`.
    spans: Vec<(usize, usize, bool)>,
}

fn output_source(tree: &Value) -> Result<ExpansionSource, String> {
    fn number(value: &Value, index: usize) -> Result<usize, String> {
        value[index]
            .as_u64()
            .map(|n| n as usize)
            .ok_or_else(|| "invalid macro token index".into())
    }
    fn emit(
        tree: &Value,
        group: usize,
        source: &mut ExpansionSource,
        depth: usize,
    ) -> Result<(), String> {
        if depth > 256 {
            return Err("procedural macro output nesting exceeds 256 groups".into());
        }
        let groups = &tree["subtree"];
        let kind = number(groups, group * 5 + 2)?;
        let (open, close) = match kind {
            0 => ("", ""),
            1 => ("(", ")"),
            2 => ("{", "}"),
            3 => ("[", "]"),
            _ => return Err("invalid macro delimiter".into()),
        };
        if kind == 0 && depth != 0 {
            source
                .groups
                .push((source.text.len(), TokenKind::Open(Delim::Invisible)));
        }
        source.text.push_str(open);
        if kind == 2 {
            source.text.push('\n');
        }
        for index in number(groups, group * 5 + 3)?..number(groups, group * 5 + 4)? {
            let tag = number(&tree["token_tree"], index)?;
            let leaf = tag >> 2;
            match tag & 3 {
                0 => emit(tree, leaf, source, depth + 1)?,
                1 => {
                    let literals = &tree["literal"];
                    let text = number(literals, leaf * 4 + 1)?;
                    // Names inside a format string resolve where the string is from.
                    let origin = (source.text.len(), number(literals, leaf * 4)?, false);
                    source.spans.push(origin);
                    let text = tree["text"][text].as_str().ok_or("invalid macro literal")?;
                    let kind = number(literals, leaf * 4 + 2)?;
                    let hashes = "#".repeat(kind >> 8);
                    let rendered = match kind & 255 {
                        1 => format!("b'{text}'"),
                        2 => format!("'{text}'"),
                        5 => format!("\"{text}\""),
                        6 => format!("r{hashes}\"{text}\"{hashes}"),
                        7 => format!("b\"{text}\""),
                        8 => format!("br{hashes}\"{text}\"{hashes}"),
                        9 => format!("c\"{text}\""),
                        10 => format!("cr{hashes}\"{text}\"{hashes}"),
                        _ => text.to_string(),
                    };
                    source.text.push_str(&rendered);
                    let suffix = number(literals, leaf * 4 + 3)?;
                    if suffix != u32::MAX as usize {
                        source.text.push_str(
                            tree["text"][suffix]
                                .as_str()
                                .ok_or("invalid macro suffix")?,
                        );
                    }
                    source.text.push(' ');
                }
                2 => {
                    let punct = &tree["punct"];
                    let ch = char::from_u32(number(punct, leaf * 3 + 1)? as u32)
                        .ok_or("invalid macro punctuation")?;
                    source.text.push(ch);
                    if number(punct, leaf * 3 + 2)? == 0 {
                        source.text.push(if ch == ';' { '\n' } else { ' ' });
                    }
                }
                3 => {
                    let idents = &tree["ident"];
                    let offset = source.text.len();
                    if number(idents, leaf * 3 + 2)? != 0 {
                        source.text.push_str("r#");
                    }
                    let text = tree["text"][number(idents, leaf * 3 + 1)?]
                        .as_str()
                        .ok_or("invalid macro identifier")?;
                    source.spans.push((
                        offset,
                        number(idents, leaf * 3)?,
                        text == kw::DollarCrate.as_str(),
                    ));
                    source.text.push_str(text);
                    source.text.push(' ');
                }
                _ => unreachable!(),
            }
        }
        if kind == 0 && depth != 0 {
            source
                .groups
                .push((source.text.len(), TokenKind::Close(Delim::Invisible)));
        }
        source.text.push_str(close);
        source.text.push(if kind == 2 { '\n' } else { ' ' });
        Ok(())
    }
    let mut source = ExpansionSource::default();
    emit(tree, 0, &mut source, 0)?;
    Ok(source)
}

pub(crate) fn expand(
    sysroot: Option<&Path>,
    source_environment: &[(String, String)],
    library: &Path,
    name: &str,
    body: &[Token],
    attributes: Option<&[Token]>,
    span: Span,
    expn: ExpnId,
) -> Result<Vec<Token>, Diag> {
    let run = || -> Result<Vec<Token>, String> {
        let mut env: std::collections::BTreeMap<_, _> = std::env::vars_os()
            .filter_map(|(key, value)| Some((key.into_string().ok()?, value.into_string().ok()?)))
            .collect();
        env.extend(source_environment.iter().cloned());
        let env: Vec<_> = env.into_iter().collect();
        // Names of the macro's own resolve where it is used, except for local variables
        // and labels with `mixed_site`.
        let mut spans = SpanTable::new();
        let call_site = spans.index(span);
        let mixed = span.ctxt.apply_mark(expn, Transparency::SemiTransparent);
        let mixed_site = spans.index(span.with_ctxt(mixed));
        let macro_body = FlatTree::encode(body, &mut spans);
        let attributes = attributes.map(|attrs| FlatTree::encode(attrs, &mut spans));
        let reply = request(
            sysroot,
            json!({"ExpandMacro": {
                "lib": library, "env": env, "current_dir": std::env::current_dir().ok(),
                "macro_body": macro_body, "macro_name": name,
                "attributes": attributes,
                "has_global_spans":
                    {"def_site": mixed_site, "call_site": call_site, "mixed_site": mixed_site},
                "span_data_table": spans.entries.as_flattened(),
            }}),
        )?;
        let result = &reply["ExpandMacroExtended"];
        if result["Ok"].is_null() {
            return Err(format!("macro `{name}` failed: {}", result["Err"]));
        }
        let source = output_source(&result["Ok"]["tree"])?;
        let output_spans = &result["Ok"]["span_data_table"];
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
        let mut spans = source.spans.into_iter().peekable();
        let mut tokens = tokens.into_iter();
        while let Some(mut token) = tokens.next() {
            let lifetime = matches!(token.kind, TokenKind::Lifetime | TokenKind::RawLifetime);
            let name_offset = (token.span.lo - file.start) as usize + usize::from(lifetime);
            if let Some((_, span_id, dollar_crate)) =
                spans.next_if(|(offset, _, _)| *offset == name_offset)
            {
                // The context a token came with stays; its position is the one in the output
                // file, for diagnostics and source recovery.
                token.span.ctxt = output_spans[span_id * 5 + 4]
                    .as_u64()
                    .map_or(span.ctxt, |ctxt| SyntaxContext(ctxt as u32));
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
                let (offset, kind) = groups.next().unwrap();
                let mut group_span = token.span.shrink_to_lo();
                group_span.lo = file.start + offset as u32;
                group_span.hi = group_span.lo;
                output.push(Token::new(kind, group_span));
            }
            output.push(token);
        }
        if spans.next().is_some() {
            return Err("unmatched token in procedural macro output".into());
        }
        for (offset, kind) in groups {
            let mut group_span = span;
            group_span.lo = file.start + offset as u32;
            group_span.hi = group_span.lo;
            output.push(Token::new(kind, group_span));
        }
        Ok(output)
    };
    run().map_err(|error| Diag::error(error).span(span, "procedural macro expansion failed"))
}

/// The main source file of a procedural macro crate, which rustc's dep-info names first.
fn source_of(library: &Path) -> Option<PathBuf> {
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
pub(crate) fn edition(library: &Path) -> Edition {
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

/// Helper attributes are absent from the host server's macro list. Recover
/// declarations from the producer source named by rustc's dep-info.
pub(crate) fn derive_helpers(
    library: &Path,
) -> urc_span::FxHashMap<urc_span::Symbol, urc_span::FxHashSet<urc_span::Symbol>> {
    use urc_span::{FxHashMap, FxHashSet};
    let Some(source) = source_of(library).and_then(|path| std::fs::read_to_string(path).ok())
    else {
        return FxHashMap::default();
    };
    let dcx = DiagCtxt::buffered();
    let tokens = urc_syntax::tokenize(&source, 0, &dcx);
    let mut helpers = FxHashMap::<_, FxHashSet<_>>::default();
    for (i, token) in tokens.iter().enumerate() {
        if !token.is_ident() || token.sym.as_str() != "proc_macro_derive" {
            continue;
        }
        let [open, name, tail @ ..] = &tokens[i + 1..] else {
            continue;
        };
        if open.kind != TokenKind::Open(Delim::Paren) || !name.is_ident() {
            continue;
        }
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
    helpers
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
        if skip(attr_index, attr) || attr.name().is_some_and(|name| name.as_str() == "cfg") {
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
