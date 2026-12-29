//! Procedural macros of rustc's, through rust-analyzer's macro server that its toolchain has.
//!
//! Wire format: rust-analyzer `proc-macro-api/src/legacy_protocol/msg`:
//! <https://github.com/rust-lang/rust-analyzer/tree/master/crates/proc-macro-api/src/legacy_protocol>.
//! Versions 5 and 6 share the flat token layout. They differ in the AST IDs of the span
//! data, which only have to come back as they were sent.

use super::tree::{Literal, Tree};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::rc::Rc;
use std::sync::{Mutex, OnceLock};
use urc_span::{FxHashMap, FxHashSet, Span, Symbol, SyntaxContext};
use urc_syntax::token::{Delim, LitKind, Token};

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

pub(super) fn list(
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
    /// The ends of the groups without delimiters.
    fragments: FxHashSet<[[u32; 5]; 2]>,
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
            fragments: FxHashSet::default(),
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

    fn group(&mut self, kind: u32, ends: [u32; 2], trees: &[Tree], spans: &mut SpanTable) -> u32 {
        let index = self.subtree.len() as u32 / 5;
        self.subtree.extend([ends[0], ends[1], kind, 0, 0]);
        let mut children = Vec::with_capacity(trees.len());
        for tree in trees {
            match tree {
                Tree::Doc(token) => {
                    let attribute = super::tree::doc_attribute(token);
                    children.extend(attribute.iter().map(|tree| self.tree(tree, spans)));
                }
                _ => children.push(self.tree(tree, spans)),
            }
        }
        let offset = index as usize * 5;
        let start = self.token_tree.len() as u32;
        self.token_tree.extend(children);
        self.subtree[offset + 3] = start;
        self.subtree[offset + 4] = self.token_tree.len() as u32;
        index << 2
    }

    fn tree(&mut self, tree: &Tree, spans: &mut SpanTable) -> u32 {
        match tree {
            Tree::Group {
                delim,
                stream,
                open,
                close,
                ..
            } => {
                let kind = match delim {
                    Delim::Invisible => 0,
                    Delim::Paren => 1,
                    Delim::Brace => 2,
                    Delim::Bracket => 3,
                };
                let ends = [spans.index(*open), spans.index(*close)];
                if kind == 0 {
                    let fragment = ends.map(|index| spans.entries[index as usize]);
                    spans.fragments.insert(fragment);
                }
                self.group(kind, ends, stream, spans)
            }
            Tree::Punct {
                ch, joint, span, ..
            } => {
                let index = self.punct.len() as u32 / 3;
                self.punct
                    .extend([spans.index(*span), *ch as u32, *joint as u32]);
                (index << 2) | 2
            }
            Tree::Ident {
                name, raw, span, ..
            } => {
                let index = self.ident.len() as u32 / 3;
                let text = self.text(name.to_string());
                self.ident.extend([spans.index(*span), text, *raw as u32]);
                (index << 2) | 3
            }
            Tree::Literal(literal) => {
                let kind = match literal.kind {
                    LitKind::Bool | LitKind::Err => 0,
                    LitKind::Byte => 1,
                    LitKind::Char => 2,
                    LitKind::Integer => 3,
                    LitKind::Float => 4,
                    LitKind::Str => 5,
                    LitKind::StrRaw(n) => 6 | ((n as u32) << 8),
                    LitKind::ByteStr => 7,
                    LitKind::ByteStrRaw(n) => 8 | ((n as u32) << 8),
                    LitKind::CStr => 9,
                    LitKind::CStrRaw(n) => 10 | ((n as u32) << 8),
                };
                let text = self.text(literal.text.to_string());
                let suffix = if literal.suffix.as_str().is_empty() {
                    u32::MAX
                } else {
                    self.text(literal.suffix.to_string())
                };
                let index = self.literal.len() as u32 / 4;
                self.literal
                    .extend([spans.index(literal.span), text, kind, suffix]);
                (index << 2) | 1
            }
            Tree::Doc(_) => unreachable!("replaced by `group`"),
        }
    }

    fn encode(trees: &[Tree], spans: &mut SpanTable) -> Value {
        let mut tree = Self::default();
        tree.group(0, [0, 0], trees, spans);
        json!({"subtree": tree.subtree, "literal": tree.literal,
            "punct": tree.punct, "ident": tree.ident,
            "token_tree": tree.token_tree, "text": tree.text})
    }
}

/// What the server answers with.
struct Reply<'a> {
    tree: &'a Value,
    spans: &'a Value,
    given: &'a SpanTable,
}

impl Reply<'_> {
    fn number(value: &Value, index: usize) -> Result<usize, String> {
        value[index]
            .as_u64()
            .map(|n| n as usize)
            .ok_or_else(|| "invalid macro token index".into())
    }

    fn text(&self, value: &Value, index: usize) -> Result<Symbol, String> {
        let text = self.tree["text"][Self::number(value, index)?].as_str();
        text.map(Symbol::intern)
            .ok_or_else(|| "invalid macro token text".into())
    }

    /// Tokens the macro passes on keep their place, others only have a context.
    fn span(&self, value: &Value, index: usize) -> Result<Span, String> {
        self.place(Self::number(value, index)?)
    }

    fn place(&self, index: usize) -> Result<Span, String> {
        let mut entry = [0; 5];
        for (i, part) in entry.iter_mut().enumerate() {
            let number = self.spans[index * 5 + i].as_u64();
            *part = number.ok_or("invalid macro token span")? as u32;
        }
        let [file, _, lo, hi, context] = entry;
        let start = match self.given.indices.contains_key(&entry) {
            true => urc_span::source_map().file(urc_span::FileId(file)).start,
            false => return Ok(Span::DUMMY.with_ctxt(SyntaxContext(context))),
        };
        Ok(Span {
            lo: start + lo,
            hi: start + hi,
            ctxt: SyntaxContext(context),
        })
    }

    fn group(&self, group: usize) -> Result<Vec<Tree>, String> {
        let groups = &self.tree["subtree"];
        let range = Self::number(groups, group * 5 + 3)?..Self::number(groups, group * 5 + 4)?;
        range.map(|index| self.child(index)).collect()
    }

    /// The span that an end of a group has.
    fn entry(&self, end: usize) -> Result<[u32; 5], String> {
        let start = Self::number(&self.tree["subtree"], end)? * 5;
        let mut entry = [0; 5];
        for (i, part) in entry.iter_mut().enumerate() {
            *part = Self::number(self.spans, start + i)? as u32;
        }
        Ok(entry)
    }

    fn subtree(&self, group: usize) -> Result<Tree, String> {
        let delim = match Self::number(&self.tree["subtree"], group * 5 + 2)? {
            0 => Delim::Invisible,
            1 => Delim::Paren,
            2 => Delim::Brace,
            3 => Delim::Bracket,
            _ => return Err("invalid macro delimiter".into()),
        };
        let stream = self.group(group)?;
        // As in rustc, one that the macro made doesn't keep its content together, only one that
        // it was given and passed on.
        let skipped = delim == Delim::Invisible && {
            let ends = [self.entry(group * 5)?, self.entry(group * 5 + 1)?];
            !self.given.fragments.contains(&ends)
        };
        Ok(Tree::Group {
            delim,
            fragment: Symbol::intern(if skipped { Token::SKIPPED } else { "" }),
            stream: Rc::new(stream),
            open: self.place(Self::number(&self.tree["subtree"], group * 5)?)?,
            close: self.place(Self::number(&self.tree["subtree"], group * 5 + 1)?)?,
            tight: (false, false),
        })
    }

    fn child(&self, index: usize) -> Result<Tree, String> {
        let tag = Self::number(&self.tree["token_tree"], index)?;
        let leaf = tag >> 2;
        Ok(match tag & 3 {
            0 => self.subtree(leaf)?,
            1 => {
                let literals = &self.tree["literal"];
                let kind = Self::number(literals, leaf * 4 + 2)?;
                let hashes = (kind >> 8) as u8;
                let suffix = Self::number(literals, leaf * 4 + 3)?;
                Tree::Literal(Literal {
                    kind: match kind & 255 {
                        1 => LitKind::Byte,
                        2 => LitKind::Char,
                        3 => LitKind::Integer,
                        4 => LitKind::Float,
                        5 => LitKind::Str,
                        6 => LitKind::StrRaw(hashes),
                        7 => LitKind::ByteStr,
                        8 => LitKind::ByteStrRaw(hashes),
                        9 => LitKind::CStr,
                        10 => LitKind::CStrRaw(hashes),
                        _ => LitKind::Err,
                    },
                    text: self.text(literals, leaf * 4 + 1)?,
                    suffix: if suffix == u32::MAX as usize {
                        Symbol::intern("")
                    } else {
                        self.text(literals, leaf * 4 + 3)?
                    },
                    tight: false,
                    span: self.span(literals, leaf * 4)?,
                })
            }
            2 => {
                let punct = &self.tree["punct"];
                Tree::Punct {
                    ch: char::from_u32(Self::number(punct, leaf * 3 + 1)? as u32)
                        .ok_or("invalid macro punctuation")?,
                    joint: Self::number(punct, leaf * 3 + 2)? != 0,
                    tight: false,
                    span: self.span(punct, leaf * 3)?,
                }
            }
            _ => {
                let idents = &self.tree["ident"];
                Tree::Ident {
                    name: self.text(idents, leaf * 3 + 1)?,
                    raw: Self::number(idents, leaf * 3 + 2)? != 0,
                    tight: false,
                    span: self.span(idents, leaf * 3)?,
                }
            }
        })
    }
}

pub(super) fn expand(sysroot: Option<&Path>, call: &super::Call<'_>) -> Result<Vec<Tree>, String> {
    let mut env: std::collections::BTreeMap<_, _> = std::env::vars_os()
        .filter_map(|(key, value)| Some((key.into_string().ok()?, value.into_string().ok()?)))
        .collect();
    env.extend(call.environment.iter().cloned());
    let env: Vec<_> = env.into_iter().collect();
    let mut spans = SpanTable::new();
    let call_site = spans.index(call.call_site);
    let mixed_site = spans.index(call.mixed_site);
    let macro_body = FlatTree::encode(&call.input, &mut spans);
    let attributes = (call.arguments.as_ref()).map(|trees| FlatTree::encode(trees, &mut spans));
    let reply = request(
        sysroot,
        json!({"ExpandMacro": {
            "lib": call.library, "env": env, "current_dir": std::env::current_dir().ok(),
            "macro_body": macro_body, "macro_name": call.name,
            "attributes": attributes,
            "has_global_spans":
                {"def_site": mixed_site, "call_site": call_site, "mixed_site": mixed_site},
            "span_data_table": spans.entries.as_flattened(),
        }}),
    )?;
    let result = &reply["ExpandMacroExtended"];
    if result["Ok"].is_null() {
        return Err(format!("macro `{}` failed: {}", call.name, result["Err"]));
    }
    let reply = Reply {
        tree: &result["Ok"]["tree"],
        spans: &result["Ok"]["span_data_table"],
        given: &spans,
    };
    // The root is the output's only group if that is all there is.
    Ok(match reply.subtree(0)? {
        Tree::Group {
            delim: Delim::Invisible,
            stream,
            ..
        } => Rc::unwrap_or_clone(stream),
        group => vec![group],
    })
}
