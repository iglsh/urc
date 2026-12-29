//! Runs the macros of libraries that URC compiled, in this process.
//!
//! This is the server's side of the toolchain's `proc_macro::bridge`: the macro calls back
//! for what only the compiler can do, with requests and replies in byte buffers. See
//! `library/proc_macro/src/bridge` in the source of Rust.

use super::export::{ENTRY, LIST};
use super::tree::{Literal, Stream, Tree};
use super::{Call, Macros, Reads};
use std::ffi::c_void;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::{Mutex, PoisonError};
use std::time::SystemTime;
use urc_span::hygiene::ExpnId;
use urc_span::{Diag, DiagCtxt, Edition, FxHashMap, FxHashSet, Level, Span, Symbol, source_map};
use urc_syntax::token::{Delim, LitKind, Token, TokenKind};

/// Like the client's `Buffer`: whoever made it also grows and frees it.
#[repr(C)]
struct Buffer {
    data: *mut u8,
    len: usize,
    capacity: usize,
    reserve: extern "C" fn(Buffer, usize) -> Buffer,
    drop: extern "C" fn(Buffer),
}

#[repr(C)]
struct Closure {
    call: extern "C" fn(*mut c_void, Buffer) -> Buffer,
    env: *mut c_void,
}

#[repr(C)]
struct Config {
    input: Buffer,
    dispatch: Closure,
    force_show_panics: bool,
}

type Client = extern "C" fn(Config) -> Buffer;

impl Buffer {
    fn of(bytes: Vec<u8>) -> Buffer {
        extern "C" fn reserve(buffer: Buffer, additional: usize) -> Buffer {
            let mut bytes = buffer.into_vec();
            bytes.reserve(additional);
            Buffer::of(bytes)
        }
        extern "C" fn drop(buffer: Buffer) {
            std::mem::drop(buffer.into_vec());
        }
        let mut bytes = std::mem::ManuallyDrop::new(bytes);
        Buffer {
            data: bytes.as_mut_ptr(),
            len: bytes.len(),
            capacity: bytes.capacity(),
            reserve,
            drop,
        }
    }

    /// Only for those made by [`Buffer::of`].
    fn into_vec(self) -> Vec<u8> {
        unsafe { Vec::from_raw_parts(self.data, self.len, self.capacity) }
    }

    fn bytes(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.data, self.len) }
    }

    fn replace(mut self, bytes: &[u8]) -> Buffer {
        self.len = 0;
        if self.capacity < bytes.len() {
            let reserve = self.reserve;
            self = reserve(self, bytes.len());
        }
        unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), self.data, bytes.len()) };
        self.len = bytes.len();
        self
    }
}

// -----------------------------------------------------------------------------------------------
// Libraries

/// Loads a dynamic library and finds the addresses of these symbols in it.
#[cfg(unix)]
fn open(path: &Path, symbols: [&str; 2]) -> Result<[*mut c_void; 2], String> {
    use std::ffi::{CStr, CString, c_char, c_int};
    unsafe extern "C" {
        fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
        fn dlsym(library: *mut c_void, name: *const c_char) -> *mut c_void;
        fn dlclose(library: *mut c_void) -> c_int;
        fn dlerror() -> *const c_char;
    }
    const RTLD_NOW: c_int = 2;

    let failed = || {
        let message = unsafe { dlerror() };
        let message = (!message.is_null()).then(|| unsafe { CStr::from_ptr(message) });
        message.map_or("unknown error".into(), |message| {
            message.to_string_lossy().into_owned()
        })
    };
    let name = CString::new(path.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
    let handle = unsafe { dlopen(name.as_ptr(), RTLD_NOW) };
    if handle.is_null() {
        return Err(failed());
    }
    let mut found = [std::ptr::null_mut(); 2];
    for (address, symbol) in found.iter_mut().zip(symbols) {
        let name = CString::new(symbol).unwrap();
        *address = unsafe { dlsym(handle, name.as_ptr()) };
        if address.is_null() {
            let error = failed();
            unsafe { dlclose(handle) };
            return Err(error);
        }
    }
    Ok(found)
}

/// Loads a dynamic library and finds the addresses of these symbols in it.
#[cfg(windows)]
fn open(path: &Path, symbols: [&str; 2]) -> Result<[*mut c_void; 2], String> {
    use std::ffi::CString;
    use std::os::windows::ffi::OsStrExt;
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn LoadLibraryW(path: *const u16) -> *mut c_void;
        fn GetProcAddress(library: *mut c_void, name: *const std::ffi::c_char) -> *mut c_void;
        fn FreeLibrary(library: *mut c_void) -> i32;
    }

    let failed = || std::io::Error::last_os_error().to_string();
    let name: Vec<u16> = path.as_os_str().encode_wide().chain([0]).collect();
    let handle = unsafe { LoadLibraryW(name.as_ptr()) };
    if handle.is_null() {
        return Err(failed());
    }
    let mut found = [std::ptr::null_mut(); 2];
    for (address, symbol) in found.iter_mut().zip(symbols) {
        let name = CString::new(symbol).unwrap();
        *address = unsafe { GetProcAddress(handle, name.as_ptr()) };
        if address.is_null() {
            let error = failed();
            unsafe { FreeLibrary(handle) };
            return Err(error);
        }
    }
    Ok(found)
}

pub(super) struct Library {
    /// Name, kind and helper attributes.
    macros: Vec<(String, String, Vec<Symbol>)>,
    edition: Edition,
    /// The macros that may use what's unstable.
    unstable: FxHashSet<Symbol>,
    methods: Vec<Method>,
    entry: extern "C" fn(usize) -> Client,
}

type Known = FxHashMap<PathBuf, (Option<SystemTime>, Option<&'static Library>)>;

/// The library if URC compiled it. It stays loaded.
pub(super) fn library(path: &Path) -> Result<Option<&'static Library>, String> {
    let modified = std::fs::metadata(path)
        .and_then(|file| file.modified())
        .ok();
    static KNOWN: Mutex<Option<Known>> = Mutex::new(None);
    let mut known = KNOWN.lock().unwrap_or_else(PoisonError::into_inner);
    let known = known.get_or_insert_default();
    if let Some((when, library)) = known.get(path)
        && *when == modified
    {
        return Ok(*library);
    }
    let library = load(path)?.map(|library| &*Box::leak(Box::new(library)));
    known.insert(path.to_owned(), (modified, library));
    Ok(library)
}

fn load(path: &Path) -> Result<Option<Library>, String> {
    // Loading runs code: only what is ours.
    let ours = std::fs::read(path)
        .is_ok_and(|bytes| memchr::memmem::find(&bytes, LIST.as_bytes()).is_some());
    if !ours {
        return Ok(None);
    }
    let [list, entry] = open(path, [LIST, ENTRY])
        .map_err(|error| format!("cannot load procedural macros: {error}"))?;
    let list: extern "C" fn(&mut usize) -> *const u8 = unsafe { std::mem::transmute(list) };
    let mut length = 0;
    let start = list(&mut length);
    let list = unsafe { std::slice::from_raw_parts(start, length) };
    let list = std::str::from_utf8(list).map_err(|e| e.to_string())?;
    let mut library = Library {
        macros: Vec::new(),
        edition: Edition::E2021,
        unstable: FxHashSet::default(),
        methods: Vec::new(),
        entry: unsafe { std::mem::transmute::<*mut c_void, _>(entry) },
    };
    for line in list.lines() {
        let mut words = line.split(' ');
        let (kind, name) = (words.next().unwrap_or(""), words.next().unwrap_or(""));
        match kind {
            "edition" => library.edition = Edition::parse(name).unwrap_or(Edition::E2021),
            "unstable" => {
                library.unstable.insert(Symbol::intern(name));
            }
            "methods" => {
                let methods = std::iter::once(name).chain(words).map(Method::named);
                library.methods = methods
                    .collect::<Option<_>>()
                    .ok_or("procedural macros of a newer version of URC")?;
            }
            _ => {
                let helpers = words.map(Symbol::intern).collect();
                library.macros.push((name.into(), kind.into(), helpers));
            }
        }
    }
    Ok(Some(library))
}

impl Library {
    pub fn macros(&self) -> Macros {
        let mut helpers = FxHashMap::default();
        for (name, kind, names) in &self.macros {
            if kind == "CustomDerive" {
                helpers.insert(Symbol::intern(name), names.iter().copied().collect());
            }
        }
        let macros = self.macros.iter();
        Macros {
            macros: macros
                .map(|(name, kind, _)| (name.clone(), kind.clone()))
                .collect(),
            helpers,
            edition: self.edition,
            unstable: self.unstable.clone(),
        }
    }

    pub fn expand(
        &self,
        call: &Call<'_>,
        dcx: &DiagCtxt,
        reads: &mut Reads,
    ) -> Result<Vec<Tree>, String> {
        // Macros read the environment of the crate they are used in, which is the process's.
        static RUNNING: Mutex<()> = Mutex::new(());
        let _running = RUNNING.lock().unwrap_or_else(PoisonError::into_inner);
        let _environment = Environment::enter(call.environment);
        let kind = |kind: &str| (kind == "Attr") == call.arguments.is_some();
        let index = self
            .macros
            .iter()
            .position(|(name, k, _)| name == call.name && kind(k))
            .ok_or_else(|| format!("cannot find macro `{}` in its library", call.name))?;
        let mut server = Server {
            methods: &self.methods,
            streams: Vec::new(),
            spans: Vec::new(),
            span_handles: FxHashMap::default(),
            call_site: call.call_site,
            dcx,
            reads,
        };
        let mut input = Vec::new();
        for span in [call.mixed_site, call.call_site, call.mixed_site] {
            server.put_span(&mut input, span);
        }
        for trees in call.arguments.iter().chain([&call.input]) {
            server.put_stream(&mut input, Rc::new(trees.clone()));
        }
        extern "C" fn dispatch(server: *mut c_void, request: Buffer) -> Buffer {
            let server = unsafe { &mut *server.cast::<Server>() };
            let reply = {
                let mut reader = request.bytes();
                let run = std::panic::AssertUnwindSafe(|| server.reply(&mut reader));
                std::panic::catch_unwind(run)
            };
            match reply {
                Ok(Some(reply)) => request.replace(&reply),
                // Err(Some("…"))
                _ => {
                    let mut reply = vec![1, 0];
                    put_str(&mut reply, "invalid request of a procedural macro");
                    request.replace(&reply)
                }
            }
        }
        let output = (self.entry)(index)(Config {
            input: Buffer::of(input),
            dispatch: Closure {
                call: dispatch,
                env: (&raw mut server).cast(),
            },
            force_show_panics: false,
        });
        let mut reader = output.bytes();
        let result = server.output(&mut reader);
        (output.drop)(output);
        let what = match call.arguments {
            Some(_) => "custom attribute panicked",
            None if self.macros[index].1 == "CustomDerive" => "proc-macro derive panicked",
            None => "proc macro panicked",
        };
        match result.ok_or("invalid output of a procedural macro")? {
            Ok(trees) => Ok(trees),
            Err(None) => Err(what.into()),
            Err(Some(message)) => Err(format!("{what}: {message}")),
        }
    }
}

/// The variables of a crate, in the process for as long as this exists.
struct Environment(Vec<(String, Option<std::ffi::OsString>)>);

impl Environment {
    fn enter(variables: &[(String, String)]) -> Environment {
        let mut previous = Vec::new();
        for (name, value) in variables {
            let old = std::env::var_os(name);
            if old.as_deref() != Some(value.as_ref()) {
                // Everything else that reads the environment takes the same lock of `std`.
                unsafe { std::env::set_var(name, value) };
                previous.push((name.clone(), old));
            }
        }
        Environment(previous)
    }
}

impl Drop for Environment {
    fn drop(&mut self) {
        for (name, value) in self.0.drain(..) {
            unsafe {
                match value {
                    Some(value) => std::env::set_var(name, value),
                    None => std::env::remove_var(name),
                }
            }
        }
    }
}

// -----------------------------------------------------------------------------------------------
// Requests

macro_rules! methods {
    ($($name:ident)*) => {
        /// What a macro can ask for, by the bridge's names.
        #[derive(Clone, Copy)]
        #[allow(non_camel_case_types)]
        pub(super) enum Method { $($name),* }

        impl Method {
            pub fn named(name: &str) -> Option<Method> {
                match name {
                    $(stringify!($name) => Some(Method::$name),)*
                    _ => None,
                }
            }
        }
    };
}

methods! {
    injected_env_var track_env_var track_path literal_from_str emit_diagnostic
    ts_drop ts_clone ts_is_empty ts_expand_expr ts_from_str ts_to_string
    ts_from_token_tree ts_concat_trees ts_concat_streams ts_into_trees
    span_debug span_parent span_source span_byte_range span_start span_end span_line
    span_column span_file span_local_file span_join span_subspan span_resolved_at
    span_source_text span_save_span span_recover_proc_macro_span
    symbol_normalize_and_validate_ident
}

struct Server<'a> {
    methods: &'a [Method],
    /// Handles are indices plus one.
    streams: Vec<Option<Stream>>,
    spans: Vec<Span>,
    span_handles: FxHashMap<Span, u32>,
    call_site: Span,
    dcx: &'a DiagCtxt,
    reads: &'a mut Reads,
}

type Reader<'a> = &'a [u8];

fn byte(reader: &mut Reader<'_>) -> Option<u8> {
    let (&byte, rest) = reader.split_first()?;
    *reader = rest;
    Some(byte)
}

fn number(reader: &mut Reader<'_>) -> Option<u32> {
    let (bytes, rest) = reader.split_first_chunk()?;
    *reader = rest;
    Some(u32::from_le_bytes(*bytes))
}

fn size(reader: &mut Reader<'_>) -> Option<usize> {
    let (bytes, rest) = reader.split_first_chunk()?;
    *reader = rest;
    usize::try_from(u64::from_le_bytes(*bytes)).ok()
}

fn string<'a>(reader: &mut Reader<'a>) -> Option<&'a str> {
    let length = size(reader)?;
    let (bytes, rest) = reader.split_at_checked(length)?;
    *reader = rest;
    std::str::from_utf8(bytes).ok()
}

/// `Some` is 0, `None` is 1.
fn option<'a, T>(
    reader: &mut Reader<'a>,
    value: impl FnOnce(&mut Reader<'a>) -> Option<T>,
) -> Option<Option<T>> {
    match byte(reader)? {
        0 => Some(Some(value(reader)?)),
        _ => Some(None),
    }
}

fn list<'a, T>(
    reader: &mut Reader<'a>,
    mut value: impl FnMut(&mut Reader<'a>) -> Option<T>,
) -> Option<Vec<T>> {
    let count = size(reader)?;
    (0..count).map(|_| value(reader)).collect()
}

fn put_size(out: &mut Vec<u8>, value: usize) {
    out.extend((value as u64).to_le_bytes());
}

fn put_str(out: &mut Vec<u8>, text: &str) {
    put_size(out, text.len());
    out.extend(text.as_bytes());
}

impl Server<'_> {
    fn put_span(&mut self, out: &mut Vec<u8>, span: Span) {
        let handle = *self.span_handles.entry(span).or_insert_with(|| {
            self.spans.push(span);
            self.spans.len() as u32
        });
        out.extend(handle.to_le_bytes());
    }

    fn span(&self, reader: &mut Reader<'_>) -> Option<Span> {
        let handle = number(reader)?;
        self.spans.get(handle.checked_sub(1)? as usize).copied()
    }

    fn put_stream(&mut self, out: &mut Vec<u8>, stream: Stream) {
        self.streams.push(Some(stream));
        out.extend((self.streams.len() as u32).to_le_bytes());
    }

    /// Takes a stream that the macro gives away.
    fn stream(&mut self, reader: &mut Reader<'_>) -> Option<Stream> {
        let handle = number(reader)?;
        self.streams
            .get_mut(handle.checked_sub(1)? as usize)?
            .take()
    }

    fn borrowed(&self, reader: &mut Reader<'_>) -> Option<&Stream> {
        let handle = number(reader)?;
        self.streams.get(handle.checked_sub(1)? as usize)?.as_ref()
    }

    fn put_literal(&mut self, out: &mut Vec<u8>, literal: &Literal) {
        let (kind, hashes) = match literal.kind {
            LitKind::Byte => (0, None),
            LitKind::Char => (1, None),
            LitKind::Integer => (2, None),
            LitKind::Float => (3, None),
            LitKind::Str => (4, None),
            LitKind::StrRaw(n) => (5, Some(n)),
            LitKind::ByteStr => (6, None),
            LitKind::ByteStrRaw(n) => (7, Some(n)),
            LitKind::CStr => (8, None),
            LitKind::CStrRaw(n) => (9, Some(n)),
            LitKind::Bool | LitKind::Err => (10, None),
        };
        out.push(kind);
        out.extend(hashes);
        put_str(out, literal.text.as_str());
        if literal.suffix.as_str().is_empty() {
            out.push(1);
        } else {
            out.push(0);
            put_str(out, literal.suffix.as_str());
        }
        self.put_span(out, literal.span);
    }

    fn literal(&self, reader: &mut Reader<'_>) -> Option<Literal> {
        let kind = match byte(reader)? {
            0 => LitKind::Byte,
            1 => LitKind::Char,
            2 => LitKind::Integer,
            3 => LitKind::Float,
            4 => LitKind::Str,
            5 => LitKind::StrRaw(byte(reader)?),
            6 => LitKind::ByteStr,
            7 => LitKind::ByteStrRaw(byte(reader)?),
            8 => LitKind::CStr,
            9 => LitKind::CStrRaw(byte(reader)?),
            _ => LitKind::Err,
        };
        Some(Literal {
            kind,
            text: Symbol::intern(string(reader)?),
            suffix: Symbol::intern(option(reader, string)?.unwrap_or("")),
            tight: false,
            span: self.span(reader)?,
        })
    }

    fn put_tree(&mut self, out: &mut Vec<u8>, tree: Tree) {
        match tree {
            Tree::Group {
                delim,
                stream,
                open,
                close,
                ..
            } => {
                out.push(0);
                out.push(match delim {
                    Delim::Paren => 0,
                    Delim::Brace => 1,
                    Delim::Bracket => 2,
                    Delim::Invisible => 3,
                });
                if stream.is_empty() {
                    out.push(1);
                } else {
                    out.push(0);
                    self.put_stream(out, stream);
                }
                for span in [open, close, open.to(close)] {
                    self.put_span(out, span);
                }
            }
            Tree::Punct {
                ch, joint, span, ..
            } => {
                out.extend([1, ch as u8, joint as u8]);
                self.put_span(out, span);
            }
            Tree::Ident {
                name, raw, span, ..
            } => {
                out.push(2);
                put_str(out, name.as_str());
                out.push(raw as u8);
                self.put_span(out, span);
            }
            Tree::Literal(literal) => {
                out.push(3);
                self.put_literal(out, &literal);
            }
            Tree::Doc(_) => unreachable!("replaced by `expand_docs`"),
        }
    }

    fn tree(&mut self, reader: &mut Reader<'_>) -> Option<Tree> {
        Some(match byte(reader)? {
            0 => {
                let delim = match byte(reader)? {
                    0 => Delim::Paren,
                    1 => Delim::Brace,
                    2 => Delim::Bracket,
                    _ => Delim::Invisible,
                };
                let stream = option(reader, |reader| self.stream(reader))?;
                let (open, close) = (self.span(reader)?, self.span(reader)?);
                self.span(reader)?;
                Tree::Group {
                    delim,
                    stream: stream.unwrap_or_default(),
                    open,
                    close,
                    // As in rustc, one that a macro makes doesn't keep its content together.
                    fragment: Symbol::intern(match delim {
                        Delim::Invisible => Token::SKIPPED,
                        _ => "",
                    }),
                    tight: (false, false),
                }
            }
            1 => Tree::Punct {
                ch: byte(reader)? as char,
                joint: byte(reader)? != 0,
                tight: false,
                span: self.span(reader)?,
            },
            2 => Tree::Ident {
                name: Symbol::intern(string(reader)?),
                raw: byte(reader)? == 1,
                tight: false,
                span: self.span(reader)?,
            },
            _ => Tree::Literal(self.literal(reader)?),
        })
    }

    /// What the macro returned, or the message of its panic.
    #[allow(clippy::type_complexity)]
    fn output(&mut self, reader: &mut Reader<'_>) -> Option<Result<Vec<Tree>, Option<String>>> {
        if byte(reader)? != 0 {
            return Some(Err(option(reader, string)?.map(str::to_owned)));
        }
        let stream = option(reader, |reader| self.stream(reader))?.unwrap_or_default();
        Some(Ok(Rc::unwrap_or_clone(stream)))
    }

    /// The tokens of some text in the edition of the macro, all at the call.
    fn lex(&self, text: &str) -> Result<Vec<Token>, String> {
        let dcx = DiagCtxt::buffered();
        let text = urc_span::normalize_source(text.to_owned());
        let edition = self.call_site.expn_edition().unwrap_or(Edition::E2021);
        let mut tokens = urc_syntax::tokenize_in(&text, 0, edition, &dcx);
        if let Some(diag) = dcx.take().first() {
            return Err(diag.message.clone());
        }
        let mut open = Vec::new();
        for token in &mut tokens {
            token.span = self.call_site;
            match token.kind {
                TokenKind::Open(delim) => open.push(delim),
                TokenKind::Close(delim) if open.pop() != Some(delim) => {
                    return Err("unexpected closing delimiter".into());
                }
                _ => {}
            }
        }
        if !open.is_empty() {
            return Err("this file contains an unclosed delimiter".into());
        }
        Ok(tokens)
    }

    /// A literal and nothing else, with a sign if it is a number.
    fn parse_literal(&self, text: &str) -> Result<Literal, String> {
        let wrong = || "invalid literal".to_owned();
        let digits = text.strip_prefix('-');
        let tokens = self.lex(digits.unwrap_or(text))?;
        let [token, end] = tokens.as_slice() else {
            return Err(wrong());
        };
        let (TokenKind::Literal(kind), TokenKind::Eof) = (token.kind, end.kind) else {
            return Err(wrong());
        };
        let number = matches!(kind, LitKind::Integer | LitKind::Float);
        let mut literal = Literal {
            kind,
            text: token.sym,
            suffix: token.suffix,
            tight: false,
            span: self.call_site,
        };
        // No white space or comments around it either.
        if kind == LitKind::Bool
            || literal.to_string() != digits.unwrap_or(text)
            || digits.is_some() && !number
        {
            return Err(wrong());
        }
        if digits.is_some() {
            literal.text = Symbol::intern(&format!("-{}", literal.text));
        }
        Ok(literal)
    }

    fn print(trees: &[Tree]) -> String {
        let mut tokens = Vec::new();
        super::tree::to_tokens(trees, &mut tokens);
        crate::macros::print::tokens_to_string(&tokens)
    }

    fn diagnostic(&self, reader: &mut Reader<'_>) -> Option<Diag> {
        let level = match byte(reader)? {
            0 => Level::Error,
            1 => Level::Warning,
            2 => Level::Note,
            _ => Level::Help,
        };
        let mut diag = Diag::new(level, string(reader)?);
        for (index, span) in list(reader, |reader| self.span(reader))?
            .into_iter()
            .enumerate()
        {
            diag = match index {
                0 => diag.span(span, ""),
                _ => diag.label(span, ""),
            };
        }
        for child in list(reader, |reader| self.diagnostic(reader))? {
            if let Some(label) = child.labels.first() {
                diag = diag.label(label.span, child.message);
            } else {
                diag.children.push((child.level, child.message));
            }
        }
        Some(diag)
    }

    /// `Ok` and what the method returns. `None` if the request isn't valid.
    fn reply(&mut self, reader: &mut Reader<'_>) -> Option<Vec<u8>> {
        let mut out = vec![0];
        let put_result = |out: &mut Vec<u8>, ok: bool| out.push(!ok as u8);
        let method = *self.methods.get(byte(reader)? as usize)?;
        match method {
            // The process's environment has them.
            Method::injected_env_var => out.push(1),
            Method::track_env_var => {
                let name = string(reader)?.to_owned();
                option(reader, string)?;
                self.reads.variables.push(name);
            }
            Method::track_path => self.reads.files.push(string(reader)?.into()),
            Method::literal_from_str => match self.parse_literal(string(reader)?) {
                Ok(literal) => {
                    put_result(&mut out, true);
                    self.put_literal(&mut out, &literal);
                }
                Err(message) => {
                    put_result(&mut out, false);
                    put_str(&mut out, &message);
                }
            },
            Method::emit_diagnostic => {
                let diag = self.diagnostic(reader)?;
                self.dcx.emit(diag);
            }
            Method::ts_drop => drop(self.stream(reader)?),
            Method::ts_clone => {
                let stream = self.borrowed(reader)?.clone();
                self.put_stream(&mut out, stream);
            }
            Method::ts_is_empty => {
                let empty = self.borrowed(reader)?.is_empty();
                out.push(empty as u8);
            }
            Method::ts_expand_expr => {
                // Literals are values already.
                let stream = self.borrowed(reader)?.clone();
                let value = match stream.as_slice() {
                    [Tree::Literal(_)] => true,
                    [Tree::Ident { name, .. }] => matches!(name.as_str(), "true" | "false"),
                    [Tree::Punct { ch: '-', .. }, Tree::Literal(_)] => true,
                    _ => false,
                };
                put_result(&mut out, value);
                if value {
                    self.put_stream(&mut out, stream);
                }
            }
            Method::ts_from_str => match self.lex(string(reader)?) {
                Ok(tokens) => {
                    put_result(&mut out, true);
                    let trees = super::tree::from_tokens(&tokens);
                    self.put_stream(&mut out, Rc::new(trees));
                }
                Err(message) => {
                    put_result(&mut out, false);
                    put_str(&mut out, &message);
                }
            },
            Method::ts_to_string => {
                let text = Self::print(self.borrowed(reader)?);
                put_str(&mut out, &text);
            }
            Method::ts_from_token_tree => {
                let tree = self.tree(reader)?;
                self.put_stream(&mut out, Rc::new(vec![tree]));
            }
            Method::ts_concat_trees => {
                let base = option(reader, |reader| self.stream(reader))?;
                let trees = list(reader, |reader| self.tree(reader))?;
                let mut stream = base.unwrap_or_default();
                Rc::make_mut(&mut stream).extend(trees);
                self.put_stream(&mut out, stream);
            }
            Method::ts_concat_streams => {
                let base = option(reader, |reader| self.stream(reader))?;
                let streams = list(reader, |reader| self.stream(reader))?;
                let mut stream = base.unwrap_or_default();
                for next in streams {
                    if stream.is_empty() {
                        stream = next;
                    } else {
                        Rc::make_mut(&mut stream).extend(Rc::unwrap_or_clone(next));
                    }
                }
                self.put_stream(&mut out, stream);
            }
            Method::ts_into_trees => {
                let mut stream = Rc::unwrap_or_clone(self.stream(reader)?);
                super::tree::expand_docs(&mut stream);
                put_size(&mut out, stream.len());
                for tree in stream {
                    self.put_tree(&mut out, tree);
                }
            }
            Method::span_debug => {
                let span = self.span(reader)?;
                let text = format!("#{} bytes({}..{})", span.ctxt.0, span.lo, span.hi);
                put_str(&mut out, &text);
            }
            Method::span_parent => {
                let span = self.span(reader)?;
                if span.ctxt.outer_expn() != ExpnId::ROOT {
                    out.push(0);
                    self.put_span(&mut out, span.ctxt.outer_expn().data().call_site);
                } else {
                    out.push(1);
                }
            }
            Method::span_source => {
                let mut span = self.span(reader)?;
                while span.ctxt.outer_expn() != ExpnId::ROOT {
                    span = span.ctxt.outer_expn().data().call_site;
                }
                self.put_span(&mut out, span);
            }
            Method::span_byte_range => {
                let span = self.span(reader)?;
                let start = source_map().file_of(span.lo).map_or(0, |file| file.start);
                put_size(&mut out, span.lo.saturating_sub(start) as usize);
                put_size(&mut out, span.hi.saturating_sub(start) as usize);
            }
            Method::span_start => {
                let span = self.span(reader)?.shrink_to_lo();
                self.put_span(&mut out, span);
            }
            Method::span_end => {
                let span = self.span(reader)?.shrink_to_hi();
                self.put_span(&mut out, span);
            }
            Method::span_line | Method::span_column => {
                let span = self.span(reader)?;
                let file = source_map().file_of(span.lo);
                let (line, column) = file.map_or((1, 1), |file| file.line_col(span.lo));
                let line_wanted = matches!(method, Method::span_line);
                put_size(&mut out, if line_wanted { line } else { column });
            }
            Method::span_file => {
                let file = source_map().file_of(self.span(reader)?.lo);
                put_str(&mut out, file.as_ref().map_or("", |file| &file.name));
            }
            Method::span_local_file => {
                let file = source_map().file_of(self.span(reader)?.lo);
                match file.as_ref().and_then(|file| file.path.as_ref()) {
                    Some(path) => {
                        out.push(0);
                        put_str(&mut out, &path.to_string_lossy());
                    }
                    None => out.push(1),
                }
            }
            Method::span_join => {
                let (a, b) = (self.span(reader)?, self.span(reader)?);
                let file = |span: Span| source_map().file_of(span.lo).map(|file| file.id);
                if file(a).is_some() && file(a) == file(b) {
                    out.push(0);
                    let joined = Span {
                        lo: a.lo.min(b.lo),
                        hi: a.hi.max(b.hi),
                        ..a
                    };
                    self.put_span(&mut out, joined);
                } else {
                    out.push(1);
                }
            }
            Method::span_subspan => {
                let span = self.span(reader)?;
                let length = (span.hi - span.lo) as usize;
                let mut bound = |start: bool| {
                    Some(match byte(reader)? {
                        0 => size(reader)?.checked_add(usize::from(!start)),
                        1 => size(reader)?.checked_add(usize::from(start)),
                        _ => Some(if start { 0 } else { length }),
                    })
                };
                let (start, end) = (bound(true)?, bound(false)?);
                match (start, end) {
                    (Some(start), Some(end)) if start <= end && end <= length => {
                        out.push(0);
                        let part = Span {
                            lo: span.lo + start as u32,
                            hi: span.lo + end as u32,
                            ..span
                        };
                        self.put_span(&mut out, part);
                    }
                    _ => out.push(1),
                }
            }
            Method::span_resolved_at => {
                let (span, at) = (self.span(reader)?, self.span(reader)?);
                self.put_span(&mut out, span.with_ctxt(at.ctxt));
            }
            Method::span_source_text => match source_map().snippet(self.span(reader)?) {
                Some(text) => {
                    out.push(0);
                    put_str(&mut out, text);
                }
                None => out.push(1),
            },
            Method::span_save_span => put_size(&mut out, 0),
            Method::span_recover_proc_macro_span => self.put_span(&mut out, self.call_site),
            Method::symbol_normalize_and_validate_ident => {
                let name = string(reader)?;
                let tokens = self.lex(name).unwrap_or_default();
                let valid = matches!(tokens.as_slice(), [ident, _] if ident.is_ident());
                put_result(&mut out, valid);
                if valid {
                    put_str(&mut out, tokens[0].sym.as_str());
                }
            }
        }
        Some(out)
    }
}
