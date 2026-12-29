//! Files, paths, commands and locks. After clippy's `methods::{open_options,
//! ineffective_open_options, read_line_without_trim, unbuffered_bytes, seek_*, join_absolute_paths,
//! path_ends_with_ext, suspicious_command_arg_space, io_other_error, readonly_write_lock,
//! mut_mutex_lock}`, `unused_io_amount`, `non_octal_unix_permissions`,
//! `permissions_set_readonly_false` and `manual_main_separator_str`.

use crate::cx::{BodyCx, Method, Prec};
use crate::diag::{Applicability, Finding};
use crate::lint::*;
use crate::tree::{Role, SpanExt};
use urc_hir::*;
use urc_syntax::token::LitKind;
use urc_ty::TyKind as Kind;

pub fn method(cx: &BodyCx<'_>, e: ExprId) {
    let (Some(name), Some(m)) = (cx.std_call(e), cx.method(e)) else {
        return;
    };
    match name {
        "OpenOptions::open" => open(cx, e, m),
        "Stdin::read_line" => read_line(cx, e, m),
        "Read::bytes" => {
            let is_fast = cx.implements(cx.peel_refs(cx.ty(m.receiver)), "BufRead");
            // Only what's sure to ask the system for each byte.
            let is_slow = matches!(
                cx.std_ty(cx.peel_refs(cx.ty(m.receiver))),
                Some("File" | "TcpStream" | "UnixStream" | "Stdin")
            );
            if is_slow && !is_fast {
                let message = "calling .bytes() is very inefficient when data is not in memory";
                cx.lint(
                    e,
                    Finding::new(UNBUFFERED_BYTES, cx.span(e), message)
                        .help("consider using `BufReader`"),
                );
            }
        }
        "Seek::seek" => seek(cx, e, m),
        "OpenOptionsExt::mode" | "DirBuilderExt::mode" | "PermissionsExt::set_mode" => {
            octal(cx, m.args[0])
        }
        "Permissions::set_readonly" if cx.bool_lit(m.args[0]) == Some(false) => {
            let message = "call to `set_readonly` with argument `false`";
            let finding = Finding::new(PERMISSIONS_SET_READONLY_FALSE, cx.span(e), message);
            let finding =
                finding.note("on Unix platforms this results in the file being world writable");
            cx.lint(e, finding.help("you can set the desired permissions using `PermissionsExt`. For more information, see\nhttps://doc.rust-lang.org/std/os/unix/fs/trait.PermissionsExt.html"));
        }
        "Path::join" => join(cx, e, m),
        "Path::ends_with" => ends_with(cx, e, m),
        "Command::arg" => argument(cx, e, m),
        "RwLock::write" => write(cx, e, m),
        "Mutex::lock" => {
            // A temporary's or a field's is as exclusive.
            if matches!(cx.ty_adjusted(m.receiver).kind(), Kind::Ref(..))
                && let mut inner = cx.ty(m.receiver)
                && matches!(inner.kind(), Kind::Ref(_, Mutability::Mut))
                && {
                    while let Kind::Ref(to, Mutability::Mut) = inner.kind() {
                        inner = *to;
                    }
                    cx.is(inner, "Mutex")
                }
            {
                let message = "calling `&mut Mutex::lock` unnecessarily locks an exclusive (mutable) reference";
                let finding = Finding::new(MUT_MUTEX_LOCK, m.name_span, message);
                cx.lint(
                    e,
                    finding.suggest(
                        "change this to",
                        m.name_span,
                        "get_mut",
                        Applicability::Maybe,
                    ),
                );
            }
        }
        _ => {}
    }
}

pub fn call(cx: &BodyCx<'_>, e: ExprId, args: &[ExprId]) {
    match (cx.std_call(e), args) {
        (Some("PermissionsExt::from_mode"), &[mode]) => octal(cx, mode),
        (Some("Error::new"), &[kind, error]) if cx.msrv(1, 74) && !cx.span(e).from_expansion() => {
            if cx.std_path(kind) != Some("ErrorKind::Other") || cx.span(kind).from_expansion() {
                return;
            }
            let ExprKind::Call(f, _) = cx.kind(e) else {
                return;
            };
            let f = cx.span(*f);
            let Some(base) = cx.snippet(f).strip_suffix("new") else {
                return;
            };
            let edits = vec![
                (f, format!("{base}other")),
                (cx.span(kind).with_hi(cx.span(error).lo), String::new()),
            ];
            let finding = Finding::new(
                IO_OTHER_ERROR,
                cx.span(e),
                "this can be `std::io::Error::other(_)`",
            );
            cx.lint(
                e,
                finding.suggest_all("use `std::io::Error::other`", edits, Applicability::Exact),
            );
        }
        _ => {}
    }
}

fn octal(cx: &BodyCx<'_>, mode: ExprId) {
    let span = cx.span(mode);
    let text = cx.snippet(span);
    if cx.lit(mode).is_none()
        || span.from_expansion()
        || text.starts_with("0o")
        || text.starts_with("0b")
    {
        return;
    }
    let message = "using a non-octal value to set unix file permissions";
    cx.replace(
        NON_OCTAL_UNIX_PERMISSIONS,
        mode,
        message,
        "consider using an octal literal instead",
        format!("0o{text}"),
    );
}

#[derive(Default, Clone, Copy)]
struct Options {
    read: Option<bool>,
    write: Option<bool>,
    append: Option<bool>,
    truncate: Option<bool>,
    create: Option<bool>,
    create_new: Option<bool>,
}

fn open(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let mut options = Options::default();
    let (mut at, mut is_known, mut created, mut written) = (m.receiver, true, None, None);
    let mut repeated = Vec::new();
    let mut later = urc_span::FxHashMap::default();
    while let Some(set) = cx.method(at) {
        let receiver = cx.peel_refs(cx.ty(set.receiver));
        let is_std = cx.is(receiver, "OpenOptions");
        if !is_std && !cx.implements(receiver, "DerefMut") || set.args.len() != 1 {
            break;
        }
        let option = match set.name {
            "read" => &mut options.read,
            "write" => &mut options.write,
            "append" => &mut options.append,
            "truncate" => &mut options.truncate,
            "create" => &mut options.create,
            "create_new" => &mut options.create_new,
            "mode" | "custom_flags" | "access_mode" | "share_mode" | "attributes" => {
                at = set.receiver;
                continue;
            }
            _ => break,
        };
        let value = cx.bool_lit(set.args[0]);
        is_known &= value.is_some() && !cx.span(at).from_expansion();
        if option.is_some() {
            repeated.push((set.name, later[set.name]));
        } else {
            later.insert(set.name, cx.call_span(at, &set));
            *option = Some(value.unwrap_or(true));
            match set.name {
                "create" => created = Some(cx.call_span(at, &set)),
                "write" => written = Some((at, set)),
                _ => {}
            }
        }
        at = set.receiver;
    }
    let is_whole = matches!(cx.std_call(at), Some("OpenOptions::new" | "File::options"));
    let report = |lint, message: String| cx.lint(e, Finding::new(lint, cx.span(e), message));
    for (name, span) in repeated {
        let message = format!("the method `{name}` is called more than once");
        cx.lint(e, Finding::new(NONSENSICAL_OPEN_OPTIONS, span, message));
    }
    if !is_known {
        return;
    }
    let is = |option: Option<bool>| option == Some(true);
    if is(options.read)
        && is(options.truncate)
        && !is(options.write)
        && !is(options.append)
        && is_whole
    {
        report(
            NONSENSICAL_OPEN_OPTIONS,
            "file opened with `truncate` and `read`".to_owned(),
        );
    }
    if is(options.append) && is(options.truncate) {
        report(
            NONSENSICAL_OPEN_OPTIONS,
            "file opened with `append` and `truncate`".to_owned(),
        );
    }
    if let Some(span) = created
        && is_whole
        && is(options.create)
        && options.truncate.is_none()
        && !is(options.append)
        && !is(options.create_new)
    {
        let message = "file opened with `create`, but `truncate` behavior not defined";
        let finding = Finding::new(SUSPICIOUS_OPEN_OPTIONS, span, message);
        let finding = finding
            .suggest("add", span.with_lo(span.hi), ".truncate(true)", Applicability::Maybe)
            .help("if you intend to overwrite an existing file entirely, call `.truncate(true)`")
            .help("if you instead know that you may want to keep some parts of the old file, call `.truncate(false)`")
            .help("alternatively, use `.append(true)` to append to the file instead of overwriting it");
        cx.lint(e, finding);
    }
    if let Some((write, set)) = written.filter(|_| is(options.append) && is(options.write)) {
        let span = cx.call_span(write, &set);
        let message = "unnecessary use of `.write(true)` because there is `.append(true)`";
        let gap = cx.snippet(span.with_lo(cx.span(set.receiver).hi));
        let dot = cx.span(set.receiver).hi + gap.find('.').unwrap_or_default() as u32;
        let removed = span.with_lo(dot);
        let finding = Finding::new(INEFFECTIVE_OPEN_OPTIONS, removed, message);
        cx.lint(
            e,
            finding.suggest("remove `.write(true)`", removed, "", Applicability::Exact),
        );
    }
}

/// `stdin.read_line(&mut line)` with `line` used as if it had no newline.
fn read_line(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let ExprKind::AddrOf(_, _, line) = cx.kind(m.args[0]) else {
        return;
    };
    let Some(line) = cx.local(*line) else { return };
    if !cx.wants(READ_LINE_WITHOUT_TRIM) {
        return;
    }
    let uses = (0..cx.body.exprs.len() as u32)
        .map(ExprId)
        .filter(|&u| cx.local(u) == Some(line) && u.0 > e.0);
    // The first thing done with it.
    let Some(first) = uses
        .min_by_key(|&u| cx.span(u).lo)
        .filter(|&u| cx.span(u).lo > cx.span(e).hi)
    else {
        return;
    };
    let finding = match (cx.parent(first), cx.role(first)) {
        (Some(parent), _) if cx.std_call(parent) == Some("str::parse") => {
            let Some(target) = (match cx.ty(parent).kind() {
                Kind::Adt(_, args) => args.as_slice().first().and_then(|arg| arg.as_ty()),
                _ => None,
            }) else {
                return;
            };
            if !matches!(
                target.kind(),
                Kind::Int(_) | Kind::Uint(_) | Kind::Float(_) | Kind::Bool | Kind::Char
            ) {
                return;
            }
            let finding = Finding::new(
                READ_LINE_WITHOUT_TRIM,
                cx.span(parent),
                "calling `.parse()` on a string without trimming the trailing newline character",
            );
            finding.note_at(cx.span(e), "call to `.read_line()` here, which leaves a trailing newline character in the buffer, which in turn will cause the checking to always fail")
        }
        (Some(parent), _) if cx.std_call(parent) == Some("str::ends_with") => {
            let Some(m) = cx.method(parent) else { return };
            let is_end = match cx.lit(m.args[0]).map(|lit| (lit.kind, cx.text(m.args[0]))) {
                Some((LitKind::Str, text)) => text != "\"\"" && !text.ends_with("\\n\""),
                Some((LitKind::Char, text)) => text != "'\\n'",
                _ => false,
            };
            if !is_end {
                return;
            }
            let finding = Finding::new(
                READ_LINE_WITHOUT_TRIM,
                cx.span(parent),
                "checking the end of a string without trimming the trailing newline character",
            );
            finding.note_at(cx.span(e), "call to `.read_line()` here, which leaves a trailing newline character in the buffer, which in turn will cause the checking to always fail")
        }
        (Some(parent), _) if matches!(cx.kind(parent), ExprKind::Binary(op, ..) if *op == BinOpKind::Eq) =>
        {
            let ExprKind::Binary(_, a, b) = cx.kind(parent) else {
                return;
            };
            let other = if *a == first { *b } else { *a };
            let is_line = matches!(cx.lit(other).map(|lit| lit.kind), Some(LitKind::Str))
                && !cx.text(other).ends_with("\\n\"");
            if !is_line {
                return;
            }
            let finding = Finding::new(
                READ_LINE_WITHOUT_TRIM,
                cx.span(parent),
                "comparing a string literal without trimming the trailing newline character",
            );
            finding.note_at(cx.span(e), "call to `.read_line()` here, which leaves a trailing newline character in the buffer, which in turn will cause the comparison to always fail")
        }
        _ => return,
    };
    let after = cx.span(first).with_lo(cx.span(first).hi);
    cx.lint(
        e,
        finding.suggest("try", after, ".trim_end()", Applicability::Exact),
    );
}

fn seek(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let ExprKind::Call(_, args) = cx.kind(m.args[0]) else {
        return;
    };
    let &[offset] = args.as_slice() else { return };
    if !cx.is_lit(offset, 0) || cx.span(e).from_expansion() {
        return;
    }
    match cx.std_call(m.args[0]) {
        Some("SeekFrom::Current") if cx.msrv(1, 51) => {
            let text = format!(
                "{}.stream_position()",
                cx.text_at(m.receiver, Prec::Postfix, cx.span(e))
            );
            let message = "using `SeekFrom::Current` to start from current position";
            cx.replace(SEEK_FROM_CURRENT, e, message, "replace with", text);
        }
        Some("SeekFrom::Start") if cx.msrv(1, 55) => {
            // `rewind` gives nothing.
            let unwrapped = cx.parent(e).filter(|&p| {
                cx.method(p)
                    .is_some_and(|p| matches!(p.name, "unwrap" | "expect"))
            });
            let is_unused = |e: ExprId| cx.role(e) == Role::Stmt { semi: true };
            let is_tried = cx
                .real_parent(e)
                .is_some_and(|p| cx.tried(p) == Some(e) && is_unused(p));
            if !is_unused(e) && !unwrapped.is_some_and(is_unused) && !is_tried {
                return;
            }
            let span = cx.call_span(e, &m);
            let finding = Finding::new(
                SEEK_TO_START_INSTEAD_OF_REWIND,
                span,
                "used `seek` to go to the start of the stream",
            );
            cx.lint(
                e,
                finding.suggest("replace with", span, "rewind()", Applicability::Exact),
            );
        }
        _ => {}
    }
}

fn join(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let arg = m.args[0];
    let Some(lit) = cx.lit(arg).filter(|_| !cx.span(arg).from_expansion()) else {
        return;
    };
    let value = lit.symbol.as_str();
    if !matches!(lit.kind, LitKind::Str | LitKind::StrRaw(_)) || !value.starts_with(['/', '\\']) {
        return;
    }
    let text = cx.text(arg);
    let quote = text.find('"').unwrap_or_default();
    let is_escaped = lit.kind == LitKind::Str && text[quote + 1..].starts_with("\\\\");
    let relative = format!(
        "{}{}",
        &text[..=quote],
        &text[quote + if is_escaped { 3 } else { 2 }..]
    );
    let finding = Finding::new(
        JOIN_ABSOLUTE_PATHS,
        cx.span(arg),
        "argument to `Path::join` starts with a path separator",
    );
    let finding = finding
        .note("joining a path starting with separator will replace the path instead")
        .suggest(
            "if this is unintentional, try removing the starting separator",
            cx.span(arg),
            relative,
            Applicability::Maybe,
        )
        .suggest(
            "if this is intentional, consider using `Path::new`",
            cx.span(e),
            format!("PathBuf::from({text})"),
            Applicability::Maybe,
        );
    cx.lint(e, finding);
}

fn ends_with(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let Some(lit) = cx
        .lit(m.args[0])
        .filter(|_| !cx.span(m.args[0]).from_expansion())
    else {
        return;
    };
    let value = lit.symbol.as_str();
    let Some(extension) = value.strip_prefix('.') else {
        return;
    };
    let is_known = [
        "git", "svn", "gem", "npm", "vim", "env", "rnd", "ssh", "vnc", "smb", "nvm", "bin",
    ]
    .contains(&extension);
    let allowed = &cx.inputs.conf.allowed_dotfiles;
    if !(1..=3).contains(&extension.len())
        || !extension.chars().all(char::is_alphanumeric)
        || is_known
        || allowed.iter().any(|name| name == extension)
    {
        return;
    }
    let method = if cx.msrv(1, 70) {
        "is_some_and"
    } else {
        "map_or"
    };
    let first = if method == "map_or" { "false, " } else { "" };
    let text = format!(
        "{}.extension().{method}({first}|ext| ext == \"{extension}\")",
        cx.text_at(m.receiver, Prec::Postfix, cx.span(e))
    );
    cx.replace_maybe(
        PATH_ENDS_WITH_EXT,
        e,
        "this looks like a failed attempt at checking for the file extension",
        "try",
        text,
    );
}

fn argument(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    let arg = m.args[0];
    let Some(lit) = cx.lit(arg).filter(|_| !cx.span(arg).from_expansion()) else {
        return;
    };
    if !matches!(lit.kind, LitKind::Str | LitKind::StrRaw(_)) {
        return;
    }
    let Some((first, second)) = lit.symbol.as_str().split_once(' ') else {
        return;
    };
    let is_flag = |text: &str| {
        let name = text.strip_prefix("--").or_else(|| text.strip_prefix('-'));
        name.is_some_and(|name| {
            !name.is_empty()
                && name
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_'))
        })
    };
    if !is_flag(first) || second.contains(' ') || second.is_empty() {
        return;
    }
    let message = "single argument that looks like it should be multiple arguments";
    let edits = vec![
        (m.name_span, "args".to_owned()),
        (cx.span(arg), format!("[{first:?}, {second:?}]")),
    ];
    let finding = Finding::new(SUSPICIOUS_COMMAND_ARG_SPACE, cx.span(arg), message);
    cx.lint(
        e,
        finding.suggest_all(
            "consider splitting the argument",
            edits,
            Applicability::Maybe,
        ),
    );
}

/// `let guard = lock.write().unwrap();`, with a `guard` that can't be written through.
fn write(cx: &BodyCx<'_>, e: ExprId, m: Method<'_>) {
    if !cx.wants(READONLY_WRITE_LOCK) {
        return;
    }
    let Some(unwrapped) = cx
        .parent(e)
        .filter(|&p| cx.std_call(p) == Some("Result::unwrap"))
    else {
        return;
    };
    let Some(local) = cx.let_of(unwrapped).and_then(|(pat, _)| cx.pat_local(pat)) else {
        return;
    };
    let decl = cx.body.local(local);
    if decl.mutable || decl.name.as_str().starts_with('_') {
        return;
    }
    let uses: Vec<ExprId> = (0..cx.body.exprs.len() as u32)
        .map(ExprId)
        .filter(|&u| cx.local(u) == Some(local))
        .collect();
    let is_read = |&u: &ExprId| {
        let is_deref = matches!(
            cx.parent(u).map(|p| cx.kind(p)),
            Some(ExprKind::Unary(UnOp::Deref, _))
        );
        is_deref
            || cx.is_adjusted(u)
            || matches!(
                cx.parent(u).map(|p| cx.kind(p)),
                Some(ExprKind::AddrOf(_, Mutability::Not, _))
            )
    };
    let reads = uses.iter().filter(|&u| is_read(u)).count();
    let drops = uses
        .iter()
        .filter(|&&u| {
            cx.parent(u)
                .is_some_and(|p| cx.std_call(p) == Some("mem::drop"))
        })
        .count();
    if reads == 0 || reads + drops != uses.len() {
        return;
    }
    let text = format!(
        "{}.read()",
        cx.text_at(m.receiver, Prec::Postfix, cx.span(e))
    );
    let message = "this write lock is used only for reading";
    cx.replace_maybe(
        READONLY_WRITE_LOCK,
        e,
        message,
        "consider using a read lock instead",
        text,
    );
}

/// `&MAIN_SEPARATOR.to_string()`
pub fn separator(cx: &BodyCx<'_>, e: ExprId, inner: ExprId) {
    if let Some(m) = cx.std_method(inner, "ToString::to_string")
        && cx.std_path(m.receiver) == Some("path::MAIN_SEPARATOR")
        && cx.msrv(1, 68)
        && matches!(cx.ty_adjusted(e).kind(), Kind::Ref(to, _) if *to.kind() == Kind::Str)
    {
        let message = "taking a reference on `std::path::MAIN_SEPARATOR` conversion to `String`";
        cx.replace(
            MANUAL_MAIN_SEPARATOR_STR,
            e,
            message,
            "replace with",
            "std::path::MAIN_SEPARATOR_STR".to_owned(),
        );
    }
}

/// `file.read(&mut buffer)?;`
pub fn amounts(cx: &BodyCx<'_>, block: &Block) {
    if !cx.wants(UNUSED_IO_AMOUNT) || in_io_impl(cx) {
        return;
    }
    for stmt in &block.stmts {
        if let StmtKind::Expr(e) = stmt.kind
            && stmt.semi
        {
            amount(cx, e);
        }
    }
    if let Some(tail) = block.tail
        && matches!(
            cx.kind(tail),
            ExprKind::If { .. }
                | ExprKind::Match {
                    source: MatchSource::Normal,
                    ..
                }
        )
    {
        amount(cx, tail);
    }
}

fn in_io_impl(cx: &BodyCx<'_>) -> bool {
    let Some(parent) = cx
        .hir
        .parent(cx.body.owner)
        .and_then(|parent| cx.hir.get_item(parent))
    else {
        return false;
    };
    let ItemKind::Impl(i) = &parent.kind else {
        return false;
    };
    let Some(of) = i.of_trait.as_ref().and_then(|of| of.path.res.def_id()) else {
        return false;
    };
    matches!(cx.std_name(of), Some("io::Read" | "io::Write"))
        || !cx.is_local(of) && matches!(cx.hir.name(of).as_str(), "AsyncReadExt" | "AsyncWriteExt")
}

/// `Ok(_)`, `Ok(..)`
fn ignores_ok(cx: &BodyCx<'_>, pat: PatId) -> bool {
    match cx.pat(pat) {
        PatKind::TupleStruct { path, pats, .. } => {
            cx.variant(path) == Some("Ok")
                && pats.iter().all(|&p| matches!(cx.pat(p), PatKind::Wild))
        }
        _ => false,
    }
}

fn amount(cx: &BodyCx<'_>, e: ExprId) {
    match cx.kind(e) {
        ExprKind::If { cond, .. } => {
            if let ExprKind::Let { pat, init } = cx.kind(*cond)
                && ignores_ok(cx, *pat)
            {
                unhandled(cx, *init, cx.span(*cond), Some(*pat));
            }
        }
        ExprKind::Match {
            scrutinee,
            arms,
            source: MatchSource::Normal,
        } => {
            let panics = |arm: &Arm| {
                let name = super::methods::strings::macro_name(cx, cx.peel_blocks(arm.body));
                matches!(
                    name,
                    Some("panic" | "unreachable" | "todo" | "unimplemented")
                )
            };
            let [a, b] = arms.as_slice() else { return };
            let is_err = |arm: &Arm| {
                cx.wrapped_pat(arm.pat)
                    .is_some_and(|(name, _)| name == "Err")
            };
            for (ok, err) in [(a, b), (b, a)] {
                if [ok, err]
                    .iter()
                    .all(|arm| arm.guard.is_none() && !panics(arm))
                    && ignores_ok(cx, ok.pat)
                    && is_err(err)
                {
                    unhandled(cx, *scrutinee, cx.span(*scrutinee), Some(ok.pat));
                }
            }
        }
        _ => unhandled(cx, e, cx.span(e), None),
    }
}

fn unhandled(cx: &BodyCx<'_>, mut e: ExprId, span: urc_span::Span, pat: Option<PatId>) {
    while let Some(inner) = cx.tried(e) {
        e = inner;
    }
    while let ExprKind::MethodCall {
        receiver, segment, ..
    } = cx.kind(e)
        && matches!(
            segment.ident.as_str(),
            "unwrap"
                | "expect"
                | "unwrap_or"
                | "unwrap_or_else"
                | "ok"
                | "is_ok"
                | "is_err"
                | "or_else"
                | "or"
        )
    {
        e = *receiver;
    }
    if let ExprKind::Await(inner) = cx.kind(e) {
        e = *inner;
    }
    let Some(def) = cx.callee(e).filter(|_| cx.method(e).is_some()) else {
        return;
    };
    let (message, help) = match cx.std_name(def) {
        Some("Read::read") => (
            "read amount is not handled",
            "use `Read::read_exact` instead, or handle partial reads",
        ),
        Some("Read::read_vectored") => ("read amount is not handled", ""),
        Some("Write::write") => (
            "written amount is not handled",
            "use `Write::write_all` instead, or handle partial writes",
        ),
        Some("Write::write_vectored") => ("written amount is not handled", ""),
        Some(_) => return,
        None => {
            let Some(of) = cx.hir.parent(def) else { return };
            match (cx.hir.name(of).as_str(), cx.hir.name(def).as_str()) {
                ("AsyncReadExt", "read") => (
                    "read amount is not handled",
                    "use `AsyncReadExt::read_exact` instead, or handle partial reads",
                ),
                ("AsyncReadExt", "read_vectored") => ("read amount is not handled", ""),
                ("AsyncWriteExt", "write") => (
                    "written amount is not handled",
                    "use `AsyncWriteExt::write_all` instead, or handle partial writes",
                ),
                ("AsyncWriteExt", "write_vectored") => ("written amount is not handled", ""),
                _ => return,
            }
        }
    };
    let mut finding = Finding::new(UNUSED_IO_AMOUNT, span, message);
    if !help.is_empty() {
        finding = finding.help(help);
    }
    if let Some(pat) = pat {
        let note = "the result is consumed here, but the amount of I/O bytes remains unhandled";
        finding = finding.note_at(cx.pat_span(pat), note);
    }
    cx.lint(e, finding);
}
