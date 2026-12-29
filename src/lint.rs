//! Runs the linter on a crate that was compiled without errors.

use std::io::Write;
use std::path::PathBuf;
pub use urc_lint::conf::file as settings;
pub use urc_lint::lint::{Group, Level, LintId, explain};
use urc_resolve::{CrateNum, Resolver};
use urc_span::session::{ErrorFormat, Options, Session};

pub(crate) fn options(opts: &Options, flags: Vec<(String, String)>) -> urc_lint::Options {
    let level = |flag: &str| match flag {
        "-A" | "--allow" => Level::Allow,
        "-W" | "--warn" => Level::Warn,
        "--force-warn" => Level::ForceWarn,
        "-D" | "--deny" => Level::Deny,
        _ => Level::Forbid,
    };
    let directory = std::env::var_os("CARGO_MANIFEST_DIR").map(PathBuf::from);
    let rust_version = std::env::var("CARGO_PKG_RUST_VERSION").ok();
    urc_lint::Options {
        flags: (flags.iter())
            .flat_map(|(flag, names)| {
                names
                    .split(',')
                    .map(|name| (level(flag), name.trim().to_owned()))
            })
            .collect(),
        cap: opts.cap_lints.as_deref().and_then(Level::parse),
        directory: directory.unwrap_or_else(|| PathBuf::from(".")),
        rust_version: rust_version.filter(|version| !version.is_empty()),
        is_test: opts.test,
    }
}

/// Prints what the linter finds. Returns whether some of it is an error.
pub(crate) fn check(
    sess: &Session,
    resolver: &Resolver<'_>,
    tcx: &urc_ty::TyCtxt<'_>,
    options: &urc_lint::Options,
) -> bool {
    let reports = match urc_lint::run(resolver, tcx, CrateNum::LOCAL, options) {
        Ok(reports) => reports,
        Err(error) => {
            eprintln!("error: {error}");
            return true;
        }
    };
    let mut out = String::new();
    for report in &reports {
        if sess.opts.error_format == ErrorFormat::Json {
            out += &report.json(sess.opts.color).to_string();
            out.push('\n');
        } else {
            out += &report.render(sess.opts.color);
        }
    }
    let _ = std::io::stderr().lock().write_all(out.as_bytes());
    reports.iter().any(urc_lint::diag::Report::is_error)
}
