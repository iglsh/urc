//! `rustc -`: the source comes from standard input. Build scripts try things out so.
use std::hash::{Hash, Hasher};
use std::io::Read;
use std::path::PathBuf;
use urc_span::session::{CrateType, Options};

/// Deletes the file when dropped.
pub(crate) struct Source(Option<PathBuf>);

impl Drop for Source {
    fn drop(&mut self) {
        if let Some(path) = &self.0 {
            let _ = std::fs::remove_file(path);
        }
    }
}

/// Puts the source in a file and makes that the input, if standard input was meant.
pub(crate) fn take(opts: &mut Options) -> std::io::Result<Source> {
    if opts.input.as_deref() != Some("-".as_ref()) {
        return Ok(Source(None));
    }
    let mut text = Vec::new();
    std::io::stdin().read_to_end(&mut text)?;
    let text = String::from_utf8(text)
        .map_err(|_| std::io::Error::other("the input isn't valid UTF-8"))?;
    let library = |kind: &CrateType| {
        matches!(
            kind,
            CrateType::Lib | CrateType::Rlib | CrateType::Dylib | CrateType::ProcMacro
        )
    };
    // Those who use a library read its source again.
    let kept = opts.crate_types.iter().any(library);
    let directory = crate::sysroot::cache_directory().unwrap_or_else(std::env::temp_dir);
    let directory = directory.join("stdin");
    std::fs::create_dir_all(&directory)?;
    let mut hasher = std::hash::DefaultHasher::new();
    text.hash(&mut hasher);
    let name = format!("{:016x}", hasher.finish());
    let own = directory.join(format!("{name}-{}.rs", std::process::id()));
    std::fs::write(&own, text)?;
    let path = if kept {
        let path = directory.join(format!("{name}.rs"));
        std::fs::rename(&own, &path)?;
        path
    } else {
        own
    };
    #[cfg(unix)]
    read_again(&path)?;
    urc_span::set_stdin(&path);
    opts.input = Some(path.clone());
    opts.crate_name.get_or_insert_with(|| "rust_out".into());
    Ok(Source((!kept).then_some(path)))
}

/// Makes standard input this file: loading an image can start the process over.
#[cfg(unix)]
fn read_again(path: &std::path::Path) -> std::io::Result<()> {
    use std::os::fd::AsRawFd;
    unsafe extern "C" {
        fn dup2(from: i32, to: i32) -> i32;
    }
    let file = std::fs::File::open(path)?;
    // SAFETY: both are open. Nothing else reads from standard input.
    match unsafe { dup2(file.as_raw_fd(), 0) } {
        -1 => Err(std::io::Error::last_os_error()),
        _ => Ok(()),
    }
}
