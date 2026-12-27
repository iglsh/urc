//! `#![crate_type = "lib"]` and `#![crate_name = "x"]`: options written in the source. They are
//! needed before anything is loaded, so this looks for them without the parser.
use std::path::Path;
use urc_span::session::{CrateType, Options};

/// Fills in what the command line left open.
pub(crate) fn apply(opts: &mut Options) -> Result<(), String> {
    let named = opts.crate_name.is_some();
    let typed = !opts.crate_types.is_empty() || opts.test;
    if !(named && typed)
        && let Some(input) = opts.input.as_deref()
        && let Ok(text) = std::fs::read_to_string(input)
        && let text = with_given(opts, text)
        && (text.contains("crate_type") || text.contains("crate_name"))
    {
        for (key, value) in name_values(&text) {
            match key {
                "crate_name" if !named => {
                    check_name(value, input)?;
                    opts.crate_name.get_or_insert_with(|| value.to_owned());
                }
                "crate_type" if !typed => {
                    let kind = CrateType::parse(value)
                        .ok_or_else(|| format!("invalid `crate_type` value: `{value}`"))?;
                    if !opts.crate_types.contains(&kind) {
                        opts.crate_types.push(kind);
                    }
                }
                _ => {}
            }
        }
    }
    if opts.crate_types.is_empty() {
        opts.crate_types.push(CrateType::Bin);
    }
    Ok(())
}

/// The source after the attributes of `-Zcrate-attr=…`.
fn with_given(opts: &Options, text: String) -> String {
    let given = (opts.ignored.iter()).filter_map(|flag| flag.strip_prefix("-Z crate-attr="));
    let given: String = given.map(|attr| format!("#![{attr}]\n")).collect();
    given + &text
}

fn check_name(name: &str, input: &Path) -> Result<(), String> {
    if name.is_empty() || !name.chars().all(|c| c.is_alphanumeric() || c == '_') {
        return Err(format!(
            "invalid crate name `{name}` in `{}`",
            input.display()
        ));
    }
    Ok(())
}

/// The `#![key = "value"]` at the start of a file.
fn name_values(text: &str) -> Vec<(&str, &str)> {
    let mut found = Vec::new();
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let mut rest = text;
    if rest.starts_with("#!") && !after_blanks(&rest[2..]).starts_with('[') {
        rest = rest.find('\n').map_or("", |end| &rest[end..]);
    }
    loop {
        rest = after_blanks(rest);
        let Some(inner) = rest
            .strip_prefix('#')
            .and_then(|rest| after_blanks(rest).strip_prefix('!'))
            .and_then(|rest| after_blanks(rest).strip_prefix('['))
        else {
            return found;
        };
        let Some(end) = closing(inner) else {
            return found;
        };
        if let Some((key, value)) = inner[..end].split_once('=')
            && let Some(value) = value.trim().strip_prefix('"')
            && let Some(value) = value.strip_suffix('"')
        {
            found.push((key.trim(), value));
        }
        rest = &inner[end + 1..];
    }
}

/// Without the whitespace and comments it starts with.
fn after_blanks(mut text: &str) -> &str {
    loop {
        text = text.trim_start();
        if text.starts_with("//") {
            text = text.find('\n').map_or("", |end| &text[end..]);
        } else if text.starts_with("/*") {
            text = &text[block_comment(text)..];
        } else {
            return text;
        }
    }
}

/// How long the block comment is that this starts with.
fn block_comment(text: &str) -> usize {
    let bytes = text.as_bytes();
    let (mut at, mut depth) = (0, 0);
    while at + 1 < bytes.len() {
        match &bytes[at..at + 2] {
            b"/*" => depth += 1,
            b"*/" => depth -= 1,
            _ => {
                at += 1;
                continue;
            }
        }
        at += 2;
        if depth == 0 {
            return at;
        }
    }
    text.len()
}

/// Where the bracket closes that was opened before this.
fn closing(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let (mut at, mut depth) = (0, 0);
    while at < bytes.len() {
        match bytes[at] {
            b'[' => depth += 1,
            b']' if depth == 0 => return Some(at),
            b']' => depth -= 1,
            b'"' => {
                at += 1;
                while *bytes.get(at)? != b'"' {
                    at += 1 + usize::from(bytes[at] == b'\\');
                }
            }
            b'/' if bytes.get(at + 1) == Some(&b'/') => {
                at += text[at..].find('\n')?;
            }
            b'/' if bytes.get(at + 1) == Some(&b'*') => {
                at += block_comment(&text[at..]);
                continue;
            }
            _ => {}
        }
        at += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    #[test]
    fn options_in_the_source() {
        let text = "#!/usr/bin/env x\n//! a [doc]\n/* a /* b */ */ #![feature(x, y = \"]\")]\n\
             # ! [crate_type = \"lib\"] // z\n#![crate_name=\"n\"]\nfn f() {}\n#![crate_name = \"m\"]";
        assert_eq!(
            super::name_values(text),
            [("crate_type", "lib"), ("crate_name", "n")]
        );
    }
}
