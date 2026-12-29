//! `clippy.toml`.

use crate::lint::levels::Msrv;
use serde_json::{Map, Value};
use std::path::{Path, PathBuf};

/// The names that `disallowed_names`, `doc_valid_idents` and the like go by are added to with
/// `".."`.
macro_rules! conf {
    ($($name:ident: $ty:ty = $default:expr,)*) => {
        #[derive(Clone, Debug)]
        pub struct Conf { $(pub $name: $ty,)* }

        impl Default for Conf {
            fn default() -> Conf {
                Conf { $($name: $default,)* }
            }
        }

        impl Conf {
            fn read(table: &Map<String, Value>) -> Result<Conf, String> {
                let mut conf = Conf::default();
                $(if let Some(value) = table.get(&stringify!($name).replace('_', "-")) {
                    conf.$name = Setting::read(value, &conf.$name)
                        .ok_or_else(|| format!("invalid value for `{}`", stringify!($name).replace('_', "-")))?;
                })*
                Ok(conf)
            }
        }
    };
}

fn strings(names: &[&str]) -> Vec<String> {
    names.iter().map(|name| (*name).to_owned()).collect()
}

conf! {
    absolute_paths_allowed_crates: Vec<String> = Vec::new(),
    absolute_paths_max_segments: u64 = 2,
    accept_comment_above_attributes: bool = true,
    accept_comment_above_statement: bool = true,
    allow_comparison_to_zero: bool = true,
    allow_dbg_in_tests: bool = false,
    allow_exact_repetitions: bool = true,
    allow_expect_in_consts: bool = true,
    allow_expect_in_tests: bool = false,
    allow_indexing_slicing_in_tests: bool = false,
    allow_mixed_uninlined_format_args: bool = true,
    allow_one_hash_in_raw_strings: bool = false,
    allow_panic_in_tests: bool = false,
    allow_print_in_tests: bool = false,
    allow_private_module_inception: bool = false,
    allow_unwrap_in_consts: bool = true,
    allow_unwrap_in_tests: bool = false,
    allow_useless_vec_in_tests: bool = false,
    allowed_dotfiles: Vec<String> = Vec::new(),
    allowed_idents_below_min_chars: Vec<String> = strings(&["i", "j", "x", "y", "z", "w", "n"]),
    allowed_wildcard_imports: Vec<String> = Vec::new(),
    array_size_threshold: u64 = 16 * 1024,
    avoid_breaking_exported_api: bool = true,
    check_grouped_late_init: bool = true,
    check_private_items: bool = false,
    cognitive_complexity_threshold: u64 = 25,
    const_literal_digits_threshold: u64 = 30,
    disallowed_macros: Vec<Disallowed> = Vec::new(),
    disallowed_methods: Vec<Disallowed> = Vec::new(),
    disallowed_names: Vec<String> = strings(&["foo", "baz", "quux"]),
    disallowed_types: Vec<Disallowed> = Vec::new(),
    doc_valid_idents: Vec<String> = strings(&[
        "KiB", "MiB", "GiB", "TiB", "PiB", "EiB", "MHz", "GHz", "THz", "AccessKit", "CoAP",
        "CoreFoundation", "CoreGraphics", "CoreText", "DevOps", "Direct2D", "Direct3D",
        "DirectWrite", "DirectX", "ECMAScript", "GPLv2", "GPLv3", "GitHub", "GitLab", "IPv4",
        "IPv6", "InfiniBand", "RoCE", "ClojureScript", "CoffeeScript", "JavaScript",
        "PostScript", "PureScript", "TypeScript", "PowerPC", "PowerShell", "WebAssembly", "NaN",
        "NaNs", "OAuth", "GraphQL", "SQLite", "MySQL", "PostgreSQL", "MariaDB", "MongoDB",
        "OCaml", "OpenAL", "OpenDNS", "OpenGL", "OpenMP", "OpenSSH", "OpenSSL", "OpenStreetMap",
        "OpenTelemetry", "OpenType", "WebAuthn", "WebGL", "WebGL2", "WebGPU", "WebRTC",
        "WebSocket", "WebTransport", "WebP", "OpenExr", "YCbCr", "sRGB", "TensorFlow",
        "TrueType", "iOS", "macOS", "FreeBSD", "NetBSD", "OpenBSD", "NixOS", "TeX", "LaTeX",
        "BibTeX", "BibLaTeX", "MinGW", "CamelCase", "x86_64", "CommonMark", "IntelliJ",
    ]),
    enum_variant_name_threshold: u64 = 3,
    enum_variant_size_threshold: u64 = 200,
    excessive_nesting_threshold: u64 = 0,
    ignore_interior_mutability: Vec<String> = strings(&["bytes::Bytes"]),
    large_error_threshold: u64 = 128,
    lint_commented_code: bool = false,
    literal_representation_threshold: u64 = 16384,
    matches_for_let_else: String = "WellKnownTypes".to_owned(),
    max_fn_params_bools: u64 = 3,
    max_struct_bools: u64 = 3,
    max_trait_bounds: u64 = 3,
    min_ident_chars_threshold: u64 = 1,
    msrv: Option<String> = None,
    pass_by_value_size_limit: u64 = 256,
    single_char_binding_names_threshold: u64 = 4,
    struct_field_name_threshold: u64 = 3,
    suppress_restriction_lint_in_const: bool = false,
    too_large_for_stack: u64 = 200,
    too_many_arguments_threshold: u64 = 7,
    too_many_lines_threshold: u64 = 100,
    trivial_copy_size_limit: Option<u64> = None,
    type_complexity_threshold: u64 = 250,
    unnecessary_box_size: u64 = 128,
    unreadable_literal_lint_fractions: bool = true,
    upper_case_acronyms_aggressive: bool = false,
    vec_box_size_threshold: u64 = 4096,
    verbose_bit_mask_threshold: u64 = 1,
    warn_on_all_wildcard_imports: bool = false,
}

/// An entry of `disallowed-methods` and its kin.
#[derive(Clone, Debug)]
pub struct Disallowed {
    pub path: String,
    pub reason: Option<String>,
}

trait Setting: Sized {
    fn read(value: &Value, default: &Self) -> Option<Self>;
}

impl Setting for u64 {
    fn read(value: &Value, _: &u64) -> Option<u64> {
        value.as_u64()
    }
}

impl Setting for bool {
    fn read(value: &Value, _: &bool) -> Option<bool> {
        value.as_bool()
    }
}

impl Setting for String {
    fn read(value: &Value, _: &String) -> Option<String> {
        value.as_str().map(str::to_owned)
    }
}

impl<T: Setting + Default> Setting for Option<T> {
    fn read(value: &Value, _: &Self) -> Option<Self> {
        T::read(value, &T::default()).map(Some)
    }
}

impl Setting for Disallowed {
    fn read(value: &Value, _: &Self) -> Option<Self> {
        let text = |value: &Value| value.as_str().map(str::to_owned);
        Some(match value {
            Value::String(path) => Disallowed {
                path: path.clone(),
                reason: None,
            },
            _ => Disallowed {
                path: text(value.get("path")?)?,
                reason: value.get("reason").and_then(text),
            },
        })
    }
}

impl Setting for Vec<Disallowed> {
    fn read(value: &Value, _: &Self) -> Option<Self> {
        let none = Disallowed {
            path: String::new(),
            reason: None,
        };
        value
            .as_array()?
            .iter()
            .map(|value| Disallowed::read(value, &none))
            .collect()
    }
}

impl Setting for Vec<String> {
    /// `".."` stands for the defaults.
    fn read(value: &Value, default: &Self) -> Option<Self> {
        let mut out = Vec::new();
        for value in value.as_array()? {
            match value.as_str()? {
                ".." => out.extend(default.iter().cloned()),
                name => out.push(name.to_owned()),
            }
        }
        Some(out)
    }
}

impl Conf {
    /// Reads the file for a package in `directory`: there, or in the nearest directory above
    /// that has one.
    pub fn load(directory: &Path) -> Result<Conf, String> {
        let Some(file) = file(directory) else {
            return Ok(Conf::default());
        };
        let failed = |error: String| format!("error reading `{}`: {error}", file.display());
        let text = std::fs::read_to_string(&file).map_err(|error| failed(error.to_string()))?;
        let conf = Conf::read(&toml(&text).map_err(failed)?).map_err(failed)?;
        match &conf.msrv {
            Some(msrv) if Msrv::parse(msrv).is_none() => {
                Err(failed(format!("`{msrv}` isn't a version of Rust")))
            }
            _ => Ok(conf),
        }
    }
}

/// As much of TOML as such files have: top-level keys with strings, numbers, booleans, arrays
/// and tables, and `[[name]]`.
/// The settings that hold for a package: in its directory or in one above.
pub fn file(directory: &Path) -> Option<PathBuf> {
    let directory = match std::env::var_os("CLIPPY_CONF_DIR") {
        Some(directory) => directory.into(),
        None => directory.to_owned(),
    };
    let directory = directory.canonicalize().unwrap_or(directory);
    (directory.ancestors())
        .flat_map(|directory| [".clippy.toml", "clippy.toml"].map(|name| directory.join(name)))
        .find(|file| file.is_file())
}

fn toml(text: &str) -> Result<Map<String, Value>, String> {
    let mut parser = Toml { text, at: 0 };
    let mut root = Map::new();
    let mut section: Option<(String, bool)> = None;
    loop {
        parser.skip(true);
        let Some(next) = parser.peek() else {
            return Ok(root);
        };
        if next == '[' {
            let is_array = parser.text[parser.at..].starts_with("[[");
            parser.at += 1 + is_array as usize;
            let name = parser.key()?;
            parser.expect(']')?;
            if is_array {
                parser.expect(']')?;
                let list = root
                    .entry(name.clone())
                    .or_insert_with(|| Value::Array(Vec::new()));
                if let Value::Array(list) = list {
                    list.push(Value::Object(Map::new()));
                }
            } else {
                root.insert(name.clone(), Value::Object(Map::new()));
            }
            section = Some((name, is_array));
            continue;
        }
        let (key, value) = parser.entry()?;
        let table = match &section {
            None => Some(&mut root),
            Some((name, false)) => root.get_mut(name).and_then(Value::as_object_mut),
            Some((name, true)) => (root.get_mut(name).and_then(Value::as_array_mut))
                .and_then(|list| list.last_mut()?.as_object_mut()),
        };
        table.ok_or("a table is defined twice")?.insert(key, value);
    }
}

struct Toml<'a> {
    text: &'a str,
    at: usize,
}

impl Toml<'_> {
    fn peek(&self) -> Option<char> {
        self.text[self.at..].chars().next()
    }

    fn skip(&mut self, lines: bool) {
        while let Some(c) = self.peek() {
            match c {
                '#' => {
                    self.at += self.text[self.at..]
                        .find('\n')
                        .unwrap_or(self.text.len() - self.at)
                }
                '\n' if !lines => return,
                c if c.is_whitespace() => self.at += c.len_utf8(),
                _ => return,
            }
        }
    }

    fn expect(&mut self, wanted: char) -> Result<(), String> {
        self.skip(false);
        if self.peek() != Some(wanted) {
            let line = self.text[..self.at].matches('\n').count() + 1;
            return Err(format!("expected `{wanted}` at line {line}"));
        }
        self.at += 1;
        Ok(())
    }

    fn key(&mut self) -> Result<String, String> {
        self.skip(false);
        if let Some('"' | '\'') = self.peek() {
            return match self.value()? {
                Value::String(key) => Ok(key),
                _ => Err("expected a key".to_owned()),
            };
        }
        let rest = &self.text[self.at..];
        let is_key = |c: char| c.is_ascii_alphanumeric() || matches!(c, '-' | '_');
        let end = rest.find(|c| !is_key(c)).unwrap_or(rest.len());
        if end == 0 {
            let line = self.text[..self.at].matches('\n').count() + 1;
            return Err(format!("expected a key at line {line}"));
        }
        self.at += end;
        Ok(rest[..end].to_owned())
    }

    fn entry(&mut self) -> Result<(String, Value), String> {
        let key = self.key()?;
        self.expect('=')?;
        Ok((key, self.value()?))
    }

    fn value(&mut self) -> Result<Value, String> {
        self.skip(false);
        let rest = &self.text[self.at..];
        match self.peek().ok_or("expected a value")? {
            quote @ ('"' | '\'') => {
                let mut out = String::new();
                let mut chars = rest.char_indices().skip(1);
                while let Some((at, c)) = chars.next() {
                    match c {
                        c if c == quote => {
                            self.at += at + 1;
                            return Ok(Value::String(out));
                        }
                        '\\' if quote == '"' => match chars.next() {
                            Some((_, 'n')) => out.push('\n'),
                            Some((_, 't')) => out.push('\t'),
                            Some((_, c)) => out.push(c),
                            None => break,
                        },
                        '\n' => break,
                        c => out.push(c),
                    }
                }
                Err("unterminated string".to_owned())
            }
            '[' => {
                self.at += 1;
                let mut list = Vec::new();
                loop {
                    self.skip(true);
                    if self.peek() == Some(']') {
                        self.at += 1;
                        return Ok(Value::Array(list));
                    }
                    list.push(self.value()?);
                    self.skip(true);
                    if self.peek() == Some(',') {
                        self.at += 1;
                    } else if self.peek() != Some(']') {
                        return Err("expected `,` or `]` in an array".to_owned());
                    }
                }
            }
            '{' => {
                self.at += 1;
                let mut table = Map::new();
                loop {
                    self.skip(true);
                    if self.peek() == Some('}') {
                        self.at += 1;
                        return Ok(Value::Object(table));
                    }
                    let (key, value) = self.entry()?;
                    table.insert(key, value);
                    self.skip(true);
                    if self.peek() == Some(',') {
                        self.at += 1;
                    } else if self.peek() != Some('}') {
                        return Err("expected `,` or `}` in a table".to_owned());
                    }
                }
            }
            _ => {
                let is_word =
                    |c: char| c.is_ascii_alphanumeric() || matches!(c, '-' | '+' | '_' | '.');
                let end = rest.find(|c| !is_word(c)).unwrap_or(rest.len());
                self.at += end;
                let word = rest[..end].replace('_', "");
                serde_json::from_str(&word).map_err(|_| format!("`{}` isn't a value", &rest[..end]))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_settings() {
        let text = "# c\nmsrv = \"1.70\"\ntoo-many-lines-threshold = 1_0 # d\n\
            disallowed-names = [\"a\", \"..\",\n]\n\
            disallowed-methods = [\"x::y\", { path = \"z\", reason = 'no' }]\n";
        let conf = Conf::read(&toml(text).unwrap()).unwrap();
        assert_eq!(conf.msrv.as_deref(), Some("1.70"));
        assert_eq!(conf.too_many_lines_threshold, 10);
        assert_eq!(conf.disallowed_names, ["a", "foo", "baz", "quux"]);
        assert_eq!(conf.disallowed_methods[1].reason.as_deref(), Some("no"));
    }

    #[test]
    fn says_what_is_wrong() {
        assert!(toml("a = ").is_err());
        assert!(toml("a b").is_err());
        assert!(Conf::read(&toml("msrv = 1").unwrap()).is_err());
    }
}
