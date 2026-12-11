//! Native dependencies of source-backed libraries must survive until final linking.
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use urc_span::session::Options;

pub(crate) struct Inputs {
    pub libs: Vec<(String, String)>,
    pub search_paths: Vec<(String, PathBuf)>,
}

impl Inputs {
    pub fn collect(options: &Options) -> Self {
        let mut inputs = Self {
            libs: options.link_libs.clone(),
            search_paths: options.search_paths.clone(),
        };
        let mut seen = HashSet::new();
        for dependency in &options.externs {
            if let Some(path) = &dependency.path {
                inputs.dependency(path, &mut seen);
            }
        }
        inputs
    }

    fn dependency(&mut self, artifact: &Path, seen: &mut HashSet<PathBuf>) {
        let metadata = artifact.with_extension("rmeta");
        let metadata = metadata.canonicalize().unwrap_or(metadata);
        if !seen.insert(metadata.clone()) {
            return;
        }
        let Ok(content) = std::fs::read_to_string(metadata) else {
            return;
        };
        if !content.starts_with("URC_META\n") {
            return;
        }
        for line in content.lines() {
            if let Some(value) = line.strip_prefix("native-lib=") {
                if let Some((kind, name)) = value.split_once('=') {
                    let library = (kind.to_owned(), name.to_owned());
                    if !self.libs.contains(&library) {
                        self.libs.push(library);
                    }
                }
            } else if let Some(value) = line.strip_prefix("native-search=") {
                if let Some((kind, path)) = value.split_once('=') {
                    let search = (kind.to_owned(), PathBuf::from(path));
                    if !self.search_paths.contains(&search) {
                        self.search_paths.push(search);
                    }
                }
            }
        }
        // Dependents precede their dependencies for static archive lookup.
        for dependency in content
            .lines()
            .filter_map(|line| line.strip_prefix("extern="))
        {
            if let Some((_, path)) = dependency.split_once('=') {
                self.dependency(Path::new(path), seen);
            }
        }
    }
}
