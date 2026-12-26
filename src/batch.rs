//! Shared dependency context for workspace checking and native compilation.
//! Every requested producer is validated before native artifacts are staged.
use crate::args::{self, Command, DevFlags};
use serde_json::Value;
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use urc_span::session::{CrateType, EmitKind, ExternEntry, Options, SourceContext};

pub(crate) struct NativeJob {
    pub options: Options,
    pub interface: PathBuf,
    pub directory: PathBuf,
    pub out_dir: PathBuf,
    pub output: Option<PathBuf>,
    pub environment: Vec<(String, String)>,
}
struct Prepared {
    options: Options,
    jobs: Vec<NativeJob>,
    results: Option<PathBuf>,
}

pub(crate) struct Directory(PathBuf);
impl Directory {
    pub fn enter(path: &Path) -> std::io::Result<Self> {
        let previous = std::env::current_dir()?;
        std::env::set_current_dir(path)?;
        urc_resolve::forget_current_directory();
        Ok(Self(previous))
    }
}
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::env::set_current_dir(&self.0);
        urc_resolve::forget_current_directory();
    }
}

pub(crate) fn run(manifest: &Path, native: bool) -> i32 {
    match prepare(manifest, native) {
        Ok(Prepared {
            options,
            jobs,
            results,
        }) => {
            let pool = rayon::ThreadPoolBuilder::new()
                .stack_size(urc_syntax::PARSER_STACK_SIZE)
                .start_handler(urc_syntax::parser_thread_start)
                .num_threads(options.threads)
                .build();
            match pool {
                Ok(pool) => pool.install(|| {
                    let mut outputs = Vec::new();
                    let code =
                        crate::compile_jobs(options, DevFlags::default(), &jobs, &mut outputs);
                    if code == 0
                        && let Some(path) = results
                    {
                        let result = serde_json::to_vec(&outputs)
                            .map_err(std::io::Error::other)
                            .and_then(|bytes| std::fs::write(path, bytes));
                        if let Err(error) = result {
                            eprintln!("error: cannot record native outputs: {error}");
                            return 1;
                        }
                    }
                    code
                }),
                Err(error) => {
                    eprintln!("error: cannot start workspace checker: {error}");
                    1
                }
            }
        }
        Err(error) => {
            eprintln!("error: invalid workspace check manifest: {error}");
            1
        }
    }
}

fn absolute(directory: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_owned()
    } else {
        directory.join(path)
    }
}

fn progress(interface: &Path, phase: &str, finished: bool) {
    eprintln!(
        "{}",
        serde_json::json!({"$message_type":"urc-progress",
        "interface":interface,"phase":phase,"finished":finished})
    );
}

fn prepare(manifest: &Path, native: bool) -> Result<Prepared, String> {
    let manifest = manifest.canonicalize().map_err(|error| error.to_string())?;
    let data: Value =
        serde_json::from_slice(&std::fs::read(&manifest).map_err(|error| error.to_string())?)
            .map_err(|error| error.to_string())?;
    let units = data
        .get("units")
        .and_then(Value::as_array)
        .ok_or("expected units array")?;
    if units.is_empty() {
        return Err("no source units".into());
    }
    let staging = data
        .get("staging")
        .and_then(Value::as_str)
        .map(PathBuf::from);
    let results = data
        .get("results")
        .and_then(Value::as_str)
        .map(PathBuf::from);
    if native && (staging.is_none() || results.is_none()) {
        return Err("native builds require staging and results paths".into());
    }
    let mut jobs = Vec::new();
    let mut options: Option<Options> = None;
    let mut has_checked = false;
    let mut contexts = Vec::new();
    let mut externs = Vec::new();
    let mut search_paths = Vec::new();
    let mut artifacts = Vec::new();
    let mut interfaces = Vec::new();
    let mut producer_interfaces = HashSet::new();
    for unit in units {
        let directory = unit
            .get("cwd")
            .and_then(Value::as_str)
            .ok_or("unit has no cwd")?;
        let directory = Path::new(directory)
            .canonicalize()
            .map_err(|error| error.to_string())?;
        let arguments = unit
            .get("args")
            .and_then(Value::as_array)
            .ok_or("unit has no args")?
            .iter()
            .map(|argument| {
                argument
                    .as_str()
                    .map(str::to_owned)
                    .ok_or("non-string argument")
            })
            .collect::<Result<Vec<_>, _>>()?;
        let Command::Compile(mut parsed, _) = args::parse(arguments)? else {
            return Err("unit is not a compile command".into());
        };
        if parsed.crate_types.is_empty() {
            parsed.crate_types.push(CrateType::Bin);
        }
        if parsed.crate_types.contains(&CrateType::ProcMacro) {
            return Err("host macros must be compiled before checking".into());
        }
        let input = parsed.input.clone().ok_or("unit has no source input")?;
        let source = absolute(&directory, &input)
            .canonicalize()
            .map_err(|error| error.to_string())?;
        let name = parsed.crate_name.clone().unwrap_or_else(|| {
            source
                .file_stem()
                .unwrap()
                .to_string_lossy()
                .replace('-', "_")
        });
        let output = absolute(
            &directory,
            parsed.out_dir.as_deref().unwrap_or(Path::new(".")),
        );
        let interface = unit
            .get("interface")
            .and_then(Value::as_str)
            .map(|path| absolute(&directory, Path::new(path)))
            .unwrap_or_else(|| output.join(format!("lib{name}{}.rmeta", parsed.extra_filename)));
        if !producer_interfaces.insert(interface.clone()) {
            return Err(format!(
                "duplicate producer interface `{}`",
                interface.display()
            ));
        }
        if !interface.is_file() {
            return Err(format!(
                "source interface `{}` is missing",
                interface.display()
            ));
        }
        {
            use std::io::Read;
            let mut magic = [0; b"URC_META\n".len()];
            std::fs::File::open(&interface)
                .and_then(|mut file| file.read_exact(&mut magic))
                .map_err(|error| format!("cannot read `{}`: {error}", interface.display()))?;
            if &magic != b"URC_META\n" {
                return Err(format!(
                    "`{}` is not a source interface",
                    interface.display()
                ));
            }
        }
        let environment = unit
            .get("env")
            .and_then(Value::as_object)
            .ok_or("unit has no env object")?
            .iter()
            .map(|(key, value)| {
                value
                    .as_str()
                    .map(|value| (key.clone(), value.to_owned()))
                    .ok_or("non-string environment value")
            })
            .collect::<Result<Vec<_>, _>>()?;
        let check = unit.get("check").and_then(Value::as_bool).unwrap_or(true);
        interfaces.push(interface.clone());
        for external in &parsed.externs {
            if let Some(path) = &external.path {
                let path = absolute(&directory, path);
                if !artifacts.contains(&path) {
                    artifacts.push(path);
                }
            }
        }
        if native
            && check
            && parsed.crate_types.iter().any(|kind| {
                matches!(
                    kind,
                    CrateType::Bin | CrateType::Cdylib | CrateType::Dylib | CrateType::Staticlib
                )
            })
        {
            let mut native_options = (*parsed).clone();
            let stage = staging.as_ref().unwrap().join(jobs.len().to_string());
            std::fs::create_dir_all(&stage).map_err(|error| error.to_string())?;
            let original_output = native_options
                .output
                .as_ref()
                .map(|path| absolute(&directory, path));
            native_options.output = original_output
                .as_ref()
                .map(|path| stage.join(path.file_name().unwrap()));
            native_options.out_dir = Some(stage);
            native_options.json_artifacts = true;
            jobs.push(NativeJob {
                options: native_options,
                interface: interface.clone(),
                directory: directory.clone(),
                out_dir: output.clone(),
                output: original_output,
                environment: environment.clone(),
            });
        }
        contexts.push(SourceContext {
            source,
            interface: interface.clone(),
            input,
            directory: directory.clone(),
            environment,
            missing: Vec::new(),
            check: unit.get("check").and_then(Value::as_bool).unwrap_or(true),
        });
        if check {
            externs.push(ExternEntry {
                name,
                path: Some(interface),
            });
        }
        for (kind, path) in &parsed.search_paths {
            let entry = (kind.clone(), absolute(&directory, path));
            if !search_paths.contains(&entry) {
                search_paths.push(entry);
            }
        }
        // What a program is compiled with counts, rather than its dependencies.
        let first_checked = check && !has_checked;
        has_checked |= check;
        if let Some(options) = &options {
            if options.target.triple != parsed.target.triple || options.sysroot != parsed.sysroot {
                return Err("source units use different targets or sysroots".into());
            }
        }
        if options.is_none() || first_checked {
            options = Some(*parsed);
        }
    }
    let work = manifest
        .parent()
        .unwrap()
        .join(format!("check-{}", std::process::id()));
    std::fs::create_dir_all(&work).map_err(|error| error.to_string())?;
    let input = work.join("workspace.rs");
    std::fs::write(&input, "#![no_core]\n").map_err(|error| error.to_string())?;
    let mut options = options.unwrap();
    options.input = Some(input);
    options.crate_name = Some("__urc_workspace_check".into());
    options.crate_types = vec![CrateType::Lib];
    options.emit = vec![(EmitKind::Metadata, None)];
    options.output = None;
    options.out_dir = Some(work);
    options.externs = externs;
    options.search_paths = search_paths;
    options.source_contexts = contexts;
    interfaces.extend(artifacts);
    options.batch_artifacts = interfaces;
    options.batch_check = true;
    if data
        .get("progress")
        .and_then(Value::as_bool)
        .unwrap_or(false)
    {
        options.progress = Some(progress);
    }
    options.batch_native = native && !jobs.is_empty();
    options.json_artifacts = false;
    options.time_passes = data
        .get("timings")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    options.threads = data
        .get("threads")
        .and_then(Value::as_u64)
        .unwrap_or_else(|| {
            std::thread::available_parallelism().map_or(1, |threads| threads.get() as u64)
        }) as usize;
    if options.threads == 0 {
        return Err("threads must be positive".into());
    }
    Ok(Prepared {
        options,
        jobs,
        results,
    })
}
