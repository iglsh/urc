//! More threads for large crates while other cores are idle.
//!
//! A build tool starts many compilers at once, each with few threads. The largest are often
//! still running when the others are done, so they take over the free cores: every thread
//! beyond the first ones waits for a token of the build's jobserver before it works.

use std::sync::{Condvar, Mutex, OnceLock};

/// Fewer pieces of work than this aren't worth starting threads.
const WORTH_IT: usize = 128;
/// Nor fewer than this waking those there are.
const WORTH_WAKING: usize = 4;

static JOBSERVER: OnceLock<jobserver::Client> = OnceLock::new();
static WIDE: OnceLock<Option<Wide>> = OnceLock::new();
static TOKENS: Mutex<Tokens> = Mutex::new(Tokens {
    held: Vec::new(),
    came: 0,
    done: false,
});
static CAME: Condvar = Condvar::new();

struct Tokens {
    held: Vec<jobserver::Acquired>,
    came: usize,
    done: bool,
}

struct Wide {
    pool: rayon::ThreadPool,
    /// Asks for the tokens; stops when it's dropped.
    helper: Mutex<Option<jobserver::HelperThread>>,
}

/// Finds the jobserver of the build this compiler is part of.
pub fn find_jobserver() {
    // SAFETY: what the environment names are pipes that were inherited, which is checked.
    let found = unsafe { jobserver::Client::from_env_ext(true) };
    if let Ok(client) = found.client {
        let _ = JOBSERVER.set(client);
    }
}

/// Does work that consists of `pieces` with as many threads as there are cores for.
pub fn wide<R: Send>(pieces: usize, work: impl FnOnce() -> R + Send) -> R {
    let started = matches!(WIDE.get(), Some(Some(_)));
    if pieces < if started { WORTH_WAKING } else { WORTH_IT } {
        return work();
    }
    let Some(client) = JOBSERVER.get() else {
        return work();
    };
    let now = rayon::current_num_threads();
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    if now >= cores {
        return work();
    }
    match WIDE.get_or_init(|| Wide::new(client.clone(), now, cores)) {
        Some(wide) => wide.pool.install(work),
        None => work(),
    }
}

/// Gives the tokens back. Has to happen before the process ends.
pub fn finish() {
    let Some(Some(wide)) = WIDE.get() else { return };
    let mut tokens = TOKENS.lock().unwrap();
    tokens.done = true;
    let held = std::mem::take(&mut tokens.held);
    // The helper needs the lock to end.
    drop(tokens);
    drop(held);
    drop(wide.helper.lock().unwrap().take());
}

impl Wide {
    fn new(client: jobserver::Client, free: usize, cores: usize) -> Option<Wide> {
        let helper = client.into_helper_thread(|token| {
            let mut tokens = TOKENS.lock().unwrap();
            // Without a token, that thread never works.
            if let Ok(token) = token
                && !tokens.done
            {
                tokens.held.push(token);
                tokens.came += 1;
                CAME.notify_all();
            }
        });
        let helper = helper.ok()?;
        let pool = rayon::ThreadPoolBuilder::new()
            .stack_size(crate::PARSER_STACK_SIZE)
            .num_threads(cores)
            // The compiler's own threads wait while these work.
            .start_handler(move |index| {
                crate::parser_thread_start(index);
                let mut tokens = TOKENS.lock().unwrap();
                while index >= free + tokens.came {
                    tokens = CAME.wait(tokens).unwrap();
                }
            })
            .build()
            .ok()?;
        for _ in free..cores {
            helper.request_token();
        }
        Some(Wide {
            pool,
            helper: Mutex::new(Some(helper)),
        })
    }
}
