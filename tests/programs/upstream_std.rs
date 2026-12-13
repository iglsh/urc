//! Exercised with upstream std by tools/upstream_std_smoke.py.
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{Read, Seek, SeekFrom, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

static DROPS: AtomicUsize = AtomicUsize::new(0);
struct Guard;
impl Drop for Guard {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
std::thread_local! {
    static LOCAL: (std::cell::Cell<u32>, Guard) = (std::cell::Cell::new(0), Guard);
}

fn wide_saturating_arithmetic() {
    use std::hint::black_box;

    const LIMB: u128 = 1 << 64;
    const SIGNED_BOUND: i128 = i128::MIN.saturating_sub(1);
    const UNSIGNED_BOUND: u128 = u128::MAX.saturating_add(1);

    assert_eq!(SIGNED_BOUND, i128::MIN);
    assert_eq!(UNSIGNED_BOUND, u128::MAX);
    assert_eq!(black_box(i128::MAX).saturating_add(1), i128::MAX);
    assert_eq!(black_box(i128::MIN).saturating_add(-1), i128::MIN);
    assert_eq!(black_box(i128::MAX).saturating_sub(-1), i128::MAX);
    assert_eq!(black_box(i128::MIN).saturating_sub(1), i128::MIN);
    assert_eq!(black_box(i128::MIN).saturating_sub(i128::MIN), 0);
    assert_eq!(black_box(i128::MAX).saturating_add(i128::MIN), -1);
    assert_eq!(black_box(u128::MAX).saturating_add(1), u128::MAX);
    assert_eq!(black_box(LIMB - 1).saturating_sub(LIMB), 0);
    assert_eq!(black_box(LIMB - 1).saturating_add(1), LIMB);
    assert_eq!(black_box(LIMB).saturating_sub(1), LIMB - 1);
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args();
    let _executable = args.next().unwrap();
    let mode = args.next().unwrap();
    if mode == "panic" {
        std::panic::set_hook(Box::new(|info| {
            assert!(info.payload().downcast_ref::<&str>().is_some());
            eprintln!("upstream panic hook");
        }));
        panic!("expected abort");
    }
    assert_eq!(mode, "exercise");
    wide_saturating_arithmetic();
    const EVEN: f32 = 2.5_f32.round_ties_even();
    const NEGATIVE_ZERO: u64 = (-0.5_f64).round_ties_even().to_bits();
    assert_eq!(EVEN, 2.0);
    assert_eq!(NEGATIVE_ZERO, (-0.0_f64).to_bits());
    const FLOOR: f64 = (-1.25_f64).floor();
    const CEIL: f32 = (-1.25_f32).ceil();
    const ROUND: f64 = (-1.5_f64).round();
    const TRUNC: u32 = (-0.75_f32).trunc().to_bits();
    const SIGN: u64 = 0.0_f64.copysign(-5.0).to_bits();
    assert_eq!(FLOOR, -2.0);
    assert_eq!(CEIL, -1.0);
    assert_eq!(ROUND, -2.0);
    assert_eq!(TRUNC, (-0.0_f32).to_bits());
    assert_eq!(SIGN, (-0.0_f64).to_bits());
    let root = std::path::PathBuf::from(args.next().unwrap());
    assert!(args.next().is_none());
    assert_eq!(
        std::env::var("URC_UPSTREAM_TEST").unwrap(),
        "producer arguments work"
    );

    let mut map = HashMap::new();
    let mut ordered = BTreeMap::new();
    for n in 0..128u32 {
        map.insert(format!("key-{n}"), n * 3);
        ordered.insert(n, format!("value-{n}"));
    }
    assert_eq!(map["key-42"], 126);
    assert_eq!(map.entry("extra".to_string()).or_insert(17), &17);
    assert_eq!(ordered.pop_first(), Some((0, "value-0".to_string())));
    assert_eq!(ordered.get(&127).unwrap(), "value-127");
    let set: HashSet<_> = [1u32, 2, 2, 3].into_iter().collect();
    assert_eq!(set.len(), 3);

    let initialized = Arc::new(OnceLock::<String>::new());
    let barrier = Arc::new(Barrier::new(5));
    let (tx, rx) = std::sync::mpsc::channel();
    let mut threads = Vec::new();
    for n in 1..=4u32 {
        let initialized = initialized.clone();
        let barrier = barrier.clone();
        let tx = tx.clone();
        threads.push(
            std::thread::Builder::new()
                .name(format!("upstream-{n}"))
                .spawn(move || {
                    assert!(
                        std::thread::current()
                            .name()
                            .unwrap()
                            .starts_with("upstream-")
                    );
                    LOCAL.with(|local| {
                        assert_eq!(local.0.get(), 0);
                        local.0.set(n);
                    });
                    barrier.wait();
                    assert_eq!(
                        initialized.get_or_init(|| "initialized".into()),
                        "initialized"
                    );
                    LOCAL.with(|local| assert_eq!(local.0.get(), n));
                    tx.send(n * 10).unwrap();
                })?,
        );
    }
    drop(tx);
    barrier.wait();
    let mut values: Vec<_> = rx.iter().collect();
    values.sort();
    assert_eq!(values, [10, 20, 30, 40]);
    for thread in threads {
        thread.join().unwrap();
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 4);
    let captured = "owned callback".to_string();
    let result = std::panic::catch_unwind(move || {
        assert_eq!(captured, "owned callback");
        [7u64; 64]
    })
    .unwrap();
    assert_eq!(result, [7; 64]);

    std::fs::create_dir_all(root.join("nested"))?;
    let file = root.join("nested/data");
    std::fs::write(&file, b"upstream std file")?;
    let mut open = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&file)?;
    open.seek(SeekFrom::End(0))?;
    open.write_all(b"!")?;
    open.sync_all()?;
    drop(open);
    assert_eq!(std::fs::read_to_string(&file)?, "upstream std file!");
    assert_eq!(std::fs::metadata(&file)?.len(), 18);
    let names = std::fs::read_dir(root.join("nested"))?.collect::<Result<Vec<_>, _>>()?;
    assert_eq!(names.len(), 1);
    let error = std::fs::read(root.join("missing")).unwrap_err();
    assert_eq!(error.kind(), std::io::ErrorKind::NotFound);
    assert!(format!("{error:?}").contains("NotFound"));

    let (mut left, mut right) = std::os::unix::net::UnixStream::pair()?;
    left.write_all(b"unix socket")?;
    let mut received = [0; 11];
    right.read_exact(&mut received)?;
    assert_eq!(&received, b"unix socket");
    let child = std::process::Command::new("/bin/sh")
        .args(["-c", "printf 'child output'"])
        .output()?;
    assert!(child.status.success());
    assert_eq!(child.stdout, b"child output");
    assert!(child.stderr.is_empty());
    assert!(SystemTime::now().duration_since(UNIX_EPOCH)? > Duration::from_secs(1_000_000));
    let start = Instant::now();
    std::thread::sleep(Duration::from_millis(2));
    assert!(start.elapsed() >= Duration::from_millis(1));
    std::fs::remove_dir_all(&root)?;
    println!("upstream std exercise ok");
    Ok(())
}
