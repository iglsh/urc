//! Compiler images: the memory of a compiler that has already processed the standard library,
//! for others to start with.
//!
//! While an image is recorded, everything is allocated in an arena at a fixed address. The
//! arena goes to a file, and is mapped at the same address again, copy-on-write, by the
//! compilers that start from it: they only pay for what they look at. It also has addresses of
//! the executable's own data and functions, and of the system's libraries. So the executable
//! has to be at a fixed address too, which macOS does when asked (see [`restart`]). The
//! libraries stay where they are until the system is started again.
//!
//! An image only fits the executable that recorded it. Whatever stands in its way, the
//! compiler can always do without one.

#![cfg_attr(not(target_os = "macos"), allow(dead_code))]

use crate::sync::Root;
use std::alloc::{GlobalAlloc, Layout};
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};

/// Far from where systems and allocators put things by themselves.
const START: usize = 0x3000_0000_0000;
const RESERVED: usize = 8 << 30;
const PAGE: usize = 16 << 10;
const MAGIC: u64 = u64::from_le_bytes(*b"URCIMG01");

static RECORDING: AtomicBool = AtomicBool::new(false);
static ENABLED: AtomicBool = AtomicBool::new(false);
/// Its address says where the executable is.
static ANCHOR: AtomicU8 = AtomicU8::new(0);

fn is_image(address: usize) -> bool {
    address.wrapping_sub(START) < RESERVED
}

/// Whether this process was restarted.
static RESTARTS: AtomicBool = AtomicBool::new(false);

/// To be called first thing by an executable whose global allocator is an [`Allocator`].
pub fn enable() {
    ENABLED.store(cfg!(target_os = "macos"), Ordering::Relaxed);
    if std::env::var_os(RESTARTED).is_some() {
        RESTARTS.store(true, Ordering::Relaxed);
        // SAFETY: by this function's contract, there are no other threads yet.
        unsafe { std::env::remove_var(RESTARTED) };
    }
}

pub fn is_enabled() -> bool {
    ENABLED.load(Ordering::Relaxed)
}

/// An allocator that leaves the memory of images alone.
pub struct Allocator<A>(pub A);

// SAFETY: memory comes from `A`, or from the arena, which hands out disjoint aligned blocks.
// Where a block is from can be told by its address.
unsafe impl<A: GlobalAlloc> GlobalAlloc for Allocator<A> {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if RECORDING.load(Ordering::Relaxed) {
            return arena::alloc(layout);
        }
        unsafe { self.0.alloc(layout) }
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if RECORDING.load(Ordering::Relaxed) {
            return arena::alloc(layout);
        }
        unsafe { self.0.alloc_zeroed(layout) }
    }

    #[inline]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if is_image(block as usize) {
            if RECORDING.load(Ordering::Relaxed) {
                // SAFETY: the block is from the arena, and its owner is done with it.
                unsafe { arena::free(block, layout) };
            }
            return;
        }
        unsafe { self.0.dealloc(block, layout) }
    }

    #[inline]
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if !is_image(block as usize) && !RECORDING.load(Ordering::Relaxed) {
            return unsafe { self.0.realloc(block, layout, size) };
        }
        // SAFETY: as for the default implementation of this method.
        unsafe {
            let layout_new = Layout::from_size_align_unchecked(size, layout.align());
            let new = self.alloc(layout_new);
            if !new.is_null() {
                new.copy_from_nonoverlapping(block, layout.size().min(size));
                self.dealloc(block, layout);
            }
            new
        }
    }
}

/// The memory being recorded. A recording process has one thread that does anything.
///
/// Most blocks are only for a while, and what they leave behind would be most of an image. So
/// recording is done twice: the first time, by a process that's gone then, is to find out which
/// blocks last. As the same things happen again, they can be told by their numbers.
mod arena {
    use super::{Layout, RESERVED, START};
    use std::sync::atomic::{AtomicU8, AtomicU32, AtomicUsize, Ordering::Relaxed};

    /// Where the blocks that don't last are, the second time.
    const SCRATCH: usize = START + RESERVED / 2;
    /// How many blocks a recording can have.
    pub const PLAN: usize = 1 << 28;

    struct Region {
        start: usize,
        end: AtomicUsize,
        /// Free blocks by size class; each has the address of the next in its first word.
        free: [AtomicUsize; 512],
    }

    impl Region {
        const fn new(start: usize) -> Region {
            Region {
                start,
                end: AtomicUsize::new(start),
                free: [const { AtomicUsize::new(0) }; 512],
            }
        }
    }

    static LASTING: Region = Region::new(START);
    static PASSING: Region = Region::new(SCRATCH);
    /// Has a byte for each block, which both recordings share. The first one leaves in it
    /// whether the block lasts.
    static BLOCKS: AtomicUsize = AtomicUsize::new(0);
    const LASTS: u8 = 1;
    /// The numbers of the blocks at each address there can be one, the first time.
    static NUMBERS: AtomicUsize = AtomicUsize::new(0);
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    static SECOND: AtomicUsize = AtomicUsize::new(0);
    static LIVE_SCRATCH: AtomicUsize = AtomicUsize::new(0);

    /// Up to 1 KiB in steps of 16 bytes, then eight steps for each power of two.
    fn class(size: usize) -> (usize, usize) {
        let size = size.max(16);
        if size <= 1024 {
            let index = size.div_ceil(16);
            return (index, index * 16);
        }
        let power = (size - 1).ilog2() as usize;
        let step = 1 << (power - 3);
        let steps = (size - (1 << power)).div_ceil(step);
        (64 + (power - 10) * 8 + steps, (1 << power) + steps * step)
    }

    /// How much memory [`start`] wants.
    pub const NUMBERS_SIZE: usize = RESERVED / 2 / 16 * 4;

    /// Starts a recording. Both tables have to be zeroed, and stay. The second recording gets
    /// the `blocks` of the first one.
    pub fn start(blocks: *mut u8, numbers: *mut u8, second: bool) {
        BLOCKS.store(blocks as usize, Relaxed);
        NUMBERS.store(numbers as usize, Relaxed);
        SECOND.store(second.into(), Relaxed);
    }

    /// Leaves how many blocks there were for the second recording.
    pub fn note_count() {
        let count = NEXT.load(Relaxed) as u64;
        for (index, byte) in count.to_le_bytes().into_iter().enumerate() {
            block(PLAN - 8 + index).store(byte, Relaxed);
        }
    }

    /// Whether as many blocks were needed as the first time. If not, what the first recording
    /// says of a block is about another one, and the image is full of what doesn't last.
    pub fn check_repeated() -> Result<(), String> {
        let count = std::array::from_fn(|index| block(PLAN - 8 + index).load(Relaxed));
        let (first, second) = (u64::from_le_bytes(count), NEXT.load(Relaxed) as u64);
        let left = LIVE_SCRATCH.load(Relaxed);
        match first == second && left == 0 {
            true => Ok(()),
            false => Err(format!("{first} blocks, then {second}, {left} left")),
        }
    }

    fn block(number: usize) -> &'static AtomicU8 {
        // SAFETY: `start` got a table of `PLAN` bytes.
        unsafe { &*(BLOCKS.load(Relaxed) as *const AtomicU8).add(number) }
    }

    fn number_at(address: usize) -> &'static AtomicU32 {
        // SAFETY: `start` got a table for the first half of the arena.
        unsafe { &*(NUMBERS.load(Relaxed) as *const AtomicU32).add((address - START) / 16) }
    }

    /// Blocks are always zeroed.
    pub fn alloc(layout: Layout) -> *mut u8 {
        let (index, size) = class(layout.size());
        let number = NEXT.fetch_add(1, Relaxed);
        if number >= PLAN - 8 {
            return std::ptr::null_mut();
        }
        let second = SECOND.load(Relaxed) != 0;
        let lasts = !second || block(number).load(Relaxed) & LASTS != 0;
        let region = if lasts { &LASTING } else { &PASSING };
        if second {
            // Should the recordings differ, [`is_repeated`] says so.
            LIVE_SCRATCH.fetch_add((!lasts).into(), Relaxed);
        } else {
            block(number).store(LASTS | (index as u8) << 1, Relaxed);
        }
        let mut start = 0;
        if layout.align() <= 16 {
            start = region.free[index].load(Relaxed);
        }
        if start != 0 {
            let block = start as *mut usize;
            // SAFETY: `free` wrote the word, to a block that nobody has used since. The rest
            // of the block is zero.
            unsafe {
                region.free[index].store(block.read(), Relaxed);
                block.write(0);
            }
        } else {
            let end = region.end.load(Relaxed);
            start = end.next_multiple_of(layout.align().max(16));
            if start + size > region.start + RESERVED / 2 {
                return std::ptr::null_mut();
            }
            region.end.store(start + size, Relaxed);
        }
        if !second {
            number_at(start).store(number as u32, Relaxed);
        }
        start as *mut u8
    }

    /// # Safety
    /// The block is one `alloc` returned for this layout, and nothing uses it any more.
    pub unsafe fn free(start: *mut u8, layout: Layout) {
        let (index, size) = class(layout.size());
        let address = start as usize;
        let region = if address < SCRATCH {
            &LASTING
        } else {
            &PASSING
        };
        if SECOND.load(Relaxed) == 0 {
            block(number_at(address).load(Relaxed) as usize).fetch_and(!LASTS, Relaxed);
        } else if address >= SCRATCH {
            LIVE_SCRATCH.fetch_sub(1, Relaxed);
        }
        // What was in the block can be different in each process, like addresses on the stack.
        // SAFETY: that's the size and the least alignment of the blocks in this class.
        unsafe {
            start.write_bytes(0, size);
            start
                .cast::<usize>()
                .write(region.free[index].load(Relaxed));
        }
        region.free[index].store(address, Relaxed);
    }

    /// How much of the arena has something in it.
    pub fn used() -> usize {
        LASTING.end.load(Relaxed) - START
    }
}

/// Set for a process that was restarted.
const RESTARTED: &str = "URC_RESTARTED";

#[cfg(target_os = "macos")]
pub use files::{load, record, restart};

#[cfg(target_os = "macos")]
mod files {
    use super::*;
    use std::ffi::{CString, OsStr};
    use std::fs::File;
    use std::io::{self, Read, Seek, SeekFrom, Write};
    use std::os::fd::AsRawFd;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;

    const MAX_ROOTS: usize = 11;
    const HEADER_WORDS: usize = 5 + MAX_ROOTS;

    #[derive(Clone, Copy)]
    #[repr(C)]
    struct Header {
        magic: u64,
        /// Bytes of memory; they start with the second page of the file.
        length: u64,
        /// Where the executable was.
        anchor: u64,
        session: u64,
        value: u64,
        roots: [u64; MAX_ROOTS],
    }

    impl Header {
        fn bytes(&self) -> &[u8] {
            // SAFETY: a `repr(C)` struct of `u64`s, without padding.
            unsafe {
                std::slice::from_raw_parts(std::ptr::from_ref(self).cast(), size_of::<Header>())
            }
        }

        fn read(file: &mut File) -> io::Result<Header> {
            let mut words = [0u64; HEADER_WORDS];
            // SAFETY: plain integers can be written as bytes.
            let bytes = unsafe {
                std::slice::from_raw_parts_mut(words.as_mut_ptr().cast(), size_of_val(&words))
            };
            file.read_exact(bytes)?;
            // SAFETY: the same size, and any bits are valid.
            Ok(unsafe { std::mem::transmute::<[u64; HEADER_WORDS], Header>(words) })
        }
    }

    fn anchor() -> u64 {
        ANCHOR.as_ptr() as u64
    }

    /// Runs `make` with its allocations, and those behind `roots`, going to the arena, and
    /// writes that to a file. None of the roots may have been used before. This process has to
    /// be a restarted one. The error is `Interrupted` if it could work another time.
    pub fn record<T>(
        path: &Path,
        roots: &[&dyn Root],
        make: impl FnOnce() -> Option<T>,
    ) -> io::Result<()> {
        let restarted = RESTARTS.load(Ordering::Relaxed);
        if !is_enabled() || !restarted || roots.iter().any(|root| root.is_used()) {
            return Err(io::Error::other("this process can't record"));
        }
        let map = |place: usize, size: usize, sharing: i32| {
            // SAFETY: a new anonymous mapping, at a place the system may refuse.
            let memory = unsafe {
                let flags = sharing | libc::MAP_ANON | libc::MAP_NORESERVE;
                let access = libc::PROT_READ | libc::PROT_WRITE;
                libc::mmap(place as *mut libc::c_void, size, access, flags, -1, 0)
            };
            if memory == libc::MAP_FAILED || (place != 0 && memory as usize != place) {
                return Err(io::Error::other("the place for the arena is taken"));
            }
            Ok(memory.cast::<u8>())
        };
        map(START, RESERVED, libc::MAP_PRIVATE)?;
        let blocks = map(0, arena::PLAN, libc::MAP_SHARED)?;
        let numbers = map(0, arena::NUMBERS_SIZE, libc::MAP_PRIVATE)?;
        // SAFETY: only this thread does anything. The other process goes on with it, and ends
        // without what a process does at its end.
        unsafe {
            let first = libc::fork();
            if first == 0 {
                arena::start(blocks, numbers, false);
                RECORDING.store(true, Ordering::Relaxed);
                let value = std::hint::black_box(make().map(Box::new));
                RECORDING.store(false, Ordering::Relaxed);
                arena::note_count();
                libc::_exit(value.is_none().into());
            }
            let mut status = 0;
            if first == -1 || libc::waitpid(first, &mut status, 0) != first || status != 0 {
                return Err(io::Error::other("the first recording failed"));
            }
        }
        arena::start(blocks, numbers, true);
        RECORDING.store(true, Ordering::Relaxed);
        let value = make().map(Box::new);
        let mut addresses = [0; MAX_ROOTS];
        for (address, root) in addresses.iter_mut().zip(roots) {
            *address = root.address() as u64;
        }
        RECORDING.store(false, Ordering::Relaxed);
        let value = value.ok_or_else(|| io::Error::other("there is nothing to record"))?;
        arena::check_repeated()
            .map_err(|difference| io::Error::new(io::ErrorKind::Interrupted, difference))?;
        let header = Header {
            magic: MAGIC,
            length: arena::used().next_multiple_of(PAGE) as u64,
            anchor: anchor(),
            session: boot_session(),
            value: Box::into_raw(value) as u64,
            roots: addresses,
        };
        // SAFETY: the arena is mapped that far, and nothing writes to it any more.
        let memory =
            unsafe { std::slice::from_raw_parts(START as *const u8, header.length as usize) };
        let mut file = File::create(path)?;
        file.write_all(header.bytes())?;
        file.set_len(PAGE as u64 + header.length)?;
        // Room for tables to grow takes no space in the file.
        let mut hole = true;
        for (index, page) in memory.chunks_exact(PAGE).enumerate() {
            let empty = page.iter().all(|&byte| byte == 0);
            if !empty {
                if hole {
                    file.seek(SeekFrom::Start(((index + 1) * PAGE) as u64))?;
                }
                file.write_all(page)?;
            }
            hole = empty;
        }
        Ok(())
    }

    /// Goes on from an image: gives what its recording made, with the roots as they were.
    /// Restarts the process if it has to.
    ///
    /// # Safety
    /// The image was recorded by this very executable, making a `T`, with the same roots.
    pub unsafe fn load<T>(path: &Path, roots: &[&dyn Root]) -> Option<Box<T>> {
        if !is_enabled() || roots.iter().any(|root| root.is_used()) {
            return None;
        }
        let mut file = File::open(path).ok()?;
        let header = Header::read(&mut file).ok()?;
        if header.magic != MAGIC
            || header.length > RESERVED as u64
            || file.metadata().ok()?.len() != PAGE as u64 + header.length
            || header.session != boot_session()
        {
            return None;
        }
        if header.anchor != anchor() {
            restart();
            return None;
        }
        // SAFETY: a private mapping of the file, whose contents never change, at a place the
        // system may refuse.
        unsafe {
            let access = libc::PROT_READ | libc::PROT_WRITE;
            let place = START as *mut libc::c_void;
            let length = header.length as usize;
            let (flags, descriptor) = (libc::MAP_PRIVATE, file.as_raw_fd());
            let offset = PAGE as libc::off_t;
            let memory = libc::mmap(place, length, access, flags, descriptor, offset);
            if memory != place {
                if memory != libc::MAP_FAILED {
                    libc::munmap(memory, length);
                }
                return None;
            }
        }
        for (root, address) in roots.iter().zip(header.roots) {
            // SAFETY: by this function's contract, it's the address the root had.
            unsafe { root.restore(address as usize) };
        }
        // SAFETY: by this function's contract, it's from `Box::into_raw`.
        Some(unsafe { Box::from_raw(header.value as *mut T) })
    }

    /// Starts this process over, with the executable at the address it's linked for. Comes back
    /// if that fails, or was done before.
    pub fn restart() {
        // From the system's headers. Debuggers use it too.
        const POSIX_SPAWN_DISABLE_ASLR: i32 = 0x0100;
        if RESTARTS.load(Ordering::Relaxed) {
            return;
        }
        let string = |value: &OsStr| CString::new(value.as_bytes()).ok();
        let Ok(executable) = std::env::current_exe() else {
            return;
        };
        let Some(executable) = string(executable.as_os_str()) else {
            return;
        };
        let args: Option<Vec<_>> = std::env::args_os().map(|arg| string(&arg)).collect();
        let marker = (RESTARTED.into(), "1".into());
        let vars: Option<Vec<_>> = std::env::vars_os()
            .chain([marker])
            .map(|(mut var, value)| {
                var.push("=");
                var.push(value);
                string(&var)
            })
            .collect();
        let (Some(args), Some(vars)) = (args, vars) else {
            return;
        };
        let pointers = |strings: &[CString]| -> Vec<*mut libc::c_char> {
            let strings = strings.iter().map(|string| string.as_ptr().cast_mut());
            strings.chain([std::ptr::null_mut()]).collect()
        };
        // SAFETY: null-terminated arrays of null-terminated strings, that live until this
        // process is replaced.
        unsafe {
            let mut attributes = std::mem::zeroed();
            libc::posix_spawnattr_init(&mut attributes);
            let flags = libc::POSIX_SPAWN_SETEXEC | POSIX_SPAWN_DISABLE_ASLR;
            libc::posix_spawnattr_setflags(&mut attributes, flags as libc::c_short);
            let (args, vars) = (pointers(&args), pointers(&vars));
            libc::posix_spawn(
                &mut 0,
                executable.as_ptr(),
                std::ptr::null(),
                &attributes,
                args.as_ptr(),
                vars.as_ptr(),
            );
        }
    }

    /// A number for the time since the system was started.
    fn boot_session() -> u64 {
        use std::hash::{Hash, Hasher};
        let mut id = [0u8; 64];
        let mut size = id.len();
        // SAFETY: the buffer is as large as it says.
        unsafe {
            let name = c"kern.bootsessionuuid".as_ptr();
            let place = id.as_mut_ptr().cast();
            libc::sysctlbyname(name, place, &mut size, std::ptr::null_mut(), 0);
        }
        let mut hasher = rustc_hash::FxHasher::default();
        id.hash(&mut hasher);
        hasher.finish()
    }
}

/// Images need a system that puts executables where they ask to be.
#[cfg(not(target_os = "macos"))]
mod files {
    use super::*;
    use std::path::Path;

    pub fn record<T>(
        _: &Path,
        _: &[&dyn Root],
        _: impl FnOnce() -> Option<T>,
    ) -> std::io::Result<()> {
        Err(std::io::ErrorKind::Unsupported.into())
    }

    /// # Safety
    /// It never does anything.
    pub unsafe fn load<T>(_: &Path, _: &[&dyn Root]) -> Option<Box<T>> {
        None
    }

    pub fn restart() {}
}

#[cfg(not(target_os = "macos"))]
pub use files::{load, record, restart};
