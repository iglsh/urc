//! Unix files and directories backed by real owned operating-system handles.
use crate::ffi::{CString, OsStr, OsString};
use crate::io::{self, Read, Seek, SeekFrom, Write};
use crate::path::{Path, PathBuf};
use alloc_crate::string::String;
use alloc_crate::vec::Vec;
use core::ffi::{c_char, c_int, c_void};

unsafe extern "C" {
    fn __urc_open(path: *const c_char, bits: u32, mode: u32, custom: i32) -> c_int;
    fn __urc_stat(path: *const c_char, follow: c_int, out: *mut Metadata) -> c_int;
    fn __urc_fstat(fd: c_int, out: *mut Metadata) -> c_int;
    fn __urc_file_times(fd: c_int, seconds: *const i64, nanos: *const i64, mask: u32) -> c_int;
    fn __urc_readdir(directory: *mut c_void) -> *const c_char;
    fn close(fd: c_int) -> c_int;
    fn __urc_dup(fd: c_int) -> c_int;
    #[link_name = "read"]
    fn libc_read(fd: c_int, data: *mut u8, count: usize) -> isize;
    #[link_name = "write"]
    fn libc_write(fd: c_int, data: *const u8, count: usize) -> isize;
    fn lseek(fd: c_int, offset: i64, whence: c_int) -> i64;
    fn fsync(fd: c_int) -> c_int;
    fn ftruncate(fd: c_int, size: i64) -> c_int;
    fn fchmod(fd: c_int, mode: u32) -> c_int;
    fn chmod(path: *const c_char, mode: u32) -> c_int;
    fn mkdir(path: *const c_char, mode: u32) -> c_int;
    fn unlink(path: *const c_char) -> c_int;
    fn rmdir(path: *const c_char) -> c_int;
    #[link_name = "rename"]
    fn libc_rename(from: *const c_char, to: *const c_char) -> c_int;
    fn link(from: *const c_char, to: *const c_char) -> c_int;
    fn realpath(path: *const c_char, resolved: *mut c_char) -> *mut c_char;
    fn free(data: *mut c_void);
    fn opendir(path: *const c_char) -> *mut c_void;
    fn closedir(directory: *mut c_void) -> c_int;
    #[link_name = "readlink"]
    fn libc_readlink(path: *const c_char, data: *mut u8, size: usize) -> isize;
    fn pread(fd: c_int, data: *mut u8, size: usize, offset: i64) -> isize;
    fn pwrite(fd: c_int, data: *const u8, size: usize, offset: i64) -> isize;
}

fn cpath(path: &Path) -> io::Result<CString> {
    CString::new(path.as_os_str().as_encoded_bytes())
        .map_err(|_| io::ErrorKind::InvalidInput.into())
}
fn cvt(value: c_int) -> io::Result<()> {
    if value < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}
fn count(value: isize) -> io::Result<usize> {
    if value < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(value as usize)
    }
}

#[derive(Debug)]
pub struct File {
    fd: c_int,
}
impl Drop for File {
    fn drop(&mut self) {
        unsafe {
            close(self.fd);
        }
    }
}
impl File {
    pub fn options() -> OpenOptions {
        OpenOptions::new()
    }
    pub fn open<P: AsRef<Path>>(path: P) -> io::Result<Self> {
        OpenOptions::new().read(true).open(path)
    }
    pub fn create<P: AsRef<Path>>(path: P) -> io::Result<Self> {
        OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .open(path)
    }
    pub fn try_clone(&self) -> io::Result<Self> {
        let fd = unsafe { __urc_dup(self.fd) };
        if fd < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(Self { fd })
        }
    }
    pub fn sync_all(&self) -> io::Result<()> {
        cvt(unsafe { fsync(self.fd) })
    }
    pub fn sync_data(&self) -> io::Result<()> {
        self.sync_all()
    }
    pub fn set_len(&self, size: u64) -> io::Result<()> {
        if size > i64::MAX as u64 {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        cvt(unsafe { ftruncate(self.fd, size as i64) })
    }
    pub fn metadata(&self) -> io::Result<Metadata> {
        let mut out = core::mem::MaybeUninit::uninit();
        cvt(unsafe { __urc_fstat(self.fd, out.as_mut_ptr()) })?;
        Ok(unsafe { out.assume_init() })
    }
    pub fn set_permissions(&self, perm: Permissions) -> io::Result<()> {
        cvt(unsafe { fchmod(self.fd, perm.mode) })
    }
    pub fn set_times(&self, times: FileTimes) -> io::Result<()> {
        let mut seconds = [0i64; 3];
        let mut nanos = [0i64; 3];
        let mut mask = 0;
        for (index, time) in [times.accessed, times.modified].into_iter().enumerate() {
            if let Some(time) = time {
                let parts = time.parts();
                seconds[index] = parts.0;
                nanos[index] = parts.1;
                mask |= 1 << index;
            }
        }
        #[cfg(target_vendor = "apple")]
        if let Some(time) = times.created {
            (seconds[2], nanos[2]) = time.parts();
            mask |= 1 << 2;
        }
        cvt(unsafe { __urc_file_times(self.fd, seconds.as_ptr(), nanos.as_ptr(), mask) })
    }
    pub fn set_modified(&self, time: crate::time::SystemTime) -> io::Result<()> {
        self.set_times(FileTimes::new().set_modified(time))
    }
    fn read_bytes(&self, buf: &mut [u8]) -> io::Result<usize> {
        count(unsafe { libc_read(self.fd, buf.as_mut_ptr(), buf.len()) })
    }
    fn write_bytes(&self, buf: &[u8]) -> io::Result<usize> {
        count(unsafe { libc_write(self.fd, buf.as_ptr(), buf.len()) })
    }
    fn seek_offset(&self, pos: SeekFrom) -> io::Result<u64> {
        let (offset, whence) = match pos {
            SeekFrom::Start(n) if n <= i64::MAX as u64 => (n as i64, 0),
            SeekFrom::Start(_) => return Err(io::ErrorKind::InvalidInput.into()),
            SeekFrom::Current(n) => (n, 1),
            SeekFrom::End(n) => (n, 2),
        };
        let n = unsafe { lseek(self.fd, offset, whence) };
        if n < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(n as u64)
        }
    }
}
impl Read for File {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.read_bytes(buf)
    }
}
impl Read for &File {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.read_bytes(buf)
    }
}
impl Write for File {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.write_bytes(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
impl Write for &File {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.write_bytes(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
impl Seek for File {
    fn seek(&mut self, pos: SeekFrom) -> io::Result<u64> {
        self.seek_offset(pos)
    }
}
impl Seek for &File {
    fn seek(&mut self, pos: SeekFrom) -> io::Result<u64> {
        self.seek_offset(pos)
    }
}
impl crate::os::fd::AsRawFd for File {
    fn as_raw_fd(&self) -> c_int {
        self.fd
    }
}
impl crate::os::fd::FromRawFd for File {
    unsafe fn from_raw_fd(fd: c_int) -> Self {
        Self { fd }
    }
}
impl crate::os::fd::IntoRawFd for File {
    fn into_raw_fd(self) -> c_int {
        let fd = self.fd;
        core::mem::forget(self);
        fd
    }
}
impl crate::os::fd::AsFd for File {
    fn as_fd(&self) -> crate::os::fd::BorrowedFd<'_> {
        unsafe { crate::os::fd::BorrowedFd::borrow_raw(self.fd) }
    }
}
impl crate::os::unix::fs::FileExt for File {
    fn read_at(&self, buf: &mut [u8], offset: u64) -> io::Result<usize> {
        if offset > i64::MAX as u64 {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        count(unsafe { pread(self.fd, buf.as_mut_ptr(), buf.len(), offset as i64) })
    }
    fn write_at(&self, buf: &[u8], offset: u64) -> io::Result<usize> {
        if offset > i64::MAX as u64 {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        count(unsafe { pwrite(self.fd, buf.as_ptr(), buf.len(), offset as i64) })
    }
}

#[derive(Clone, Debug)]
pub struct OpenOptions {
    pub(crate) bits: u32,
    pub(crate) mode: u32,
    pub(crate) custom: i32,
}
impl Default for OpenOptions {
    fn default() -> Self {
        Self {
            bits: 0,
            mode: 0o666,
            custom: 0,
        }
    }
}
impl OpenOptions {
    pub fn new() -> Self {
        Self::default()
    }
    fn flag(&mut self, bit: u32, enabled: bool) -> &mut Self {
        if enabled {
            self.bits |= bit;
        } else {
            self.bits &= !bit;
        }
        self
    }
    pub fn read(&mut self, value: bool) -> &mut Self {
        self.flag(1, value)
    }
    pub fn write(&mut self, value: bool) -> &mut Self {
        self.flag(2, value)
    }
    pub fn append(&mut self, value: bool) -> &mut Self {
        self.flag(4, value)
    }
    pub fn truncate(&mut self, value: bool) -> &mut Self {
        self.flag(8, value)
    }
    pub fn create(&mut self, value: bool) -> &mut Self {
        self.flag(16, value)
    }
    pub fn create_new(&mut self, value: bool) -> &mut Self {
        self.flag(32, value)
    }
    pub fn open<P: AsRef<Path>>(&self, path: P) -> io::Result<File> {
        let bits = if self.bits & 4 != 0 {
            self.bits | 2
        } else {
            self.bits
        };
        let fd =
            unsafe { __urc_open(cpath(path.as_ref())?.as_ptr(), bits, self.mode, self.custom) };
        if fd < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(File { fd })
        }
    }
}

#[repr(C)]
#[derive(Clone, Debug)]
pub struct Metadata {
    dev: u64,
    ino: u64,
    nlink: u64,
    rdev: u64,
    size: u64,
    blocks: u64,
    blksize: u64,
    atime_sec: i64,
    atime_nsec: i64,
    mtime_sec: i64,
    mtime_nsec: i64,
    ctime_sec: i64,
    ctime_nsec: i64,
    birth_sec: i64,
    birth_nsec: i64,
    mode: u32,
    uid: u32,
    gid: u32,
}
impl Metadata {
    pub fn is_dir(&self) -> bool {
        self.file_type().is_dir()
    }
    pub fn is_file(&self) -> bool {
        self.file_type().is_file()
    }
    pub fn is_symlink(&self) -> bool {
        self.file_type().is_symlink()
    }
    pub fn file_type(&self) -> FileType {
        FileType(self.mode & 0o170000)
    }
    pub fn len(&self) -> u64 {
        self.size
    }
    pub fn permissions(&self) -> Permissions {
        Permissions { mode: self.mode }
    }
    pub fn modified(&self) -> io::Result<crate::time::SystemTime> {
        Ok(crate::time::SystemTime::from_parts(
            self.mtime_sec,
            self.mtime_nsec,
        ))
    }
    pub fn accessed(&self) -> io::Result<crate::time::SystemTime> {
        Ok(crate::time::SystemTime::from_parts(
            self.atime_sec,
            self.atime_nsec,
        ))
    }
    pub fn created(&self) -> io::Result<crate::time::SystemTime> {
        #[cfg(target_vendor = "apple")]
        {
            Ok(crate::time::SystemTime::from_parts(self.birth_sec, self.birth_nsec))
        }
        #[cfg(not(target_vendor = "apple"))]
        Err(io::ErrorKind::Unsupported.into())
    }
}
impl crate::os::unix::fs::MetadataExt for Metadata {
    fn dev(&self) -> u64 {
        self.dev
    }
    fn ino(&self) -> u64 {
        self.ino
    }
    fn mode(&self) -> u32 {
        self.mode
    }
    fn nlink(&self) -> u64 {
        self.nlink
    }
    fn uid(&self) -> u32 {
        self.uid
    }
    fn gid(&self) -> u32 {
        self.gid
    }
    fn rdev(&self) -> u64 {
        self.rdev
    }
    fn size(&self) -> u64 {
        self.size
    }
    fn atime(&self) -> i64 {
        self.atime_sec
    }
    fn atime_nsec(&self) -> i64 {
        self.atime_nsec
    }
    fn mtime(&self) -> i64 {
        self.mtime_sec
    }
    fn mtime_nsec(&self) -> i64 {
        self.mtime_nsec
    }
    fn ctime(&self) -> i64 {
        self.ctime_sec
    }
    fn ctime_nsec(&self) -> i64 {
        self.ctime_nsec
    }
    fn blocks(&self) -> u64 {
        self.blocks
    }
    fn blksize(&self) -> u64 {
        self.blksize
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FileType(u32);
impl FileType {
    pub fn is_dir(&self) -> bool {
        self.0 == 0o040000
    }
    pub fn is_file(&self) -> bool {
        self.0 == 0o100000
    }
    pub fn is_symlink(&self) -> bool {
        self.0 == 0o120000
    }
}
impl crate::os::unix::fs::FileTypeExt for FileType {
    fn is_block_device(&self) -> bool {
        self.0 == 0o060000
    }
    fn is_char_device(&self) -> bool {
        self.0 == 0o020000
    }
    fn is_fifo(&self) -> bool {
        self.0 == 0o010000
    }
    fn is_socket(&self) -> bool {
        self.0 == 0o140000
    }
}
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Permissions {
    mode: u32,
}
impl Permissions {
    pub fn readonly(&self) -> bool {
        self.mode & 0o222 == 0
    }
    pub fn set_readonly(&mut self, value: bool) {
        if value {
            self.mode &= !0o222;
        } else {
            self.mode |= 0o222;
        }
    }
}
impl crate::os::unix::fs::PermissionsExt for Permissions {
    fn mode(&self) -> u32 {
        self.mode
    }
    fn set_mode(&mut self, value: u32) {
        self.mode = value;
    }
    fn from_mode(mode: u32) -> Self {
        Self { mode }
    }
}

#[derive(Debug)]
pub struct ReadDir {
    handle: *mut c_void,
    path: PathBuf,
    done: bool,
}
unsafe impl Send for ReadDir {}
unsafe impl Sync for ReadDir {}
impl Drop for ReadDir {
    fn drop(&mut self) {
        unsafe {
            closedir(self.handle);
        }
    }
}
impl Iterator for ReadDir {
    type Item = io::Result<DirEntry>;
    fn next(&mut self) -> Option<Self::Item> {
        if self.done {
            return None;
        }
        loop {
            let raw = unsafe { __urc_readdir(self.handle) };
            if raw.is_null() {
                let error = io::Error::last_os_error();
                self.done = true;
                return if error.raw_os_error() == Some(0) {
                    None
                } else {
                    Some(Err(error))
                };
            }
            let bytes = unsafe { core::ffi::CStr::from_ptr(raw).to_bytes() };
            if bytes == b"." || bytes == b".." {
                continue;
            }
            let name = unsafe { OsStr::from_encoded_bytes_unchecked(bytes) }.to_os_string();
            return Some(Ok(DirEntry {
                path: self.path.join(Path::new(&name)),
                name,
            }));
        }
    }
}
#[derive(Debug)]
pub struct DirEntry {
    path: PathBuf,
    name: OsString,
}
impl DirEntry {
    pub fn path(&self) -> PathBuf {
        self.path.clone()
    }
    pub fn file_name(&self) -> OsString {
        self.name.clone()
    }
    pub fn metadata(&self) -> io::Result<Metadata> {
        symlink_metadata(&self.path)
    }
    pub fn file_type(&self) -> io::Result<FileType> {
        Ok(self.metadata()?.file_type())
    }
}
impl crate::os::unix::fs::DirEntryExt for DirEntry {
    fn ino(&self) -> u64 {
        self.metadata().map(|m| m.ino).unwrap_or(0)
    }
}

pub fn metadata<P: AsRef<Path>>(path: P) -> io::Result<Metadata> {
    stat(path.as_ref(), true)
}
pub fn symlink_metadata<P: AsRef<Path>>(path: P) -> io::Result<Metadata> {
    stat(path.as_ref(), false)
}
fn stat(path: &Path, follow: bool) -> io::Result<Metadata> {
    let mut out = core::mem::MaybeUninit::uninit();
    cvt(unsafe { __urc_stat(cpath(path)?.as_ptr(), follow as c_int, out.as_mut_ptr()) })?;
    Ok(unsafe { out.assume_init() })
}
pub fn read<P: AsRef<Path>>(path: P) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    File::open(path)?.read_to_end(&mut bytes)?;
    Ok(bytes)
}
pub fn read_to_string<P: AsRef<Path>>(path: P) -> io::Result<String> {
    String::from_utf8(read(path)?).map_err(|_| io::ErrorKind::InvalidData.into())
}
pub fn write<P: AsRef<Path>, C: AsRef<[u8]>>(path: P, contents: C) -> io::Result<()> {
    File::create(path)?.write_all(contents.as_ref())
}
pub fn create_dir<P: AsRef<Path>>(path: P) -> io::Result<()> {
    cvt(unsafe { mkdir(cpath(path.as_ref())?.as_ptr(), 0o777) })
}
pub fn create_dir_all<P: AsRef<Path>>(path: P) -> io::Result<()> {
    let path = path.as_ref();
    if path.as_os_str().is_empty() {
        return Ok(());
    }
    match create_dir(path) {
        Ok(()) => Ok(()),
        Err(_) if path.is_dir() => Ok(()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            if let Some(parent) = path.parent() {
                create_dir_all(parent)?;
            }
            match create_dir(path) {
                Ok(()) => Ok(()),
                Err(_) if path.is_dir() => Ok(()),
                Err(e) => Err(e),
            }
        }
        Err(error) => Err(error),
    }
}
pub fn remove_file<P: AsRef<Path>>(path: P) -> io::Result<()> {
    cvt(unsafe { unlink(cpath(path.as_ref())?.as_ptr()) })
}
pub fn remove_dir<P: AsRef<Path>>(path: P) -> io::Result<()> {
    cvt(unsafe { rmdir(cpath(path.as_ref())?.as_ptr()) })
}
pub fn remove_dir_all<P: AsRef<Path>>(path: P) -> io::Result<()> {
    let path = path.as_ref();
    if symlink_metadata(path)?.is_symlink() {
        return remove_file(path);
    }
    for entry in read_dir(path)? {
        let entry = entry?;
        if entry.file_type()?.is_dir() {
            remove_dir_all(entry.path())?;
        } else {
            remove_file(entry.path())?;
        }
    }
    remove_dir(path)
}
pub fn canonicalize<P: AsRef<Path>>(path: P) -> io::Result<PathBuf> {
    let raw = unsafe { realpath(cpath(path.as_ref())?.as_ptr(), core::ptr::null_mut()) };
    if raw.is_null() {
        return Err(io::Error::last_os_error());
    }
    let result = unsafe {
        PathBuf::from(
            OsStr::from_encoded_bytes_unchecked(core::ffi::CStr::from_ptr(raw).to_bytes())
                .to_os_string(),
        )
    };
    unsafe {
        free(raw.cast());
    }
    Ok(result)
}
pub fn copy<P: AsRef<Path>, Q: AsRef<Path>>(from: P, to: Q) -> io::Result<u64> {
    let mut from = File::open(from)?;
    let metadata = from.metadata()?;
    if !metadata.is_file() {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    let mut to = File::create(to)?;
    let mut bytes = [0u8; 16384];
    let mut total = 0;
    loop {
        let n = match from.read(&mut bytes) {
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        if n == 0 {
            break;
        }
        to.write_all(&bytes[..n])?;
        total += n as u64;
    }
    to.set_permissions(metadata.permissions())?;
    Ok(total)
}
pub fn hard_link<P: AsRef<Path>, Q: AsRef<Path>>(from: P, to: Q) -> io::Result<()> {
    cvt(unsafe { link(cpath(from.as_ref())?.as_ptr(), cpath(to.as_ref())?.as_ptr()) })
}
pub fn rename<P: AsRef<Path>, Q: AsRef<Path>>(from: P, to: Q) -> io::Result<()> {
    cvt(unsafe { libc_rename(cpath(from.as_ref())?.as_ptr(), cpath(to.as_ref())?.as_ptr()) })
}
pub fn read_dir<P: AsRef<Path>>(path: P) -> io::Result<ReadDir> {
    let path = path.as_ref();
    let handle = unsafe { opendir(cpath(path)?.as_ptr()) };
    if handle.is_null() {
        Err(io::Error::last_os_error())
    } else {
        Ok(ReadDir {
            handle,
            path: path.to_path_buf(),
            done: false,
        })
    }
}
pub fn read_link<P: AsRef<Path>>(path: P) -> io::Result<PathBuf> {
    let path = cpath(path.as_ref())?;
    let mut size = 256;
    loop {
        let mut buffer = alloc_crate::vec![0u8; size];
        let n = count(unsafe { libc_readlink(path.as_ptr(), buffer.as_mut_ptr(), size) })?;
        if n < size {
            buffer.truncate(n);
            return Ok(PathBuf::from(
                unsafe { OsStr::from_encoded_bytes_unchecked(&buffer) }.to_os_string(),
            ));
        }
        size = size.checked_mul(2).ok_or(io::ErrorKind::OutOfMemory)?;
    }
}
pub fn set_permissions<P: AsRef<Path>>(path: P, perm: Permissions) -> io::Result<()> {
    cvt(unsafe { chmod(cpath(path.as_ref())?.as_ptr(), perm.mode) })
}

#[derive(Debug)]
pub struct DirBuilder {
    recursive: bool,
    pub(crate) mode: u32,
}
impl Default for DirBuilder {
    fn default() -> Self {
        Self {
            recursive: false,
            mode: 0o777,
        }
    }
}
impl DirBuilder {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn recursive(&mut self, value: bool) -> &mut Self {
        self.recursive = value;
        self
    }
    pub fn create<P: AsRef<Path>>(&self, path: P) -> io::Result<()> {
        if self.recursive {
            create_dir_all(path)
        } else {
            cvt(unsafe { mkdir(cpath(path.as_ref())?.as_ptr(), self.mode) })
        }
    }
}
#[derive(Clone, Copy, Debug, Default)]
pub struct FileTimes {
    accessed: Option<crate::time::SystemTime>,
    modified: Option<crate::time::SystemTime>,
    #[cfg(target_vendor = "apple")]
    pub(crate) created: Option<crate::time::SystemTime>,
}
impl FileTimes {
    pub const fn new() -> Self {
        Self {
            accessed: None,
            modified: None,
            #[cfg(target_vendor = "apple")]
            created: None,
        }
    }
    pub fn set_accessed(mut self, value: crate::time::SystemTime) -> Self {
        self.accessed = Some(value);
        self
    }
    pub fn set_modified(mut self, value: crate::time::SystemTime) -> Self {
        self.modified = Some(value);
        self
    }
}
