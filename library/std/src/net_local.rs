//! Unix-domain stream sockets backed by owned descriptors.
use super::{
    __urc_net_nonblocking, __urc_net_shutdown, c_char, cvt, io, AsFd, AsRawFd, BorrowedFd,
    CString, Duration, FromRawFd, IntoRawFd, OwnedFd, RawFd, Read, Shutdown, Socket, Write,
};
use crate::path::{Path, PathBuf};

unsafe extern "C" {
    fn __urc_local_validate(path: *const c_char) -> i32;
    fn __urc_local_open(path: *const c_char, listener: i32) -> i32;
    fn __urc_local_pair(fds: *mut i32) -> i32;
    fn __urc_local_accept(fd: i32) -> i32;
    fn __urc_local_address(fd: i32, peer: i32, path: *mut u8, capacity: usize) -> i32;
}

#[derive(Clone, Debug)]
enum Address {
    Unnamed,
    Pathname(PathBuf),
    Abstract,
}

#[derive(Clone, Debug)]
pub struct SocketAddr(Address);

fn path_cstr(path: &Path) -> io::Result<CString> {
    CString::new(path.as_os_str().as_encoded_bytes())
        .map_err(|_| io::ErrorKind::InvalidInput.into())
}

impl SocketAddr {
    pub(crate) fn unnamed() -> Self {
        Self(Address::Unnamed)
    }

    pub fn from_pathname<P: AsRef<Path>>(path: P) -> io::Result<Self> {
        let path = path.as_ref();
        let cstr = path_cstr(path)?;
        cvt(unsafe { __urc_local_validate(cstr.as_ptr()) })?;
        Ok(if path.as_os_str().is_empty() {
            Self::unnamed()
        } else {
            Self(Address::Pathname(path.to_path_buf()))
        })
    }

    pub fn as_pathname(&self) -> Option<&Path> {
        match &self.0 {
            Address::Pathname(path) => Some(path.as_path()),
            _ => None,
        }
    }

    pub fn is_unnamed(&self) -> bool {
        matches!(self.0, Address::Unnamed)
    }

    fn query(socket: &Socket, peer: bool) -> io::Result<Self> {
        let mut path = [0u8; 256];
        let len = unsafe {
            __urc_local_address(socket.fd(), peer as i32, path.as_mut_ptr(), path.len())
        };
        cvt(len)?;
        Ok(if len == 0 {
            Self::unnamed()
        } else if path[0] == 0 {
            Self(Address::Abstract)
        } else {
            let name = core::str::from_utf8(&path[..len as usize])
                .map_err(|_| io::ErrorKind::InvalidData)?;
            Self(Address::Pathname(PathBuf::from(name)))
        })
    }
}

macro_rules! local_socket {
    ($ty:ident) => {
        owned_socket_traits!($ty);
        impl $ty {
            pub fn try_clone(&self) -> io::Result<Self> {
                Ok(Self(self.0.try_clone()?))
            }
            pub fn local_addr(&self) -> io::Result<SocketAddr> {
                SocketAddr::query(&self.0, false)
            }
            pub fn set_nonblocking(&self, enabled: bool) -> io::Result<()> {
                cvt(unsafe { __urc_net_nonblocking(self.0.fd(), enabled as i32) })
            }
            pub fn take_error(&self) -> io::Result<Option<io::Error>> {
                let code = self.0.option(6)? as i32;
                Ok((code != 0).then(|| io::Error::from_raw_os_error(code)))
            }
        }
    };
}

#[derive(Debug)]
pub struct UnixStream(Socket);
local_socket!(UnixStream);
timeouts!(UnixStream);

impl UnixStream {
    pub fn connect<P: AsRef<Path>>(path: P) -> io::Result<Self> {
        let path = path_cstr(path.as_ref())?;
        Ok(Self(Socket::from_fd(unsafe {
            __urc_local_open(path.as_ptr(), 0)
        })?))
    }
    pub fn pair() -> io::Result<(Self, Self)> {
        let mut fds = [-1; 2];
        cvt(unsafe { __urc_local_pair(fds.as_mut_ptr()) })?;
        Ok(unsafe { (Self::from_raw_fd(fds[0]), Self::from_raw_fd(fds[1])) })
    }
    pub fn peer_addr(&self) -> io::Result<SocketAddr> {
        SocketAddr::query(&self.0, true)
    }
    pub fn shutdown(&self, how: Shutdown) -> io::Result<()> {
        let how = match how {
            Shutdown::Read => 0,
            Shutdown::Write => 1,
            Shutdown::Both => 2,
        };
        cvt(unsafe { __urc_net_shutdown(self.0.fd(), how) })
    }
}

impl Read for UnixStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.recv(buf, false)
    }
}

impl Read for &UnixStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.recv(buf, false)
    }
}

impl Write for UnixStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.send(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Write for &UnixStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.send(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[derive(Debug)]
pub struct UnixListener(Socket);
local_socket!(UnixListener);

impl UnixListener {
    pub fn bind<P: AsRef<Path>>(path: P) -> io::Result<Self> {
        let path = path_cstr(path.as_ref())?;
        Ok(Self(Socket::from_fd(unsafe {
            __urc_local_open(path.as_ptr(), 1)
        })?))
    }
    pub fn accept(&self) -> io::Result<(UnixStream, SocketAddr)> {
        let stream = UnixStream(Socket::from_fd(unsafe {
            __urc_local_accept(self.0.fd())
        })?);
        let address = stream.peer_addr()?;
        Ok((stream, address))
    }
}
