//! TCP, UDP and name resolution backed by owned Unix sockets.
use crate::ffi::{CStr, CString};
use crate::io::{self, Read, Write};
use crate::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, IntoRawFd, OwnedFd, RawFd};
use alloc_crate::string::String;
use alloc_crate::vec::Vec;
use core::ffi::{c_char, c_void};
pub use core::net::*;
use core::time::Duration;

#[repr(C)]
struct Address {
    ip: [u8; 16],
    port: u16,
    family: u16,
    flowinfo: u32,
    scope: u32,
}
impl Address {
    fn from_socket(address: &SocketAddr) -> Self {
        let mut out = Self {
            ip: [0; 16],
            port: address.port(),
            family: 4,
            flowinfo: 0,
            scope: 0,
        };
        match address {
            SocketAddr::V4(v4) => out.ip[..4].copy_from_slice(&v4.ip().octets()),
            SocketAddr::V6(v6) => {
                out.ip = v6.ip().octets();
                out.family = 6;
                out.flowinfo = v6.flowinfo();
                out.scope = v6.scope_id();
            }
        }
        out
    }
    fn to_socket(&self) -> SocketAddr {
        if self.family == 4 {
            SocketAddr::V4(SocketAddrV4::new(
                Ipv4Addr::new(self.ip[0], self.ip[1], self.ip[2], self.ip[3]),
                self.port,
            ))
        } else {
            SocketAddr::V6(SocketAddrV6::new(
                Ipv6Addr::from(self.ip),
                self.port,
                self.flowinfo,
                self.scope,
            ))
        }
    }
}
unsafe extern "C" {
    fn __urc_net_socket(family: i32, datagram: i32) -> i32;
    fn __urc_net_bind(fd: i32, address: *const Address, listener: i32) -> i32;
    fn __urc_net_connect(fd: i32, address: *const Address) -> i32;
    fn __urc_net_connect_timeout(
        fd: i32,
        address: *const Address,
        seconds: u64,
        nanos: u32,
    ) -> i32;
    fn __urc_net_accept(fd: i32, out: *mut Address) -> i32;
    fn __urc_net_address(fd: i32, peer: i32, out: *mut Address) -> i32;
    fn __urc_net_nonblocking(fd: i32, enabled: i32) -> i32;
    fn __urc_net_shutdown(fd: i32, how: i32) -> i32;
    fn __urc_net_recv(
        fd: i32,
        bytes: *mut u8,
        length: usize,
        peek: i32,
        out: *mut Address,
    ) -> isize;
    fn __urc_net_send(fd: i32, bytes: *const u8, length: usize, to: *const Address) -> isize;
    fn __urc_net_get_option(fd: i32, option: i32, value: *mut u32) -> i32;
    fn __urc_net_set_option(fd: i32, option: i32, value: u32) -> i32;
    fn __urc_net_set_timeout(fd: i32, write: i32, seconds: u64, nanos: u32) -> i32;
    fn __urc_net_get_timeout(fd: i32, write: i32, seconds: *mut u64, nanos: *mut u32) -> i32;
    fn __urc_net_multicast(
        fd: i32,
        join: i32,
        ipv6: i32,
        group: *const u8,
        interface: *const u8,
        index: u32,
    ) -> i32;
    fn __urc_net_resolve(
        host: *const c_char,
        port: u16,
        out: *mut *mut Address,
        count: *mut usize,
    ) -> i32;
    fn __urc_net_resolve_error(code: i32) -> *const c_char;
    fn __urc_net_resolve_is_system(code: i32) -> i32;
    fn free(pointer: *mut c_void);
}
fn cvt(result: i32) -> io::Result<()> {
    if result < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}
fn count(result: isize) -> io::Result<usize> {
    if result < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(result as usize)
    }
}
fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message)
}

#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub enum Shutdown {
    Read,
    Write,
    Both,
}

pub trait ToSocketAddrs {
    type Iter: Iterator<Item = SocketAddr>;
    fn to_socket_addrs(&self) -> io::Result<Self::Iter>;
}
impl ToSocketAddrs for SocketAddr {
    type Iter = core::option::IntoIter<SocketAddr>;
    fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
        Ok(Some(*self).into_iter())
    }
}
macro_rules! single_address {
    ($ty:ty, $convert:expr) => {
        impl ToSocketAddrs for $ty {
            type Iter = core::option::IntoIter<SocketAddr>;
            fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
                Ok(Some(($convert)(*self)).into_iter())
            }
        }
    };
}
single_address!(SocketAddrV4, SocketAddr::V4);
single_address!(SocketAddrV6, SocketAddr::V6);
single_address!((IpAddr, u16), |value: (IpAddr, u16)| SocketAddr::new(
    value.0, value.1
));
single_address!((Ipv4Addr, u16), |value: (Ipv4Addr, u16)| SocketAddr::new(
    IpAddr::V4(value.0),
    value.1
));
single_address!((Ipv6Addr, u16), |value: (Ipv6Addr, u16)| SocketAddr::new(
    IpAddr::V6(value.0),
    value.1
));

fn resolve(host: &str, port: u16) -> io::Result<alloc_crate::vec::IntoIter<SocketAddr>> {
    if let Ok(ip) = host.parse::<IpAddr>() {
        return Ok(alloc_crate::vec![SocketAddr::new(ip, port)].into_iter());
    }
    let host = CString::new(host).map_err(|_| invalid("host name contains a null byte"))?;
    let mut pointer = core::ptr::null_mut();
    let mut length = 0;
    let result = unsafe { __urc_net_resolve(host.as_ptr(), port, &mut pointer, &mut length) };
    if result != 0 {
        if unsafe { __urc_net_resolve_is_system(result) } != 0 {
            return Err(io::Error::last_os_error());
        }
        let message = unsafe { CStr::from_ptr(__urc_net_resolve_error(result)) }
            .to_string_lossy()
            .into_owned();
        return Err(io::Error::new(io::ErrorKind::Other, message));
    }
    struct Resolved(*mut Address);
    impl Drop for Resolved {
        fn drop(&mut self) {
            unsafe {
                free(self.0 as *mut c_void);
            }
        }
    }
    let addresses = Resolved(pointer);
    let mut out = Vec::with_capacity(length);
    for address in unsafe { core::slice::from_raw_parts(addresses.0, length) } {
        out.push(address.to_socket());
    }
    Ok(out.into_iter())
}
impl ToSocketAddrs for (&str, u16) {
    type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
    fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
        resolve(self.0, self.1)
    }
}
impl ToSocketAddrs for (String, u16) {
    type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
    fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
        resolve(&self.0, self.1)
    }
}
impl ToSocketAddrs for (&String, u16) {
    type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
    fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
        resolve(self.0, self.1)
    }
}
impl ToSocketAddrs for str {
    type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
    fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
        if let Ok(address) = self.parse::<SocketAddr>() {
            return Ok(alloc_crate::vec![address].into_iter());
        }
        let (host, port) = self
            .rsplit_once(':')
            .ok_or_else(|| invalid("invalid socket address"))?;
        let port = port
            .parse::<u16>()
            .map_err(|_| invalid("invalid port value"))?;
        resolve(host, port)
    }
}
impl ToSocketAddrs for String {
    type Iter = alloc_crate::vec::IntoIter<SocketAddr>;
    fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
        self.as_str().to_socket_addrs()
    }
}
impl<T: ToSocketAddrs + ?Sized> ToSocketAddrs for &T {
    type Iter = T::Iter;
    fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
        (**self).to_socket_addrs()
    }
}
impl<'a> ToSocketAddrs for &'a [SocketAddr] {
    type Iter = core::iter::Cloned<core::slice::Iter<'a, SocketAddr>>;
    fn to_socket_addrs(&self) -> io::Result<Self::Iter> {
        Ok(self.iter().cloned())
    }
}
fn each_address<A: ToSocketAddrs, T, F: FnMut(&SocketAddr) -> io::Result<T>>(
    addresses: A,
    mut operation: F,
) -> io::Result<T> {
    let mut error = None;
    for address in addresses.to_socket_addrs()? {
        match operation(&address) {
            Ok(value) => return Ok(value),
            Err(e) => error = Some(e),
        }
    }
    Err(error.unwrap_or_else(|| invalid("could not resolve to any addresses")))
}

#[derive(Debug)]
struct Socket(OwnedFd);
impl Socket {
    fn from_fd(fd: i32) -> io::Result<Self> {
        if fd < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(Self(unsafe { OwnedFd::from_raw_fd(fd) }))
        }
    }
    fn new(address: &SocketAddr, datagram: bool) -> io::Result<Self> {
        Self::from_fd(unsafe {
            __urc_net_socket(if address.is_ipv4() { 4 } else { 6 }, datagram as i32)
        })
    }
    fn fd(&self) -> i32 {
        self.0.as_raw_fd()
    }
    fn try_clone(&self) -> io::Result<Self> {
        Ok(Self(self.0.try_clone()?))
    }
    fn connect(&self, address: &SocketAddr) -> io::Result<()> {
        loop {
            match cvt(unsafe { __urc_net_connect(self.fd(), &Address::from_socket(address)) }) {
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                result => return result,
            }
        }
    }
    fn address(&self, peer: bool) -> io::Result<SocketAddr> {
        let mut address = core::mem::MaybeUninit::<Address>::uninit();
        cvt(unsafe { __urc_net_address(self.fd(), peer as i32, address.as_mut_ptr()) })?;
        Ok(unsafe { address.assume_init() }.to_socket())
    }
    fn recv(&self, buf: &mut [u8], peek: bool) -> io::Result<usize> {
        count(unsafe {
            __urc_net_recv(
                self.fd(),
                buf.as_mut_ptr(),
                buf.len(),
                peek as i32,
                core::ptr::null_mut(),
            )
        })
    }
    fn recv_from(&self, buf: &mut [u8], peek: bool) -> io::Result<(usize, SocketAddr)> {
        let mut address = core::mem::MaybeUninit::<Address>::uninit();
        let size = count(unsafe {
            __urc_net_recv(
                self.fd(),
                buf.as_mut_ptr(),
                buf.len(),
                peek as i32,
                address.as_mut_ptr(),
            )
        })?;
        Ok((size, unsafe { address.assume_init() }.to_socket()))
    }
    fn send(&self, buf: &[u8]) -> io::Result<usize> {
        count(unsafe { __urc_net_send(self.fd(), buf.as_ptr(), buf.len(), core::ptr::null()) })
    }
    fn set_option(&self, option: i32, value: u32) -> io::Result<()> {
        cvt(unsafe { __urc_net_set_option(self.fd(), option, value) })
    }
    fn option(&self, option: i32) -> io::Result<u32> {
        let mut out = 0;
        cvt(unsafe { __urc_net_get_option(self.fd(), option, &mut out) })?;
        Ok(out)
    }
    fn set_timeout(&self, write: bool, duration: Option<Duration>) -> io::Result<()> {
        if duration == Some(Duration::ZERO) {
            return Err(invalid("cannot set a 0 duration timeout"));
        }
        let duration = duration.unwrap_or(Duration::ZERO);
        cvt(unsafe {
            __urc_net_set_timeout(
                self.fd(),
                write as i32,
                duration.as_secs(),
                duration.subsec_nanos(),
            )
        })
    }
    fn timeout(&self, write: bool) -> io::Result<Option<Duration>> {
        let mut seconds = 0;
        let mut nanos = 0;
        cvt(unsafe { __urc_net_get_timeout(self.fd(), write as i32, &mut seconds, &mut nanos) })?;
        if seconds == 0 && nanos == 0 {
            Ok(None)
        } else {
            Ok(Some(Duration::new(seconds, nanos)))
        }
    }
}
macro_rules! owned_socket_traits {
    ($ty:ident) => {
        impl AsRawFd for $ty {
            fn as_raw_fd(&self) -> RawFd {
                self.0.fd()
            }
        }
        impl AsFd for $ty {
            fn as_fd(&self) -> BorrowedFd<'_> {
                self.0.0.as_fd()
            }
        }
        impl IntoRawFd for $ty {
            fn into_raw_fd(self) -> RawFd {
                self.0.0.into_raw_fd()
            }
        }
        impl FromRawFd for $ty {
            unsafe fn from_raw_fd(fd: RawFd) -> Self {
                Self(Socket(unsafe { OwnedFd::from_raw_fd(fd) }))
            }
        }
        impl From<OwnedFd> for $ty {
            fn from(fd: OwnedFd) -> Self {
                Self(Socket(fd))
            }
        }
        impl From<$ty> for OwnedFd {
            fn from(socket: $ty) -> Self {
                socket.0.0
            }
        }
    };
}
macro_rules! socket_traits {
    ($ty:ident) => {
        owned_socket_traits!($ty);
        impl $ty {
            pub fn try_clone(&self) -> io::Result<Self> {
                Ok(Self(self.0.try_clone()?))
            }
            pub fn local_addr(&self) -> io::Result<SocketAddr> {
                self.0.address(false)
            }
            pub fn set_nonblocking(&self, enabled: bool) -> io::Result<()> {
                cvt(unsafe { __urc_net_nonblocking(self.0.fd(), enabled as i32) })
            }
            pub fn set_ttl(&self, ttl: u32) -> io::Result<()> {
                self.0.set_option(1, ttl)
            }
            pub fn ttl(&self) -> io::Result<u32> {
                self.0.option(1)
            }
            pub fn take_error(&self) -> io::Result<Option<io::Error>> {
                let code = self.0.option(6)? as i32;
                if code == 0 {
                    Ok(None)
                } else {
                    Ok(Some(io::Error::from_raw_os_error(code)))
                }
            }
        }
    };
}
macro_rules! timeouts {
    ($ty:ident) => {
        impl $ty {
            pub fn set_read_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
                self.0.set_timeout(false, timeout)
            }
            pub fn set_write_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
                self.0.set_timeout(true, timeout)
            }
            pub fn read_timeout(&self) -> io::Result<Option<Duration>> {
                self.0.timeout(false)
            }
            pub fn write_timeout(&self) -> io::Result<Option<Duration>> {
                self.0.timeout(true)
            }
        }
    };
}

#[derive(Debug)]
pub struct TcpStream(Socket);
socket_traits!(TcpStream);
timeouts!(TcpStream);
impl TcpStream {
    pub fn connect<A: ToSocketAddrs>(address: A) -> io::Result<Self> {
        each_address(address, |address| {
            let socket = Socket::new(address, false)?;
            socket.connect(address)?;
            Ok(Self(socket))
        })
    }
    pub fn connect_timeout(address: &SocketAddr, timeout: Duration) -> io::Result<Self> {
        if timeout.is_zero() {
            return Err(invalid("cannot set a 0 duration timeout"));
        }
        let socket = Socket::new(address, false)?;
        cvt(unsafe {
            __urc_net_connect_timeout(
                socket.fd(),
                &Address::from_socket(address),
                timeout.as_secs(),
                timeout.subsec_nanos(),
            )
        })?;
        Ok(Self(socket))
    }
    pub fn peer_addr(&self) -> io::Result<SocketAddr> {
        self.0.address(true)
    }
    pub fn shutdown(&self, how: Shutdown) -> io::Result<()> {
        let how = match how {
            Shutdown::Read => 0,
            Shutdown::Write => 1,
            Shutdown::Both => 2,
        };
        cvt(unsafe { __urc_net_shutdown(self.0.fd(), how) })
    }
    pub fn set_nodelay(&self, enabled: bool) -> io::Result<()> {
        self.0.set_option(0, enabled as u32)
    }
    pub fn nodelay(&self) -> io::Result<bool> {
        Ok(self.0.option(0)? != 0)
    }
    pub fn peek(&self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.recv(buf, true)
    }
}
impl Read for TcpStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.recv(buf, false)
    }
}
impl Read for &TcpStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.recv(buf, false)
    }
}
impl Write for TcpStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.send(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
impl Write for &TcpStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.send(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[derive(Debug)]
pub struct TcpListener(Socket);
socket_traits!(TcpListener);
impl TcpListener {
    pub fn bind<A: ToSocketAddrs>(address: A) -> io::Result<Self> {
        each_address(address, |address| {
            let socket = Socket::new(address, false)?;
            cvt(unsafe { __urc_net_bind(socket.fd(), &Address::from_socket(address), 1) })?;
            Ok(Self(socket))
        })
    }
    pub fn accept(&self) -> io::Result<(TcpStream, SocketAddr)> {
        let mut address = core::mem::MaybeUninit::<Address>::uninit();
        let socket =
            Socket::from_fd(unsafe { __urc_net_accept(self.0.fd(), address.as_mut_ptr()) })?;
        Ok((
            TcpStream(socket),
            unsafe { address.assume_init() }.to_socket(),
        ))
    }
    pub fn incoming(&self) -> Incoming<'_> {
        Incoming { listener: self }
    }
}
#[derive(Debug)]
pub struct Incoming<'a> {
    listener: &'a TcpListener,
}
impl Iterator for Incoming<'_> {
    type Item = io::Result<TcpStream>;
    fn next(&mut self) -> Option<Self::Item> {
        Some(self.listener.accept().map(|(socket, _)| socket))
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (usize::MAX, None)
    }
}
impl core::iter::FusedIterator for Incoming<'_> {}

#[derive(Debug)]
pub struct UdpSocket(Socket);
socket_traits!(UdpSocket);
timeouts!(UdpSocket);
impl UdpSocket {
    pub fn bind<A: ToSocketAddrs>(address: A) -> io::Result<Self> {
        each_address(address, |address| {
            let socket = Socket::new(address, true)?;
            cvt(unsafe { __urc_net_bind(socket.fd(), &Address::from_socket(address), 0) })?;
            Ok(Self(socket))
        })
    }
    pub fn connect<A: ToSocketAddrs>(&self, address: A) -> io::Result<()> {
        each_address(address, |address| self.0.connect(address))
    }
    pub fn peer_addr(&self) -> io::Result<SocketAddr> {
        self.0.address(true)
    }
    pub fn send_to<A: ToSocketAddrs>(&self, buf: &[u8], address: A) -> io::Result<usize> {
        // std sends to the first resolved address. Retrying would hide errors
        // and could transmit the datagram to a different destination.
        let address = address
            .to_socket_addrs()?
            .next()
            .ok_or_else(|| invalid("no addresses to send data to"))?;
        count(unsafe {
            __urc_net_send(
                self.0.fd(),
                buf.as_ptr(),
                buf.len(),
                &Address::from_socket(&address),
            )
        })
    }
    pub fn recv_from(&self, buf: &mut [u8]) -> io::Result<(usize, SocketAddr)> {
        self.0.recv_from(buf, false)
    }
    pub fn peek_from(&self, buf: &mut [u8]) -> io::Result<(usize, SocketAddr)> {
        self.0.recv_from(buf, true)
    }
    pub fn send(&self, buf: &[u8]) -> io::Result<usize> {
        self.0.send(buf)
    }
    pub fn recv(&self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.recv(buf, false)
    }
    pub fn peek(&self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.recv(buf, true)
    }
    pub fn broadcast(&self) -> io::Result<bool> {
        Ok(self.0.option(2)? != 0)
    }
    pub fn set_broadcast(&self, enabled: bool) -> io::Result<()> {
        self.0.set_option(2, enabled as u32)
    }
    pub fn multicast_loop_v4(&self) -> io::Result<bool> {
        Ok(self.0.option(3)? != 0)
    }
    pub fn set_multicast_loop_v4(&self, enabled: bool) -> io::Result<()> {
        self.0.set_option(3, enabled as u32)
    }
    pub fn multicast_ttl_v4(&self) -> io::Result<u32> {
        self.0.option(4)
    }
    pub fn set_multicast_ttl_v4(&self, ttl: u32) -> io::Result<()> {
        self.0.set_option(4, ttl)
    }
    pub fn multicast_loop_v6(&self) -> io::Result<bool> {
        Ok(self.0.option(5)? != 0)
    }
    pub fn set_multicast_loop_v6(&self, enabled: bool) -> io::Result<()> {
        self.0.set_option(5, enabled as u32)
    }
    pub fn join_multicast_v4(&self, group: &Ipv4Addr, interface: &Ipv4Addr) -> io::Result<()> {
        self.multicast_v4(true, group, interface)
    }
    pub fn leave_multicast_v4(&self, group: &Ipv4Addr, interface: &Ipv4Addr) -> io::Result<()> {
        self.multicast_v4(false, group, interface)
    }
    fn multicast_v4(&self, join: bool, group: &Ipv4Addr, interface: &Ipv4Addr) -> io::Result<()> {
        cvt(unsafe {
            __urc_net_multicast(
                self.0.fd(),
                join as i32,
                0,
                group.octets().as_ptr(),
                interface.octets().as_ptr(),
                0,
            )
        })
    }
    pub fn join_multicast_v6(&self, group: &Ipv6Addr, interface: u32) -> io::Result<()> {
        self.multicast_v6(true, group, interface)
    }
    pub fn leave_multicast_v6(&self, group: &Ipv6Addr, interface: u32) -> io::Result<()> {
        self.multicast_v6(false, group, interface)
    }
    fn multicast_v6(&self, join: bool, group: &Ipv6Addr, interface: u32) -> io::Result<()> {
        cvt(unsafe {
            __urc_net_multicast(
                self.0.fd(),
                join as i32,
                1,
                group.octets().as_ptr(),
                core::ptr::null(),
                interface,
            )
        })
    }
}

#[path = "net_local.rs"]
pub(crate) mod local;
