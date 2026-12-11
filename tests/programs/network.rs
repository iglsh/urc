use std::io::{ErrorKind, Read, Write};
use std::net::{
    IpAddr, Ipv4Addr, Ipv6Addr, Shutdown, SocketAddr, SocketAddrV4, SocketAddrV6, TcpListener,
    TcpStream, ToSocketAddrs, UdpSocket,
};
use std::os::fd::{AsFd, AsRawFd, FromRawFd, IntoRawFd, OwnedFd};
use std::os::unix::net::{UnixListener, UnixStream};
use std::time::Duration;

fn unix_streams() {
    let (left, right) = UnixStream::pair().unwrap();
    assert_ne!(left.as_raw_fd(), right.as_raw_fd());
    assert!(left.local_addr().unwrap().is_unnamed());
    assert!(left.peer_addr().unwrap().is_unnamed());
    let mut left = left.try_clone().unwrap();
    let right: OwnedFd = right.into();
    let right = UnixStream::from(right);
    let mut borrowed = &right;
    left.set_nonblocking(true).unwrap();
    let mut data = [0; 4];
    assert_eq!(left.read(&mut data).unwrap_err().kind(), ErrorKind::WouldBlock);
    borrowed.write_all(b"ping").unwrap();
    left.read_exact(&mut data).unwrap();
    assert_eq!(&data, b"ping");
    right.shutdown(Shutdown::Write).unwrap();
    assert_eq!(left.read(&mut data).unwrap(), 0);

    let name = format!("/tmp/urc-network-{}.sock", std::process::id());
    let path = std::path::Path::new(&name);
    let listener = UnixListener::bind(path).unwrap();
    assert_eq!(listener.local_addr().unwrap().as_pathname(), Some(path));
    let mut client = UnixStream::connect(path).unwrap();
    assert_eq!(client.peer_addr().unwrap().as_pathname(), Some(path));
    let (mut accepted, peer) = listener.accept().unwrap();
    assert!(peer.is_unnamed());
    accepted.write_all(b"pong").unwrap();
    client.read_exact(&mut data).unwrap();
    assert_eq!(&data, b"pong");
    std::fs::remove_file(path).unwrap();
}

fn addresses() {
    let v4 = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 1234);
    let v6 = SocketAddrV6::new(Ipv6Addr::LOCALHOST, 2345, 12, 34);
    assert_eq!(
        v4.to_socket_addrs().unwrap().collect::<Vec<_>>(),
        vec![SocketAddr::V4(v4)]
    );
    assert_eq!(
        v6.to_socket_addrs().unwrap().collect::<Vec<_>>(),
        vec![SocketAddr::V6(v6)]
    );
    assert_eq!(
        (Ipv4Addr::LOCALHOST, 1234)
            .to_socket_addrs()
            .unwrap()
            .next(),
        Some(SocketAddr::V4(v4))
    );
    assert_eq!(
        (Ipv6Addr::LOCALHOST, 2345)
            .to_socket_addrs()
            .unwrap()
            .next()
            .unwrap()
            .port(),
        2345
    );
    assert_eq!(
        (IpAddr::V4(Ipv4Addr::LOCALHOST), 1234)
            .to_socket_addrs()
            .unwrap()
            .next(),
        Some(SocketAddr::V4(v4))
    );
    assert_eq!(
        "127.0.0.1:1234".to_socket_addrs().unwrap().next(),
        Some(SocketAddr::V4(v4))
    );
    assert_eq!(
        "[::1]:2345".to_socket_addrs().unwrap().next().unwrap().ip(),
        IpAddr::V6(Ipv6Addr::LOCALHOST)
    );
    for host in ["localhost".to_string(), "127.0.0.1".to_string()] {
        let items: Vec<_> = (host.clone(), 3456).to_socket_addrs().unwrap().collect();
        assert!(!items.is_empty());
        assert!(
            items
                .iter()
                .all(|address| address.ip().is_loopback() && address.port() == 3456)
        );
        assert!(
            (host.as_str(), 3456)
                .to_socket_addrs()
                .unwrap()
                .next()
                .is_some()
        );
    }
    let text = "localhost:1234".to_string();
    assert!((&text).to_socket_addrs().unwrap().next().is_some());
    assert_eq!(
        (&[SocketAddr::V4(v4), SocketAddr::V6(v6)][..])
            .to_socket_addrs()
            .unwrap()
            .count(),
        2
    );
    for invalid in [
        "no-port",
        "localhost:no-port",
        "127.0.0.1:65536",
        "local\0host:80",
    ] {
        assert!(invalid.to_socket_addrs().is_err(), "accepted {invalid}");
    }
    assert!(("bad host name", 80).to_socket_addrs().is_err());
    assert_eq!(
        TcpStream::connect(&[] as &[SocketAddr]).unwrap_err().kind(),
        ErrorKind::InvalidInput
    );
    assert_eq!(
        TcpListener::bind(&[] as &[SocketAddr]).unwrap_err().kind(),
        ErrorKind::InvalidInput
    );
    assert_eq!(
        UdpSocket::bind(&[] as &[SocketAddr]).unwrap_err().kind(),
        ErrorKind::InvalidInput
    );
}

fn timeouts(socket: &UdpSocket) {
    assert_eq!(socket.read_timeout().unwrap(), None);
    assert_eq!(socket.write_timeout().unwrap(), None);
    assert_eq!(
        socket
            .set_read_timeout(Some(Duration::ZERO))
            .unwrap_err()
            .kind(),
        ErrorKind::InvalidInput
    );
    assert_eq!(
        socket
            .set_write_timeout(Some(Duration::ZERO))
            .unwrap_err()
            .kind(),
        ErrorKind::InvalidInput
    );
    let timeout = Duration::from_millis(25);
    socket.set_read_timeout(Some(timeout)).unwrap();
    socket.set_write_timeout(Some(timeout)).unwrap();
    assert!(socket.read_timeout().unwrap().unwrap() >= timeout);
    assert!(socket.write_timeout().unwrap().unwrap() >= timeout);
    let error = socket.recv_from(&mut [0; 1]).unwrap_err();
    assert!(matches!(
        error.kind(),
        ErrorKind::WouldBlock | ErrorKind::TimedOut
    ));
    socket
        .set_read_timeout(Some(Duration::from_nanos(1)))
        .unwrap();
    assert!(socket.read_timeout().unwrap().unwrap() > Duration::ZERO);
    socket.set_read_timeout(None).unwrap();
    socket.set_write_timeout(None).unwrap();
    assert_eq!(socket.read_timeout().unwrap(), None);
    assert_eq!(socket.write_timeout().unwrap(), None);
}

fn tcp(ip: IpAddr) {
    // Some upstream socket implementations start connecting before
    // validating a zero timeout. Test URC's validation on a separate socket.
    #[cfg(urc_network_test)]
    {
        let probe = TcpListener::bind((ip, 0)).unwrap();
        assert_eq!(
            TcpStream::connect_timeout(&probe.local_addr().unwrap(), Duration::ZERO)
                .unwrap_err()
                .kind(),
            ErrorKind::InvalidInput
        );
    }
    let listener = TcpListener::bind((ip, 0)).unwrap();
    let address = listener.local_addr().unwrap();
    assert_eq!(address.ip(), ip);
    assert_ne!(address.port(), 0);
    assert!(listener.as_raw_fd() > 2);
    assert_eq!(
        TcpListener::bind(address).unwrap_err().kind(),
        ErrorKind::AddrInUse
    );
    listener.set_nonblocking(true).unwrap();
    assert_eq!(listener.accept().unwrap_err().kind(), ErrorKind::WouldBlock);
    listener.set_nonblocking(false).unwrap();
    if ip.is_ipv4() {
        listener.set_ttl(42).unwrap();
        assert_eq!(listener.ttl().unwrap(), 42);
    }
    assert!(listener.take_error().unwrap().is_none());
    let owned: OwnedFd = listener.try_clone().unwrap().into();
    drop(listener);
    let listener = TcpListener::from(owned);
    let listener = TcpListener::from(listener.as_fd().try_clone_to_owned().unwrap());

    let server = std::thread::spawn(move || {
        let (stream, peer) = listener.accept().unwrap();
        assert_eq!(stream.peer_addr().unwrap(), peer);
        assert_eq!(stream.local_addr().unwrap(), address);
        let stream = TcpStream::from(OwnedFd::from(stream));
        stream
            .set_read_timeout(Some(Duration::from_secs(2)))
            .unwrap();
        stream
            .set_write_timeout(Some(Duration::from_secs(2)))
            .unwrap();
        assert!(stream.read_timeout().unwrap().is_some());
        assert!(stream.write_timeout().unwrap().is_some());
        let mut shared = &stream;
        let mut data = [0; 4];
        shared.read_exact(&mut data).unwrap();
        assert_eq!(&data, b"ping");
        shared.write_all(b"pong").unwrap();
        stream.shutdown(Shutdown::Write).unwrap();
        assert_eq!(shared.read(&mut data).unwrap(), 0);
    });
    let stream = TcpStream::connect_timeout(&address, Duration::from_secs(2)).unwrap();
    assert_eq!(stream.peer_addr().unwrap(), address);
    stream.set_nodelay(true).unwrap();
    assert!(stream.nodelay().unwrap());
    stream.set_nodelay(false).unwrap();
    assert!(!stream.nodelay().unwrap());
    if ip.is_ipv4() {
        stream.set_ttl(51).unwrap();
        assert_eq!(stream.ttl().unwrap(), 51);
    }
    assert!(stream.take_error().unwrap().is_none());
    stream.set_nonblocking(true).unwrap();
    assert_eq!(
        (&stream).read(&mut [0; 1]).unwrap_err().kind(),
        ErrorKind::WouldBlock
    );
    stream.set_nonblocking(false).unwrap();
    stream
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    let mut stream = stream.try_clone().unwrap();
    stream.write_all(b"ping").unwrap();
    let mut peeked = [0; 4];
    let count = stream.peek(&mut peeked).unwrap();
    assert!(count > 0);
    assert_eq!(&peeked[..count], &b"pong"[..count]);
    let mut data = Vec::new();
    stream.read_to_end(&mut data).unwrap();
    assert_eq!(data, b"pong");
    stream.shutdown(Shutdown::Write).unwrap();
    server.join().unwrap();

    let listener = TcpListener::bind((ip, 0)).unwrap();
    let address = listener.local_addr().unwrap();
    let client = TcpStream::connect(address).unwrap();
    let mut incoming = listener.incoming();
    let stream = incoming.next().unwrap().unwrap();
    let fd = stream.into_raw_fd();
    let stream = unsafe { TcpStream::from_raw_fd(fd) };
    drop(stream);
    // Writes after local shutdown must produce a real error, without SIGPIPE.
    client.shutdown(Shutdown::Write).unwrap();
    assert!((&client).write(b"closed").is_err());
}

fn udp(ip: IpAddr) {
    let receiver = UdpSocket::bind((ip, 0)).unwrap();
    let address = receiver.local_addr().unwrap();
    let sender = UdpSocket::bind((ip, 0)).unwrap();
    assert_ne!(address.port(), 0);
    assert_eq!(
        UdpSocket::bind(address).unwrap_err().kind(),
        ErrorKind::AddrInUse
    );
    assert_eq!(
        sender
            .send_to(b"data", &[] as &[SocketAddr])
            .unwrap_err()
            .kind(),
        ErrorKind::InvalidInput
    );
    assert!(sender.peer_addr().is_err());
    timeouts(&receiver);
    receiver.set_nonblocking(true).unwrap();
    assert_eq!(
        receiver.recv(&mut [0; 4]).unwrap_err().kind(),
        ErrorKind::WouldBlock
    );
    receiver.set_nonblocking(false).unwrap();
    receiver
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    sender
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    assert_eq!(sender.send_to(b"data", address).unwrap(), 4);
    let mut data = [0; 16];
    let (n, peer) = receiver.peek_from(&mut data).unwrap();
    assert_eq!(n, 4);
    assert_eq!(&data[..n], b"data");
    assert_eq!(peer, sender.local_addr().unwrap());
    assert_eq!(receiver.recv_from(&mut data).unwrap(), (4, peer));
    receiver.connect(peer).unwrap();
    sender.connect(address).unwrap();
    assert_eq!(sender.peer_addr().unwrap(), address);
    let owned: OwnedFd = sender.try_clone().unwrap().into();
    let clone = UdpSocket::from(owned);
    drop(sender);
    clone.send(b"response").unwrap();
    assert_eq!(receiver.peek(&mut data).unwrap(), 8);
    assert_eq!(receiver.recv(&mut data).unwrap(), 8);
    assert_eq!(&data[..8], b"response");
    receiver.send(b"").unwrap();
    assert_eq!(clone.recv(&mut data).unwrap(), 0);
    assert!(clone.take_error().unwrap().is_none());
    if ip.is_ipv4() {
        clone.set_ttl(32).unwrap();
        assert_eq!(clone.ttl().unwrap(), 32);
    }
    clone.set_broadcast(true).unwrap();
    assert!(clone.broadcast().unwrap());
    clone.set_broadcast(false).unwrap();
    assert!(!clone.broadcast().unwrap());
    if ip.is_ipv4() {
        clone.set_multicast_loop_v4(false).unwrap();
        assert!(!clone.multicast_loop_v4().unwrap());
        clone.set_multicast_loop_v4(true).unwrap();
        assert!(clone.multicast_loop_v4().unwrap());
        clone.set_multicast_ttl_v4(17).unwrap();
        assert_eq!(clone.multicast_ttl_v4().unwrap(), 17);
        let group = Ipv4Addr::new(239, 255, 42, 42);
        clone
            .join_multicast_v4(&group, &Ipv4Addr::LOCALHOST)
            .unwrap();
        clone
            .leave_multicast_v4(&group, &Ipv4Addr::LOCALHOST)
            .unwrap();
        assert!(
            clone
                .leave_multicast_v4(&group, &Ipv4Addr::LOCALHOST)
                .is_err()
        );
    } else {
        clone.set_multicast_loop_v6(false).unwrap();
        assert!(!clone.multicast_loop_v6().unwrap());
        clone.set_multicast_loop_v6(true).unwrap();
        assert!(clone.multicast_loop_v6().unwrap());
    }
}

fn descriptors() {
    // A dropped listener must release its port. A dropped owned descriptor must
    // close, while into_raw_fd must leave the descriptor usable.
    for _ in 0..32 {
        let socket = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = socket.local_addr().unwrap();
        let fd = socket.into_raw_fd();
        let socket = unsafe { TcpListener::from_raw_fd(fd) };
        let owned: OwnedFd = socket.into();
        drop(owned);
        assert!(TcpListener::bind(address).is_ok());
        unsafe extern "C" {
            fn fcntl(fd: i32, command: i32, ...) -> i32;
        }
        assert_eq!(unsafe { fcntl(fd, 1) }, -1);
    }
    let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
    unsafe extern "C" {
        fn fcntl(fd: i32, command: i32, ...) -> i32;
    }
    assert_ne!(unsafe { fcntl(socket.as_raw_fd(), 1) } & 1, 0); // FD_CLOEXEC
    let copy = socket.try_clone().unwrap();
    assert_ne!(unsafe { fcntl(copy.as_raw_fd(), 1) } & 1, 0);
}

fn fallback() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap();
    let invalid: SocketAddr = "192.0.2.1:0".parse().unwrap();
    let fallback = [invalid, "127.0.0.1:0".parse().unwrap()];
    assert!(
        TcpListener::bind(&fallback[..])
            .unwrap()
            .local_addr()
            .unwrap()
            .ip()
            .is_loopback()
    );
    assert!(
        UdpSocket::bind(&fallback[..])
            .unwrap()
            .local_addr()
            .unwrap()
            .ip()
            .is_loopback()
    );
    // No TCP listener can be assigned port zero by bind.
    let refused: SocketAddr = "127.0.0.1:0".parse().unwrap();
    for error in [
        TcpStream::connect(refused).unwrap_err(),
        TcpStream::connect_timeout(&refused, Duration::from_secs(1)).unwrap_err(),
    ] {
        assert!(matches!(
            error.kind(),
            ErrorKind::ConnectionRefused | ErrorKind::AddrNotAvailable
        ));
        assert!(error.raw_os_error().is_some());
    }
    let list = [refused, address];
    let _client = TcpStream::connect(&list[..]).unwrap();
    let _server = listener.accept().unwrap();
    let udp = UdpSocket::bind("127.0.0.1:0").unwrap();
    let wrong_family: SocketAddr = "[::1]:1".parse().unwrap();
    // send_to tries only the first address, unlike bind/connect.
    assert!(udp.send_to(b"x", &[wrong_family, refused][..]).is_err());
}

fn peer(address: &str) {
    let mut stream = TcpStream::connect(address).unwrap();
    stream
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    stream.write_all(b"native request").unwrap();
    stream.shutdown(Shutdown::Write).unwrap();
    let mut response = String::new();
    stream.read_to_string(&mut response).unwrap();
    assert_eq!(response, "host response");
    println!("host peer ok");
}

fn main() {
    if let Some(address) = std::env::args().nth(1) {
        peer(&address);
        return;
    }
    addresses();
    tcp(IpAddr::V4(Ipv4Addr::LOCALHOST));
    udp(IpAddr::V4(Ipv4Addr::LOCALHOST));
    tcp(IpAddr::V6(Ipv6Addr::LOCALHOST));
    udp(IpAddr::V6(Ipv6Addr::LOCALHOST));
    descriptors();
    unix_streams();
    fallback();
    println!("network ok");
}
