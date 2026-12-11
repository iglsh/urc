//! I/O errors retain custom payloads and keep OS codes distinct from portable
//! error kinds. Platform errno values and message buffers stay behind C ABI.
use super::ErrorKind;
use alloc_crate::boxed::Box;
use alloc_crate::string::String;
use core::{error, fmt};

type Payload = Box<dyn error::Error + Send + Sync>;
pub struct Error {
    repr: Repr,
}
enum Repr {
    Os(i32),
    Simple(ErrorKind),
    Message(ErrorKind, &'static str),
    Custom { kind: ErrorKind, error: Payload },
}
impl Error {
    pub fn new<E: Into<Payload>>(kind: ErrorKind, error: E) -> Self {
        Self {
            repr: Repr::Custom {
                kind,
                error: error.into(),
            },
        }
    }
    pub fn other<E: Into<Payload>>(error: E) -> Self {
        Self::new(ErrorKind::Other, error)
    }
    pub fn from_raw_os_error(code: i32) -> Self {
        Self {
            repr: Repr::Os(code),
        }
    }
    pub fn last_os_error() -> Self {
        #[cfg(unix)]
        {
            unsafe extern "C" {
                fn __urc_errno() -> i32;
            }
            Self::from_raw_os_error(unsafe { __urc_errno() })
        }
        #[cfg(not(unix))]
        {
            Self::from(ErrorKind::Other)
        }
    }
    pub fn kind(&self) -> ErrorKind {
        match &self.repr {
            Repr::Os(code) => os_kind(*code),
            Repr::Simple(kind) | Repr::Message(kind, _) | Repr::Custom { kind, .. } => *kind,
        }
    }
    pub fn raw_os_error(&self) -> Option<i32> {
        match self.repr {
            Repr::Os(code) => Some(code),
            _ => None,
        }
    }
    pub fn get_ref(&self) -> Option<&(dyn error::Error + Send + Sync + 'static)> {
        match &self.repr {
            Repr::Custom { error, .. } => Some(&**error),
            _ => None,
        }
    }
    pub fn get_mut(&mut self) -> Option<&mut (dyn error::Error + Send + Sync + 'static)> {
        match &mut self.repr {
            Repr::Custom { error, .. } => Some(&mut **error),
            _ => None,
        }
    }
    pub fn into_inner(self) -> Option<Payload> {
        match self.repr {
            Repr::Custom { error, .. } => Some(error),
            _ => None,
        }
    }
    pub fn downcast<E: error::Error + Send + Sync + 'static>(self) -> Result<E, Self> {
        match self.repr {
            Repr::Custom { kind, error } => match error.downcast::<E>() {
                Ok(value) => Ok(*value),
                Err(error) => Err(Self {
                    repr: Repr::Custom { kind, error },
                }),
            },
            repr => Err(Self { repr }),
        }
    }
    pub(super) fn message(kind: ErrorKind, message: &'static str) -> Self {
        Self {
            repr: Repr::Message(kind, message),
        }
    }
}
impl From<ErrorKind> for Error {
    fn from(kind: ErrorKind) -> Self {
        Self {
            repr: Repr::Simple(kind),
        }
    }
}
impl From<alloc_crate::ffi::NulError> for Error {
    fn from(_: alloc_crate::ffi::NulError) -> Self {
        Self::message(ErrorKind::InvalidInput, "data provided contains a nul byte")
    }
}
impl From<alloc_crate::collections::TryReserveError> for Error {
    fn from(_: alloc_crate::collections::TryReserveError) -> Self {
        Self::from(ErrorKind::OutOfMemory)
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.repr {
            Repr::Os(code) => write!(f, "{} (os error {})", os_message(*code), code),
            Repr::Simple(kind) => f.write_str(kind.as_str()),
            Repr::Message(_, message) => f.write_str(message),
            Repr::Custom { error, .. } => fmt::Display::fmt(error, f),
        }
    }
}
impl fmt::Debug for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.repr {
            Repr::Os(code) => f
                .debug_struct("Os")
                .field("code", code)
                .field("kind", &self.kind())
                .field("message", &os_message(*code))
                .finish(),
            Repr::Simple(kind) => f.debug_tuple("Kind").field(kind).finish(),
            Repr::Message(kind, message) => f
                .debug_struct("Error")
                .field("kind", kind)
                .field("message", message)
                .finish(),
            Repr::Custom { kind, error } => f
                .debug_struct("Custom")
                .field("kind", kind)
                .field("error", error)
                .finish(),
        }
    }
}
impl error::Error for Error {
    fn source(&self) -> Option<&(dyn error::Error + 'static)> {
        self.get_ref().and_then(|error| error.source())
    }
    #[allow(deprecated)]
    fn cause(&self) -> Option<&dyn error::Error> {
        self.get_ref().and_then(|error| error.cause())
    }
}
impl fmt::Display for ErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}
fn os_message(code: i32) -> String {
    #[cfg(unix)]
    {
        unsafe extern "C" {
            fn __urc_error_message(code: i32, buffer: *mut u8, length: usize);
        }
        let mut buffer = [0u8; 1024];
        unsafe { __urc_error_message(code, buffer.as_mut_ptr(), buffer.len()) };
        let length = buffer
            .iter()
            .position(|&byte| byte == 0)
            .unwrap_or(buffer.len());
        String::from_utf8_lossy(&buffer[..length]).into_owned()
    }
    #[cfg(not(unix))]
    {
        alloc_crate::format!("OS error {code}")
    }
}
fn os_kind(code: i32) -> ErrorKind {
    #[cfg(unix)]
    {
        unsafe extern "C" {
            fn __urc_error_kind(code: i32) -> u32;
        }
        match unsafe { __urc_error_kind(code) } {
            1 => ErrorKind::NotFound,
            2 => ErrorKind::PermissionDenied,
            3 => ErrorKind::ConnectionRefused,
            4 => ErrorKind::ConnectionReset,
            5 => ErrorKind::ConnectionAborted,
            6 => ErrorKind::NotConnected,
            7 => ErrorKind::AddrInUse,
            8 => ErrorKind::AddrNotAvailable,
            9 => ErrorKind::BrokenPipe,
            10 => ErrorKind::AlreadyExists,
            11 => ErrorKind::WouldBlock,
            12 => ErrorKind::InvalidInput,
            13 => ErrorKind::TimedOut,
            14 => ErrorKind::Interrupted,
            15 => ErrorKind::Unsupported,
            16 => ErrorKind::OutOfMemory,
            17 => ErrorKind::DirectoryNotEmpty,
            18 => ErrorKind::ReadOnlyFilesystem,
            19 => ErrorKind::FilesystemLoop,
            20 => ErrorKind::StaleNetworkFileHandle,
            21 => ErrorKind::InvalidFilename,
            22 => ErrorKind::ArgumentListTooLong,
            23 => ErrorKind::NetworkDown,
            24 => ErrorKind::NetworkUnreachable,
            25 => ErrorKind::HostUnreachable,
            26 => ErrorKind::StorageFull,
            27 => ErrorKind::NotADirectory,
            28 => ErrorKind::IsADirectory,
            29 => ErrorKind::NotSeekable,
            30 => ErrorKind::QuotaExceeded,
            31 => ErrorKind::FileTooLarge,
            32 => ErrorKind::ResourceBusy,
            33 => ErrorKind::ExecutableFileBusy,
            34 => ErrorKind::Deadlock,
            35 => ErrorKind::CrossesDevices,
            36 => ErrorKind::TooManyLinks,
            37 => ErrorKind::InProgress,
            38 => ErrorKind::TooManyOpenFiles,
            _ => ErrorKind::Uncategorized,
        }
    }
    #[cfg(not(unix))]
    {
        let _ = code;
        ErrorKind::Uncategorized
    }
}
