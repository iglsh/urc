pub use core::time::Duration;
const BILLION: i128 = 1_000_000_000;
fn now(monotonic: bool) -> (i64, i64) {
    unsafe extern "C" {
        fn __urc_time(monotonic: i32, seconds: *mut i64, nanos: *mut i64) -> i32;
    }
    let (mut seconds, mut nanos) = (0, 0);
    assert_eq!(
        unsafe { __urc_time(monotonic as i32, &mut seconds, &mut nanos) },
        0,
        "could not read OS clock"
    );
    (seconds, nanos)
}
fn duration(nanos: u128) -> Duration {
    Duration::new(
        (nanos / BILLION as u128) as u64,
        (nanos % BILLION as u128) as u32,
    )
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Instant(Duration);
impl Instant {
    pub fn now() -> Self {
        let (seconds, nanos) = now(true);
        Self(Duration::new(seconds as u64, nanos as u32))
    }
    pub fn elapsed(&self) -> Duration {
        Self::now().duration_since(*self)
    }
    pub fn duration_since(&self, earlier: Self) -> Duration {
        self.checked_duration_since(earlier)
            .unwrap_or(Duration::ZERO)
    }
    pub fn saturating_duration_since(&self, earlier: Self) -> Duration {
        self.duration_since(earlier)
    }
    pub fn checked_duration_since(&self, earlier: Self) -> Option<Duration> {
        self.0.checked_sub(earlier.0)
    }
    pub fn checked_add(&self, other: Duration) -> Option<Self> {
        self.0.checked_add(other).map(Self)
    }
    pub fn checked_sub(&self, other: Duration) -> Option<Self> {
        self.0.checked_sub(other).map(Self)
    }
}
impl core::ops::Sub for Instant {
    type Output = Duration;
    fn sub(self, other: Self) -> Duration {
        self.duration_since(other)
    }
}
impl core::ops::Sub<Duration> for Instant {
    type Output = Self;
    fn sub(self, other: Duration) -> Self {
        self.checked_sub(other).expect("instant underflow")
    }
}
impl core::ops::Add<Duration> for Instant {
    type Output = Self;
    fn add(self, other: Duration) -> Self {
        self.checked_add(other).expect("instant overflow")
    }
}
impl core::ops::AddAssign<Duration> for Instant {
    fn add_assign(&mut self, other: Duration) {
        *self = *self + other;
    }
}
impl core::ops::SubAssign<Duration> for Instant {
    fn sub_assign(&mut self, other: Duration) {
        *self = *self - other;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SystemTime(i128);
#[derive(Clone, Debug)]
pub struct SystemTimeError(Duration);
impl SystemTimeError {
    pub fn duration(&self) -> Duration {
        self.0
    }
}
impl core::fmt::Display for SystemTimeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("second time provided was later than self")
    }
}
impl core::error::Error for SystemTimeError {}
impl SystemTime {
    pub const UNIX_EPOCH: Self = Self(0);
    pub fn now() -> Self {
        let (seconds, nanos) = now(false);
        Self::from_parts(seconds, nanos)
    }
    pub(crate) fn from_parts(seconds: i64, nanos: i64) -> Self {
        Self(seconds as i128 * BILLION + nanos as i128)
    }
    pub(crate) fn parts(&self) -> (i64, i64) {
        (
            (self.0.div_euclid(BILLION)) as i64,
            (self.0.rem_euclid(BILLION)) as i64,
        )
    }
    pub fn duration_since(&self, earlier: Self) -> Result<Duration, SystemTimeError> {
        if self.0 >= earlier.0 {
            Ok(duration((self.0 - earlier.0) as u128))
        } else {
            Err(SystemTimeError(duration((earlier.0 - self.0) as u128)))
        }
    }
    pub fn elapsed(&self) -> Result<Duration, SystemTimeError> {
        Self::now().duration_since(*self)
    }
    fn checked(nanos: Option<i128>) -> Option<Self> {
        let n = nanos?;
        if n < i64::MIN as i128 * BILLION || n > i64::MAX as i128 * BILLION + BILLION - 1 {
            None
        } else {
            Some(Self(n))
        }
    }
    pub fn checked_add(&self, other: Duration) -> Option<Self> {
        Self::checked(self.0.checked_add(other.as_nanos() as i128))
    }
    pub fn checked_sub(&self, other: Duration) -> Option<Self> {
        Self::checked(self.0.checked_sub(other.as_nanos() as i128))
    }
}
impl core::ops::Add<Duration> for SystemTime {
    type Output = Self;
    fn add(self, other: Duration) -> Self {
        self.checked_add(other).expect("system time overflow")
    }
}
impl core::ops::Sub<Duration> for SystemTime {
    type Output = Self;
    fn sub(self, other: Duration) -> Self {
        self.checked_sub(other).expect("system time underflow")
    }
}
impl core::ops::AddAssign<Duration> for SystemTime {
    fn add_assign(&mut self, other: Duration) {
        *self = *self + other;
    }
}
impl core::ops::SubAssign<Duration> for SystemTime {
    fn sub_assign(&mut self, other: Duration) {
        *self = *self - other;
    }
}
pub const UNIX_EPOCH: SystemTime = SystemTime::UNIX_EPOCH;
