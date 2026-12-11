pub fn object(_: &(dyn std::error::Error + std::panic::UnwindSafe + Send + Sync)) {}
pub fn wrapper(value: std::panic::AssertUnwindSafe<u32>) -> core::panic::AssertUnwindSafe<u32> {
    value
}
pub fn traits<T: std::panic::RefUnwindSafe + std::panic::UnwindSafe>(_: T) {
    fn require_core<T: core::panic::RefUnwindSafe + core::panic::UnwindSafe>(_: T) {}
    require_core(core::panic::AssertUnwindSafe(0));
}
fn main() {}
