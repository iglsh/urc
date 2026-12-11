#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "dit")]
unsafe fn read_dit() -> u64 {
    #[allow(unused_mut)]
    let mut value;
    unsafe {
        core::arch::asm!("mrs {}, dit", lateout(reg) value, options(nomem, nostack, preserves_flags));
    }
    value
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "dit")]
unsafe fn write_dit(value: u64) {
    unsafe {
        core::arch::asm!("msr dit, {}", in(reg) value, options(nostack));
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "dit")]
unsafe fn check_dit() {
    unsafe {
        let initial = read_dit();
        let cleared = initial & !(1 << 24);
        write_dit(cleared);
        core::arch::asm!("dsb nsh", "isb sy", options(nostack));
        let before = read_dit();
        core::arch::asm!("msr dit, #{}", const 1, options(nostack));
        let enabled = read_dit();
        core::arch::asm!("msr dit, #1", options(nostack));
        write_dit(initial);
        let restored = read_dit();

        assert_eq!(before, cleared);
        assert_eq!(enabled, cleared | (1 << 24));
        assert_eq!(restored, initial);
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sb")]
unsafe fn speculation_barrier() {
    unsafe {
        core::arch::asm!("sb", options(nostack));
    }
}

fn main() {
    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("dit") {
            unsafe {
                check_dit();
            }
        }
        if std::arch::is_aarch64_feature_detected!("sb") {
            unsafe {
                speculation_barrier();
            }
        }
    }
}
