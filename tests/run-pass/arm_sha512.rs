#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[target_feature(enable = "sha3")]
unsafe fn check() {
    use core::arch::aarch64::*;
    unsafe {
        let a = core::mem::transmute([0x1234_5678_90ab_cdefu64, 0x4321_090a_0cba_9876]);
        let b = core::mem::transmute([0xfedc_ba09_8765_4321u64, 0x0876_5432_1001_2345]);
        let c = core::mem::transmute([0x55aa_55aa_1234_5678u64, 0x77dd_77dd_eeff_0022]);
        let actual: [[u64; 2]; 4] = [
            core::mem::transmute(vsha512hq_u64(a, b, c)),
            core::mem::transmute(vsha512h2q_u64(a, b, c)),
            core::mem::transmute(vsha512su0q_u64(a, b)),
            core::mem::transmute(vsha512su1q_u64(a, b, c)),
        ];
        assert_eq!(
            actual,
            [
                [0x356d1d12c06d79a9, 0xf095783836daead3],
                [0xf56519408bde23b2, 0xaee99b4b529475f6],
                [0x698a3e16a8f45182, 0x228e41d4e5f5a6cb],
                [0xc55949a22d56e156, 0x22fa5ab67e88f53d],
            ]
        );
    }
}

fn main() {
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    unsafe {
        check();
    }
}
