#![feature(const_trait_impl)]

const PERIODS: [u64; 5] = [60, 900, 3600, 86400, u64::MAX];

#[derive(Default)]
struct Samples([u32; PERIODS.len()]);

mod overridden {
    const trait LogicalLength {
        fn len(&self) -> usize;
    }

    const impl LogicalLength for [u64; 5] {
        fn len(&self) -> usize {
            3
        }
    }

    const DATA: [u64; 5] = [1, 2, 3, 4, 5];
    pub const LENGTH: usize = DATA.len();
}

fn main() {
    let samples = Samples::default();
    assert_eq!(samples.0, [0; 5]);
    assert_eq!(overridden::LENGTH, 3);
    println!("{}", samples.0.len());
}
