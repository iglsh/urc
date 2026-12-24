fn main() {
    println!("{} {}", 0xFFFF_FFFF_FFFF as u64, 0x8000_0000 as u32 as i32);
    println!("{} {}", -1 as i64 as u64, !0 as u16);
    println!("{} {}", { 200 } as u8, (1 << 20) as u64);
    println!("{} {}", 1 as f32, 1.5 as f32);
    println!("{} {}", (3 + 4) as f64, 3.9 as i32);
    println!("{}", if true { 0x7FFF_FFFF } else { 1 } as u32);
    println!("{:?} {:?}", 0x61 as char, 0xFFFF_FFFF_FFFF as *const u8);
    let small = 300;
    println!("{} {}", small as u8, [1, 2][1] as u64);
    println!("{}", match 5 { n => n } as i8);
}
