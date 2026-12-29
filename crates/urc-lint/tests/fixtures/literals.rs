#![allow(dead_code)]

fn main() {
    let _ = 0xABu8; //~ unseparated_literal_suffix
    let _ = 1_u8; //~ separated_literal_suffix
    let _ = 0xaBc; //~ mixed_case_hex_literals
    let _ = 1_23_456; //~ inconsistent_digit_grouping
    let _ = 0x01_234_5678; //~ unusual_byte_groupings
    let _ = 61864918973511; //~ unreadable_literal
    let _ = 2_32; //~ mistyped_literal_suffixes
    let _ = 65_535; //~ decimal_literal_representation
    let _ = 'a' as u8; //~ char_lit_as_u8 as_conversions
    for _ in (1)..2 {} //~ needless_parens_on_range_literals
    let _ = 123_456;
    let _ = 0xABC;
    let _ = 0b1001_0000;
    let _ = 12;
    let _ = b'a';
    for _ in 1..2 {}
}
