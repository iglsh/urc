#![allow(dead_code)]

fn answer() -> u8 {
    42
}

fn comparisons(x: u32, y: i32, s: &str, v: &[u8], flag: bool, f: f64) {
    if flag == true {} //~ bool_comparison
    if x == x {} //~ eq_op
    if x & 2 == 1 {} //~ bad_bit_mask
    if x | 1 > 3 {} //~ ineffective_bit_mask
    if x & 0x1F == 0 {} //~ verbose_bit_mask
    if y < 5 && y > 10 {} //~ impossible_comparisons
    if y < 5 && y < 10 {} //~ redundant_comparisons
    if y == 1 || y > 1 {} //~ double_comparisons
    if y >= 2 + 1 {} //~ int_plus_one
    if v.len() == 0 {} //~ len_zero
    if s == "" {} //~ comparison_to_empty
    if x % 4 == 0 {} //~ manual_is_multiple_of
    if x % 1 == 0 {} //~ modulo_one manual_is_multiple_of
    if x >= 0 {} //~ unused_comparisons
    if f == f64::NAN {} //~ invalid_nan_comparisons
    if f == f64::INFINITY || f == f64::NEG_INFINITY {} //~ manual_is_infinite
    if f != f64::INFINITY && f != f64::NEG_INFINITY {} //~ manual_is_finite
    if &x == &4 {} //~ op_ref
    if s.to_string() == "a" {} //~ cmp_owned
    if s.chars().last() == Some('a') {} //~ chars_last_cmp
    if let Some(5) = v.first().copied() {} //~ equatable_if_let
    if x == 0 { answer(); } else if x == 0 {} //~ ifs_same_cond else_if_without_else
    // The same with something else in it.
    if flag {}
    if x == x + 1 {}
    if x & 3 == 1 {}
    if y > 5 && y < 10 {}
    if y == 1 || y > 2 {}
    if v.len() == 1 {}
    if s == "b" {}
    if y % 4 == 0 {}
    if y >= 0 {}
    if f == 1.0 {}
    if f.is_nan() {}
    if x == 0 { answer(); } else if x == 1 { units(); } else { println!(); }
}

fn units() {
    if { println!() } == {} {} //~ unit_cmp
}

fn branches(x: u32, y: u32, flag: bool, o: Option<u32>) -> u32 {
    //~v collapsible_if
    if flag {
        if x == 1 {
            answer();
        }
    }
    //~vvv collapsible_else_if
    if flag {
        answer();
    } else {
        if x == 1 {
            answer();
        }
    }
    //~v if_same_then_else
    if flag {
        answer();
    } else {
        answer();
    }
    if !flag { //~ if_not_else
        answer();
    } else {
        units();
    }
    if flag {
        answer();
    } else if x == 2 { //~ else_if_without_else
        units();
    }
    if flag { answer(); } else {} //~ needless_else
    let _ = if flag { true } else { false }; //~ needless_bool
    let _ = if flag { 1 } else { 0 }; //~ bool_to_int_with_if
    let _ = if flag { Some(answer()) } else { None }; //~ if_then_some_else_none
    let _ = if x > y { x - y } else { y - x }; //~ manual_abs_diff
    let _ = if x < 2 { 2 } else if x > 5 { 5 } else { x }; //~ manual_clamp
    let _ = x.max(9).min(3); //~ min_max
    let mut left = x;
    if left > 0 { left -= 1; } //~ implicit_saturating_sub
    let mut on = false;
    if flag { on = true; } else { on = false; } //~ needless_bool_assign
    let _ = (left, on);
    if o.is_some() { let _ = o.unwrap(); } //~ unnecessary_unwrap
    if o.is_none() { let _ = o.unwrap(); } //~ panicking_unwrap
    let _ = if let Some(o) = o { o + 1 } else { 5 }; //~ option_if_let_else
    // Something else happens, or a comment says why.
    if flag {
        // Only the first.
        if x == 1 {
            answer();
        }
    }
    if flag {
        if x == 1 {
            answer();
        }
        units();
    }
    if flag { answer(); } else { units(); }
    let _ = if flag { 2 } else { 0 };
    let _ = if flag { false } else { x == 1 };
    if o.is_some() { let _ = Some(1).unwrap(); }
    0
}

fn arithmetic(x: i32, u: u32, f: f32) {
    let _ = x * 1; //~ identity_op
    let _ = x * -1; //~ neg_multiply
    let _ = 1 << 2 + u; //~ precedence
    let _ = u & 1 << 2 | 4; //~ precedence_bits
    let _ = 7 / x; //~ integer_division
    let _ = f + 1.0; //~ float_arithmetic
    let _ = (u + (4 - 1)) / 4; //~ manual_div_ceil integer_division
    let _ = u.checked_add(1).unwrap_or(u32::MAX); //~ manual_saturating_arithmetic
    if u + 1 < u {} //~ panicking_overflow_checks
    let _ = --x; //~ double_negations
    let _: u8 = 255 + 1; //~ arithmetic_overflow
    let _: u8 = 256; //~ overflowing_literals
    let _ = 1 / 0; //~ unconditional_panic integer_division
    let _ = x + 1;
    let _ = u.checked_add(1).unwrap_or(7);
    let _ = u << 2;
    let _: u8 = 255;
}

fn main() {}
