#![allow(dead_code)]
use std::collections::HashMap;
use std::io::BufRead;

fn iterators(v: Vec<u32>, names: Vec<String>, m: HashMap<u32, u32>, s: String) {
    for _ in v.iter().next() {} //~ iter_next_loop for_loops_over_fallibles
    for _ in v.iter() {} //~ explicit_iter_loop
    for (k, _) in &m { println!("{k}"); } //~ for_kv_map
    let mut i = 0;
    for x in &v { //~ explicit_counter_loop
        println!("{i} {x}");
        i += 1;
    }
    let mut copy = vec![0; 10];
    for i in 0..10 { //~ manual_memcpy
        copy[i] = v[i];
    }
    let mut left = v.iter();
    while let Some(x) = left.next() { println!("{x}"); } //~ while_let_on_iterator
    while true { break; } //~ while_true
    let _ = v.iter().filter(|x| **x > 1).next(); //~ filter_next
    let _ = v.iter().skip_while(|x| **x > 1).next(); //~ skip_while_next
    let _ = v.iter().filter_map(|x| Some(x)).count(); //~ unnecessary_filter_map
    let _ = m.iter().map(|(k, _)| *k).max(); //~ iter_kv_map
    let _ = v.iter().zip(0..v.len()); //~ range_zip_with_len
    let _ = v[2..].iter().next(); //~ iter_next_slice
    let _ = s.chars().nth(0); //~ iter_nth_zero
    let _ = v.iter().rev().next(); //~ manual_next_back
    let _ = v.iter().map(|x| x == &1).all(|x| x); //~ map_all_any_identity
    let _ = v.iter().fold(0, |a, x| a + x); //~ unnecessary_fold
    let _ = names.iter().cloned().count(); //~ redundant_iter_cloned
    let _ = names.iter().cloned().last(); //~ iter_overeager_cloned double_ended_iterator_last
    let _ = vec![Some(1)].into_iter().filter_map(|x| x); //~ filter_map_identity
    let _ = vec![vec![1]].into_iter().flat_map(|x| x); //~ flat_map_identity
    let _ = v.iter().map(|x| x + 1).filter_map(|x| (x > 1).then(|| x + 1)); //~ filter_map_bool_then
    let _ = (0..).filter(|x| x % 2 == 0).all(|x| x < 9);
    let _ = (&v).into_iter(); //~ into_iter_on_ref
    for x in v.into_iter() { println!("{x}"); } //~ explicit_into_iter_loop
    for (i, _) in s.chars().enumerate() { let _ = &s[i..]; } //~ char_indices_as_byte_indices
    let _ = std::io::stdin().lock().lines().filter_map(Result::ok).count(); //~ lines_filter_map_ok
}

fn sorted(mut v: Vec<(u32, u32)>, mut rest: Vec<u32>) -> Vec<u32> {
    v.sort_by(|a, b| a.1.cmp(&b.1)); //~ unnecessary_sort_by
    v.sort_by(|a, b| a.1.cmp(&b.0));
    rest.drain(..).map(|x| x + 1).collect() //~ iter_with_drain
}

fn fine(v: &[u32], m: &HashMap<u32, u32>) {
    for x in v {
        println!("{x}");
    }
    for (k, v) in m {
        println!("{k} {v}");
    }
    let mut i = 0;
    for x in v {
        if *x > 1 {
            i += 1;
        }
    }
    println!("{i}");
    let _ = v.iter().find(|x| **x > 1);
    let _ = v.iter().nth(1);
    let _ = v.iter().filter_map(|x| x.checked_add(1)).count();
    let _ = v.iter().fold(1, |a, x| a * 2 + x);
    let mut left = v.iter();
    while let Some(x) = left.next() {
        println!("{x} {:?}", left.next());
    }
}

fn main() {}
