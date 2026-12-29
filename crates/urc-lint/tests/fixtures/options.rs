#![allow(dead_code)]

fn options(o: Option<u32>, s: Option<String>, r: Result<u32, u32>) -> Option<u32> {
    let _ = o.and_then(|x| Some(x + 1)); //~ bind_instead_of_map
    let _ = o.map(|x| x + 1).unwrap_or(0); //~ map_unwrap_or
    let _ = o.map_or(None, |x| x.checked_add(1)); //~ option_map_or_none
    let _ = s.as_ref().map(String::as_str); //~ option_as_ref_deref
    let _ = s.as_ref().map_or(false, |s| s == "a"); //~ unnecessary_map_or
    let _ = r.ok().expect("a number"); //~ ok_expect expect_used
    let _ = r.map_or(None, Some); //~ result_map_or_into_option
    let _ = Some(1).or(o).unwrap(); //~ unwrap_used
    let _ = o.or(Some(1)).unwrap(); //~ or_then_unwrap unwrap_used
    let _ = o.or_else(|| None).unwrap_or_else(|| 7);
    let _ = o.unwrap_or_else(u32::default); //~ unwrap_or_default
    let _ = o.expect(&format!("no {}", 1)); //~ expect_fun_call expect_used
    let _ = r.map_or_else(|_| 0, |x| x); //~ unnecessary_result_map_or_else
    let _ = o.zip(None::<u32>); //~ option_zip_none
    let _ = match r { Ok(x) => Some(x), Err(_) => None }; //~ manual_ok_err
    let _ = match o { Some(x) => Some(x), None => None }; //~ needless_match
    if let Some(x) = r.ok() { println!("{x}"); } //~ match_result_ok
    if let Some(_) = o {} //~ redundant_pattern_matching
    if let None = o { return None; } //~ redundant_pattern_matching
    let x = if let Some(x) = o { x } else { return None }; //~ question_mark
    let y = match o { Some(y) => y, None => panic!() }; //~ manual_let_else
    Some(x + y)
}

fn calls(o: Option<u32>, r: Result<u32, u32>) {
    fn show(x: u32) {
        println!("{x}");
    }
    o.map(show); //~ option_map_unit_fn
    r.map(show); //~ result_map_unit_fn unused_must_use
    let _ = o.map(|x| show(x)); //~ redundant_closure
    vec![1].iter().map(|x| println!("{x}")); //~ unused_must_use
}

fn wrapped(o: Option<u32>) -> Option<u32> {
    Some(o?) //~ needless_question_mark
}

fn returned(r: Result<(), u32>) -> Result<(), u32> {
    if r.is_err() {
        return Err(3u32)?; //~ needless_return_with_question_mark
    }
    Ok(())
}

fn fine(o: Option<u32>, r: Result<u32, String>) -> Option<u32> {
    let _ = o.map(|x| x + 1);
    let _ = o.and_then(|x| x.checked_add(1));
    let _ = o.or(Some(1));
    let _ = match r { Ok(x) => Some(x), Err(e) => { println!("{e}"); None } };
    let _ = match o { Some(x) => Some(x + 1), None => None };
    if let Some(1) = o {}
    o.zip(Some(2)).map(|(a, _)| a)
}

fn main() {}

fn shown<'a>(lock: impl Fn() -> std::sync::MutexGuard<'a, Option<u32>>) -> Option<u32> {
    lock().take()
}
