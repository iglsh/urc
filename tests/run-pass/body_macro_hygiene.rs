#![feature(decl_macro, try_blocks, yeet_expr)]
fn run(cx: &mut Vec<String>, mode: &str) -> u32 {
    let mut n = 0;
    for item in ["a", "", "bb", "ccc"] {
        let span = item.len();
        macro malformed() {{
            cx.push(format!("{mode} {span}"));
            continue;
        }}
        macro or_malformed($($code:tt)*) {{ let Some(ret) = (try { $($code)* }) else { malformed!() }; ret }}
        let first: char = or_malformed!(item.chars().next()?);
        let second = or_malformed!({
            let x = item.chars().nth(1)?;
            x as u32
        });
        n += first as u32 + second;
    }
    n
}
fn y(k: u8) -> Result<u32, String> {
    if k == 0 {
        do yeet "zero"
    }
    let r: Result<u32, u8> = try {
        if k == 1 {
            do yeet 7u8
        }
        5
    };
    println!("{r:?}");
    Ok(k as u32)
}
fn o(k: u8) -> Option<u32> {
    if k == 0 {
        do yeet
    }
    Some(1)
}
struct E2(std::num::ParseIntError);
fn tb(s: &str) {
    let r = try {
        let a = s.parse::<i32>()?;
        let b = "4".parse::<i32>()?;
        a + b
    };
    println!("{:?}", r.map_err(E2).map_err(|e| e.0.to_string()));
    let _ = try {
        s.parse::<u8>()?;
    };
}
fn main() {
    let mut v = vec![];
    println!("{}", run(&mut v, "m"));
    println!("{v:?}");
    println!("{:?} {:?} {:?}", y(0), y(1), y(2));
    println!("{:?} {:?}", o(0), o(1));
    tb("3");
    tb("x");
}
