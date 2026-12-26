// A borrow of part of a constant points into the whole.
#![allow(warnings)]
mod prom {
    const K: [u64; 4] = [1, 2, 3, 4];
    struct P {
        a: u32,
        b: u32,
    }
    const Q: P = P { a: 5, b: 6 };
    pub fn main() {
        let p: *const u64 = &K[0];
        println!("{} {}", unsafe { *p }, unsafe { *p.add(1) });
        let r: *const u64 = &K[2];
        println!("{} {}", unsafe { *r }, unsafe { *r.add(1) });
        let i = std::env::args().count();
        let s: *const u64 = &K[i];
        println!("{} {}", unsafe { *s }, unsafe { *s.add(1) });
        let q: *const u32 = &Q.a;
        println!("{} {}", unsafe { *q }, unsafe { *q.add(1) });
        println!("{}", Q.b);
    }
}
mod prom2 {
    struct In {
        x: u8,
        y: [u16; 3],
    }
    struct P {
        a: u32,
        i: In,
        t: (u8, u64),
    }
    const Q: P = P {
        a: 5,
        i: In { x: 1, y: [7, 8, 9] },
        t: (3, 4),
    };
    const N: [[u32; 2]; 2] = [[1, 2], [3, 4]];
    const E: [u64; 0] = [];
    fn sl() -> &'static [u16] {
        &Q.i.y
    }
    pub fn main() {
        let y: &'static u16 = &Q.i.y[1];
        println!("{} {}", y, unsafe { *(y as *const u16).add(1) });
        let n: *const u32 = &N[1][0];
        println!("{:?}", unsafe { std::slice::from_raw_parts(n.sub(2), 4) });
        let r: &'static [u32; 2] = &N[1];
        println!("{:?} {:?}", r, sl());
        println!("{} {} {} {}", &Q.t.1, &Q.a, Q.i.x, E.len());
        let z: &'static dyn std::fmt::Debug = &N[1];
        println!("{z:?}");
    }
}
fn main() {
    prom::main();
    prom2::main();
}
