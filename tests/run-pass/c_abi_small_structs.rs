// Small structs that C passes in one register though their fields are apart.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Ints(i32, i32);
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Mixed(u8, i16);
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Padded(u64, u8);
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Halves(i32, f32);
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Bytes(u8, i8);
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Long(u32, u64);

macro_rules! swaps {
    ($($name:ident $ty:ident $change:expr;)*) => {$(
        #[inline(never)]
        extern "C" fn $name(value: $ty) -> $ty {
            let change: fn($ty) -> $ty = $change;
            change(value)
        }
    )*};
}
swaps! {
    ints Ints |v| Ints(v.1 - 1, v.0);
    mixed Mixed |v| Mixed(v.0 + 1, v.1 - 1);
    padded Padded |v| Padded(v.0 + v.1 as u64, v.1 + 1);
    halves Halves |v| Halves(v.0 + 1, v.1 * 2.0);
    bytes Bytes |v| Bytes(v.0 + 1, v.1 - 1);
    long Long |v| Long(v.0 + 1, v.1 + v.0 as u64);
}

#[inline(never)]
fn call<T, F: ?Sized + Fn(T) -> T>(f: &F, value: T) -> T {
    f(value)
}

#[inline(never)]
extern "C" fn many(a: Ints, b: Bytes, c: Padded, d: Mixed, e: Halves, f: Long) -> i64 {
    println!("{a:?} {b:?} {c:?} {d:?} {e:?} {f:?}");
    a.0 as i64 + b.1 as i64 + c.0 as i64 + d.1 as i64 + e.0 as i64 + f.1 as i64
}

fn main() {
    println!("{:?} {:?}", ints(Ints(20, -10)), call(&|v| ints(v), Ints(20, -10)));
    println!("{:?} {:?}", mixed(Mixed(7, -9)), call(&|v| mixed(v), Mixed(7, -9)));
    println!("{:?} {:?}", padded(Padded(1 << 40, 3)), call(&|v| padded(v), Padded(1 << 40, 3)));
    println!("{:?} {:?}", halves(Halves(-4, 1.5)), call(&|v| halves(v), Halves(-4, 1.5)));
    println!("{:?} {:?}", bytes(Bytes(200, -100)), call(&|v| bytes(v), Bytes(200, -100)));
    println!("{:?} {:?}", long(Long(5, 1 << 35)), call(&|v| long(v), Long(5, 1 << 35)));
    let pointer: extern "C" fn(Ints) -> Ints = ints;
    let object: Box<dyn Fn(Ints) -> Ints> = Box::new(|v| ints(v));
    println!("{:?} {:?}", pointer(Ints(1, 2)), object(Ints(3, 4)));
    let mut v = Ints(1, 1);
    for _ in 0..5 {
        v = ints(Ints(v.0 + v.1, v.0));
    }
    println!("{v:?}");
    println!(
        "{}",
        many(Ints(1, 2), Bytes(3, -4), Padded(5, 6), Mixed(7, -8), Halves(9, 0.5), Long(10, 11))
    );
}
