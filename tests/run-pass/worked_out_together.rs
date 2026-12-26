// What selection, name lookup and formatting work out only together with something else.
use std::fmt::Debug;

// `{:w$.p$}` with counts behind references.
fn counts() {
    let (w, p) = (&8usize, &&2usize);
    println!("[{:w$.p$}] [{:>1$}] [{:.*}]", 1.0, w, p, 2.0f32);
    println!("[{0:1$}] [{1}]", 'x', w);
}

// The projection in the goal is known only after the impl is chosen.
trait Reader {
    type Offset;
}
struct Slice;
impl Reader for Slice {
    type Offset = usize;
}
trait Program<R, O> {
    fn run(self) -> O;
}
struct Increment<R, O>(R, O);
impl<R: Reader<Offset = O>, O: Copy + Debug> Program<R, O> for Increment<R, O> {
    fn run(self) -> O {
        self.1
    }
}
fn execute<R: Reader, P: Program<R, R::Offset>>(_: Option<R>, program: P) -> R::Offset {
    program.run()
}

// A bound without parameters doesn't hide what the impl says.
trait Number {
    type Of;
    fn get(&self) -> Self::Of;
}
struct One;
impl Number for One {
    type Of = u8;
    fn get(&self) -> u8 {
        1
    }
}
fn bounded() -> u8
where
    One: Number,
    String: Clone,
{
    One.get() + String::from("ab").clone().len() as u8
}

// A module in a function imports the macro it uses.
fn module_inside() -> u8 {
    mod inside {
        use std::thread_local;
        thread_local!(pub static X: u8 = 5);
        pub mod further {
            use super::super::later;
            later! { pub const Y: u8 = 6; }
        }
    }
    inside::X.with(|x| *x) + inside::further::Y
}

macro_rules! later {
    ($($t:tt)*) => { $($t)* };
}
use later;

// A trailing `;` after what is an expression.
#[allow(semicolon_in_expressions_from_macros)]
fn fails(b: u8) -> Result<(), u8> {
    macro_rules! fail {
        ($e:expr) => {
            return Err($e);
        };
    }
    match b {
        0 => Ok(()),
        _ => fail!(b),
    }
}

// The address a division's result goes to outlives the library call it takes.
#[inline(never)]
fn divide(p: &mut i128, q: &mut [u128], i: usize, f: &mut f64) {
    *p /= 7;
    q[i] %= 1_000_000_007;
    *f %= 2.5;
}

fn main() {
    counts();
    println!("{}", execute(None, Increment(Slice, 3usize)));
    println!("{}", bounded());
    println!("{}", module_inside());
    println!("{:?} {:?}", fails(0), fails(4));
    let (mut p, mut q, mut f) = (-(1i128 << 100), [u128::MAX; 3], 9.0);
    divide(&mut p, &mut q, 1, &mut f);
    println!("{p} {q:?} {f}");
}
