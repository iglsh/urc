// `stringify!` keeps how tokens stood next to each other and breaks long lines.
macro_rules! text { ($($t:tt)*) => { stringify!($($t)*) }; }
macro_rules! expr { ($e:expr) => { stringify!($e) }; }
macro_rules! ty { ($t:ty) => { stringify!($t) }; }
macro_rules! pair { ($a:ident $b:ident $l:lifetime $c:literal) => { stringify!($a$b $a.$b<$l, $c>$a) }; }
macro_rules! vis { ($v:vis $i:ident) => { stringify!($v struct $i;) }; }
macro_rules! rest { ($a:ident, $($b:ident),* ; $($t:tt)*) => { stringify!(fn f($(x.$b),*) -> $a { $($t)* }) }; }

fn main() {
    println!("{}", stringify!(a+b));
    println!("{}", stringify!(a + b));
    println!("{}", stringify!(a :: b < c > ( d , e ) [ f ] { g }));
    println!("{}", stringify!(a::b<c>(d,e)[f]{g}));
    println!("{}", stringify!(#[attr] # [ attr ] #![x] struct S { a : u8 , } struct T;));
    println!("{}", stringify!(println ! ( "x" ) if ! x let ( a , b ) fn ( x ) Self ( 1 ) pub ( crate )));
    println!("{}", stringify!(x . y . 0 .. 1 ..= 2 1. 0 'a 'b: 'static r#type r"raw" b'x' c"x" 1u8));
    println!("{}", stringify!({} { } {a} { a } {a } ( ) (  a  ) [ ]));
    println!("{}", stringify!(& mut x, &mut x, * x, - 1, a = b, a == b ; a => b));
    println!("{}", text!(a+b c + d $ x));
    println!("{} {} {}", expr!(1+2), expr!(a.b(c , d) [ 0 ]), ty!(Vec<Vec<u8>>));
    println!("{}", pair!(x y 'a 3));
    println!("{} | {}", vis!(pub(crate) X), vis!(pub X));
    println!("{}", rest!(a, b, c; let x = 1; x+1));
    println!("{}", stringify!(
        fn long_function_name(first: usize, second: usize, third: usize) -> usize { first + second + third }
    ));
    println!("{}", stringify!(
        some_function(first_argument, second_argument, another_function(third_argument, fourth_argument), fifth_argument)
    ));
    println!("{}", stringify!(
        struct Point { x: f64, y: f64 } impl Point { fn new(x: f64, y: f64) -> Self { Self { x, y } } fn len(&self) -> f64 { (self.x * self.x + self.y * self.y).sqrt() } }
    ));
    println!("{}", stringify!(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb "ccccccccccccccccccccccccccc cccccccccccccccccccc ccccccccccccccccccccccccccccccccccccccccc" d));
    println!("{}", stringify!(
        /// A comment.
        struct A { /// Another.
            b: u8,
            /** Block. */ c: u8, /// Last.
        }
    ));
    println!("{}", stringify!(match x { Some(value) if value > 10 => { call(value); other(value) } None => return Err("a long message here".into()), }));
}
