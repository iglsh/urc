#[repr(u128)]
#[derive(Clone, Copy, PartialEq, Debug)]
enum A { X = 1, Y = 1 << 100, Z = u128::MAX }
#[repr(i128)]
#[allow(dead_code)]
enum B { P(String) = -1, Q(Box<u8>) = i128::MIN, R = 5 }
fn main() {
    for a in [A::X, A::Y, A::Z] { println!("{:?} {} {}", a, a as u128, a == A::Y); }
    println!("{}", std::mem::size_of::<B>());
    for b in [B::P("a".into()), B::Q(Box::new(3)), B::R] {
        match b { B::P(s) => println!("{s}"), B::Q(q) => println!("{q}"), B::R => println!("R") }
    }
    drop(vec![B::P("a".into()), B::Q(Box::new(3)), B::R]);
    println!("{:?}", std::mem::discriminant(&A::X) == std::mem::discriminant(&A::Y));
}
