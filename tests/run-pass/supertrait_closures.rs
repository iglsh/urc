// A closure's signature can come from a supertrait of the bound or of the expected `dyn` type.
trait Handler: Fn(Request) -> u32 {}
impl<T: Fn(Request) -> u32> Handler for T {}

struct Request(u32);
impl Request {
    fn id(&self) -> u32 {
        self.0
    }
}

trait Receive<T, E>: FnOnce(Result<T, E>) -> String {}
impl<T, E, F: FnOnce(Result<T, E>) -> String> Receive<T, E> for F {}

fn receive<T, E>(result: Result<T, E>, f: impl Receive<T, E>) -> String {
    f(result)
}

trait Produces: Fn(i32) -> Self::Out {
    type Out;
}
impl<T, F: Fn(i32) -> T> Produces for F {
    type Out = T;
}
fn produce<F: Produces>(f: F) -> F::Out {
    f(7)
}

fn main() {
    let handler: &dyn Handler = &|request| request.id() + 1;
    println!("{}", handler(Request(4)));
    let boxed: Box<dyn Handler> = Box::new(|request| request.id() * 2);
    println!("{}", boxed(Request(4)));
    println!("{}", receive(Ok::<u32, ()>(3), |r| r.unwrap().count_ones().to_string()));
    println!("{}", produce(|x| x.pow(2)));
    for sign in ["+", "-"] {
        let f = match sign {
            "+" => |a: i32, b: i32| a + b,
            _ => unsafe_sub as unsafe fn(i32, i32) -> i32,
        };
        println!("{}", unsafe { f(5, 3) });
        let g = match sign {
            "+" => |a: i32, b: i32| a + b,
            _ => unsafe_sub,
        };
        println!("{}", unsafe { g(5, 3) });
    }
}

unsafe fn unsafe_sub(a: i32, b: i32) -> i32 {
    a - b
}
