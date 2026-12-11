unsafe extern "C" {
    fn printf(fmt: *const u8, ...) -> i32;
}

trait Base {
    fn base(&self) -> u64;
}
trait Counter: Base {
    fn add(&mut self, delta: u64);
    fn value(&self) -> u64;
    fn twice(&self) -> u64 {
        self.value() * 2
    }
    fn only_sized(&self) -> u64
    where
        Self: Sized,
    {
        999
    }
    fn generic<T>(&self, value: T) -> T
    where
        Self: Sized,
    {
        value
    }
}
struct A(u64);
struct B(u64);
impl Base for A {
    fn base(&self) -> u64 {
        10
    }
}
impl Base for B {
    fn base(&self) -> u64 {
        20
    }
}
impl Counter for A {
    fn add(&mut self, delta: u64) {
        self.0 += delta;
    }
    fn value(&self) -> u64 {
        self.0
    }
}
impl Counter for B {
    fn add(&mut self, delta: u64) {
        self.0 += delta * 2;
    }
    fn value(&self) -> u64 {
        self.0 + 1
    }
}
fn run(counter: &mut dyn Counter) {
    counter.add(3);
    unsafe {
        printf(
            "%lu %lu %lu\n\0" as *const str as *const u8,
            counter.base(),
            counter.value(),
            counter.twice(),
        );
    }
}
fn main() {
    let mut a = A(5);
    let mut b = B(5);
    run(&mut a);
    run(&mut b);
}
