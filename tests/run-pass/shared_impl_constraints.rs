#![feature(specialization)]
#![allow(incomplete_features)]
trait Absorb<A, B> {
    fn absorb(&mut self, value: B);
}
struct State<T> {
    value: T,
    count: u32,
}
impl<T, U> Absorb<T, U> for State<T> {
    default fn absorb(&mut self, _value: U) {
        self.count += 1;
    }
}
impl<T> Absorb<T, Option<T>> for State<T> {
    fn absorb(&mut self, value: Option<T>) {
        if let Some(value) = value {
            self.value = value;
        }
        self.count += 10;
    }
}
fn apply<T>(state: &mut State<T>, value: Option<T>) {
    state.absorb(value);
}
fn main() {
    let mut state = State {
        value: 1u32,
        count: 0,
    };
    apply(&mut state, Some(42));
    println!("{} {}", state.value, state.count);
    <State<u32> as Absorb<u32, u8>>::absorb(&mut state, 0u8);
    println!("{} {}", state.value, state.count);
}
