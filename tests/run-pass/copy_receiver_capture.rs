#[derive(Clone, Copy)]
struct State(u32);

impl State {
    fn value(self) -> u32 {
        self.0
    }
}

fn counter(state: &mut State) -> impl FnMut() -> u32 + use<'_> {
    move || {
        let n = (|| state.value())();
        state.0 += 1;
        n
    }
}

fn main() {
    let mut state = State(4);
    let mut next = counter(&mut state);
    assert_eq!(next(), 4);
    assert_eq!(next(), 5);
}
