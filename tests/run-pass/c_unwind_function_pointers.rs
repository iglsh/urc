trait Callback {
    const KIND: u8;
    fn invoke(self, value: u32) -> u32;
}

impl Callback for extern "C" fn(u32) -> u32 {
    const KIND: u8 = 1;

    fn invoke(self, value: u32) -> u32 {
        self(value)
    }
}

impl Callback for extern "C-unwind" fn(u32) -> u32 {
    const KIND: u8 = 2;

    fn invoke(self, value: u32) -> u32 {
        self(value)
    }
}

fn run<F: Callback>(callback: F) -> (u8, u32) {
    (F::KIND, callback.invoke(40))
}

extern "C" fn add_one(value: u32) -> u32 {
    value + 1
}

extern "C-unwind" fn add_two(value: u32) -> u32 {
    value + 2
}

extern "system-unwind" fn add_three(value: u32) -> u32 {
    value + 3
}

fn main() {
    assert_eq!(run(add_one as extern "C" fn(u32) -> u32), (1, 41));
    assert_eq!(run(add_two as extern "C-unwind" fn(u32) -> u32), (2, 42));
    let system_callback: extern "system-unwind" fn(u32) -> u32 = add_three;
    assert_eq!(system_callback(40), 43);
}
