// What a closure is called with is there for the call only, and one for an `FnOnce` is called
// once.
fn with<F: FnOnce(&u32)>(f: F) {
    f(&1)
}

fn with_object(f: &mut dyn FnMut(&u32)) {
    f(&1)
}

fn with_box(mut f: Box<dyn FnMut(&u32) + '_>) {
    f(&1)
}

fn with_long<'a>(v: &'a [u32], mut f: impl FnMut(&'a u32)) {
    v.iter().for_each(|x| f(x))
}

fn once<F: FnOnce()>(f: F) -> F {
    f
}

fn kept() {
    let mut all = Vec::new();
    with(|x| all.push(x)); //~ E0521
    let mut last = None;
    with_object(&mut |x| last = Some(x)); //~ E0521
    let mut boxed = None;
    with_box(Box::new(|x| boxed = Some(x))); //~ E0521
    let mut named = None;
    let mut f = |x: &u32| {
        named = Some(x); //~ E0521
    };
    f(&2);
    println!("{:?}{:?}{:?}{:?}", all, last, boxed, named);
}

fn called_twice() {
    let text = String::from("a");
    let print = once(move || println!("{text}"));
    print();
    print(); //~ E0382
}

fn fine() {
    let v = vec![1, 2, 3];
    let mut all = Vec::new();
    with_long(&v, |x| all.push(x));
    let mut sum = 0;
    with(|x| sum += x);
    with_object(&mut |x| sum += x);
    with_box(Box::new(|x| sum += *x));
    let key = 1;
    let mut same = None;
    with(|x| {
        if *x == key {
            same = Some(&key)
        }
    });
    println!("{all:?}{sum}{same:?}");
}

fn scoped() {
    let mut text = String::from("a");
    let mut found = Vec::new();
    std::thread::scope(|scope| {
        let handle = scope.spawn(|| text.len());
        found.push(handle.join().unwrap());
        scope.spawn(|| scope.spawn(|| println!("{text}")));
    });
    text.push('b');
}

fn main() {
    scoped();
    kept();
    called_twice();
    fine();
}
