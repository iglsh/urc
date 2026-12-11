use std::rc::Rc;
struct BadA {
    next: Option<Box<BadB>>,
    not_send: Rc<u32>,
}
struct BadB {
    back: Option<Box<BadA>>,
}
fn require_send<T: Send>(_: T) {}
fn bad_a(value: BadA) {
    require_send(value);
}
fn bad_b(value: BadB) {
    require_send(value);
}

// Proofs of Mid/Leaf depend transitively on Root passing. Closing an inner
// cycle must not promote them to unconditional Send answers before checking Rc.
struct Root {
    mid: Option<Box<Mid>>,
    local: Rc<()>,
}
struct Mid {
    leaf: Option<Box<Leaf>>,
}
struct Leaf {
    root: Option<Box<Root>>,
    mid: Option<Box<Mid>>,
}
fn bad_mid(value: Mid) {
    require_send(value);
}
fn bad_leaf(value: Leaf) {
    require_send(value);
}
