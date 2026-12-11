struct Value(u32);
trait Compare<Rhs = Self> {
    fn compare(&self, rhs: &Rhs) -> bool;
}
impl Compare for Value {
    fn compare(&self, rhs: &Self) -> bool {
        self.0 == rhs.0
    }
}
impl Compare<&Value> for Value {
    fn compare(&self, _: &&Value) -> bool {
        false
    }
}
trait Constant<const N: usize = 3> {
    fn number(&self) -> usize {
        N
    }
}
impl Constant for Value {}
impl Constant<7> for Value {}
fn main() {
    let a = Value(42);
    let b = Value(42);
    // Coerce &&Value to &Value after applying the default RHS=Self. Inferring
    // RHS from the argument instead selects the other valid implementation.
    assert!(<Value as Compare>::compare(&a, &&b));
    assert!(!<Value as Compare<_>>::compare(&a, &&b));
    assert!(!Compare::compare(&a, &&b));
    assert_eq!(<Value as Constant>::number(&a), 3);
    assert_eq!(<Value as Constant<7>>::number(&a), 7);
    println!("qualified defaults ok");
}
