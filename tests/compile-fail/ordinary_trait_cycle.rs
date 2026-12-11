trait Recur {}
impl<T: Recur> Recur for T {}
fn require<T: Recur>(_: T) {}
fn invalid() {
    require(42_u32);
}
