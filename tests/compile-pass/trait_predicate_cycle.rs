trait Make<T> {
    type Visitor;
    fn make(&self, value: T) -> Self::Visitor;
}
trait Visit<Out> { fn finish(self) -> Out; }
trait Output<T, Out>
where
    Self: Make<T>,
    Self::Visitor: Visit<Out>,
{
    fn visit(&self, value: T) -> Out { self.make(value).finish() }
}
fn forward<M>(value: &M) -> u64
where
    M: Output<u32, u64>,
    M::Visitor: Visit<u64>,
{
    value.make(1).finish()
}
fn main() {}
