trait Interner {
    type Value;
}
trait Lift<J> {
    type Lifted;
    fn lift(self, target: J) -> Self::Lifted;
}
trait LiftInto<J: Interner>: Interner<Value: Lift<J, Lifted = J::Value>> {}
fn lift<I, J>(value: I::Value, target: J) -> J::Value
where
    I: LiftInto<J>,
    J: Interner,
{
    value.lift(target)
}
struct Source;
struct Target;
impl Interner for Source {
    type Value = u8;
}
impl Interner for Target {
    type Value = u16;
}
impl Lift<Target> for u8 {
    type Lifted = u16;
    fn lift(self, _: Target) -> u16 {
        u16::from(self)
    }
}
impl LiftInto<Target> for Source {}
fn main() {
    println!("{}", lift::<Source, Target>(42, Target));
}
