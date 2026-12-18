trait Delegate {
    type Interner;
}
struct Ctx<D>(D);
struct Goal<I>(I);
trait GoalKind<D: Delegate, I = <D as Delegate>::Interner> {
    fn check(ctx: &Ctx<D>, goal: Goal<I>) -> Goal<I>;
    fn forward(ctx: &Ctx<D>, goal: Goal<I>) -> Goal<I>;
}
impl<D: Delegate<Interner = I>, I> GoalKind<D> for Option<I> {
    fn check(_: &Ctx<D>, goal: Goal<I>) -> Goal<I> {
        goal
    }
    fn forward(ctx: &Ctx<D>, goal: Goal<I>) -> Goal<I> {
        Self::check(ctx, goal)
    }
}
struct Demo;
impl Delegate for Demo {
    type Interner = i32;
}
fn main() {
    println!(
        "{}",
        <Option<i32> as GoalKind<Demo>>::forward(&Ctx(Demo), Goal(123)).0
    );
}
