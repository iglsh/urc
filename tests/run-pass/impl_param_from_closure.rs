use std::fmt::Debug;
use std::marker::PhantomData;
trait Interner: Sized + Copy + Debug {
    type Term: Debug + Copy;
    type Alias: Debug;
    fn t(self) -> Self::Term;
}
#[derive(Clone, Copy, Debug)]
struct Tcx<'t>(&'t str);
#[derive(Clone, Copy, Debug)]
struct Term<'t>(&'t str);
#[derive(Debug, Clone, Copy)]
struct AliasTerm<I: Interner>(PhantomData<I>, u8);
impl<'t> Interner for Tcx<'t> {
    type Term = Term<'t>;
    type Alias = AliasTerm<Self>;
    fn t(self) -> Term<'t> {
        Term(self.0)
    }
}
trait Like: Sized {
    type Interner: Interner;
    fn cx(&self) -> Self::Interner;
}
struct Infcx<'t> {
    tcx: Tcx<'t>,
}
impl<'t> Like for Infcx<'t> {
    type Interner = Tcx<'t>;
    fn cx(&self) -> Tcx<'t> {
        self.tcx
    }
}
#[derive(Debug, PartialEq)]
enum W {
    Yes,
    No,
}
#[derive(Debug, Clone)]
struct Obl<'t, T> {
    t: T,
    x: Term<'t>,
}
trait Folder<I: Interner>: Sized {
    type Error;
    fn cx(&self) -> I;
    fn go(&mut self, i: AliasTerm<I>) -> Result<I::Term, Self::Error>;
}
struct N<'a, Infcx, I, F> {
    infcx: &'a Infcx,
    f: F,
    p: PhantomData<I>,
}
impl<'a, Infcx, I, F> N<'a, Infcx, I, F> {
    fn new<E>(infcx: &'a Infcx, f: F) -> Self
    where
        Infcx: Like<Interner = I>,
        I: Interner,
        F: FnMut(AliasTerm<I>) -> Result<(I::Term, W), E>,
    {
        N {
            infcx,
            f,
            p: PhantomData,
        }
    }
}
impl<'a, Infcx, I, F, E> Folder<I> for N<'a, Infcx, I, F>
where
    Infcx: Like<Interner = I>,
    I: Interner,
    F: FnMut(AliasTerm<I>) -> Result<(I::Term, W), E>,
    E: Debug,
{
    type Error = E;
    fn cx(&self) -> I {
        self.infcx.cx()
    }
    fn go(&mut self, i: AliasTerm<I>) -> Result<I::Term, Self::Error> {
        let (t, w) = (self.f)(i)?;
        if w == W::Yes {
            println!("yes")
        }
        Ok(t)
    }
}
trait Foldable<I: Interner>: Sized {
    fn try_fold_with<F: Folder<I>>(self, f: &mut F) -> Result<Self, F::Error>;
}
#[derive(Debug)]
struct P<I: Interner>(AliasTerm<I>, Option<I::Term>);
impl<I: Interner> Foldable<I> for P<I>
where
    I::Term: Debug,
{
    fn try_fold_with<F: Folder<I>>(self, f: &mut F) -> Result<Self, F::Error> {
        let t = f.go(self.0)?;
        let _ = f.cx();
        Ok(P(self.0, Some(t)))
    }
}
fn normalize<'t, T: Foldable<Tcx<'t>>>(at: &Infcx<'t>, value: T) -> Result<T, Obl<'t, u8>> {
    let mut stalled = vec![];
    let mut folder = N::new(at, |a| {
        let t = at.tcx.t();
        if a.1 > 3 {
            return Err(Obl { t: a.1, x: t });
        }
        stalled.push(a.1);
        Ok((t, if a.1 > 2 { W::Yes } else { W::No }))
    });
    let v = value.try_fold_with(&mut folder)?;
    println!("{stalled:?}");
    Ok(v)
}
fn main() {
    let i = Infcx { tcx: Tcx("hi") };
    for x in 1..5 {
        println!("{:?}", normalize(&i, P(AliasTerm(PhantomData, x), None)));
    }
}
