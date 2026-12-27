//! What a closure borrows, and what it only passes on.
#![allow(dead_code)]
mod one {
    pub struct Sc<'a> {
        kids: Vec<Option<&'a mut Sc<'a>>>,
        k: i32,
    }
    pub struct P<'a> {
        cur: &'a mut Sc<'a>,
        kids: Vec<Option<&'a mut Sc<'a>>>,
    }
    impl<'a> P<'a> {
        fn f1(&mut self, i: Option<usize>) -> Option<&'a mut Sc<'a>> {
            i.and_then(|i| self.kids[i].take())
        }
        fn f2(&mut self, i: Option<usize>) -> Option<&'a mut Sc<'a>> {
            i.and_then(|i| self.kids[i].take_if(|s| s.k == 1))
        }
        fn f3(&mut self, i: usize) -> Option<&'a mut Sc<'a>> {
            self.kids[i].take_if(|s| s.k == 1)
        }
    }
    pub struct Q<'d> {
        pool: &'d Vec<i32>,
        runs: Vec<usize>,
    }
    fn first<'d>(i: usize, p: &'d Vec<i32>) -> Option<&'d i32> {
        p.get(i)
    }
    impl<'d> Q<'d> {
        fn g1(&self) -> Option<&'d i32> {
            None.or_else(|| self.runs.iter().find_map(|&r| first(r, self.pool)))
        }
        fn g2(&self) -> Option<&'d i32> {
            None.or_else(|| first(1, self.pool))
        }
        fn g3(&self) -> Option<&'d i32> {
            self.runs.iter().find_map(|&r| first(r, self.pool))
        }
    }
    pub struct R<'e> {
        e: &'e i32,
        i: i32,
    }
    pub struct S<'a> {
        e: &'a i32,
        i: i32,
        t: [&'a mut Vec<i32>; 2],
    }
    impl S<'_> {
        fn h1(&mut self) -> Option<R<'_>> {
            true.then(|| R {
                e: self.e,
                i: self.i,
            })
        }
        fn h2(&mut self) -> Option<R<'_>> {
            true.then(|| R {
                e: self.e,
                i: self.t.each_mut().map(|t| t.pop().unwrap())[0],
            })
        }
    }
}
mod two {
    pub struct Q<'d> {
        pool: &'d [i32],
        runs: Vec<usize>,
    }
    fn first(i: usize, p: &[i32]) -> Option<&i32> {
        p.get(i)
    }
    impl<'d> Q<'d> {
        fn g1(&self) -> Option<&'d i32> {
            first(0, self.pool).or_else(|| self.runs.iter().find_map(|&r| first(r, self.pool)))
        }
        fn g2(&self) -> Option<&'d i32> {
            first(0, self.pool).or_else(|| first(1, self.pool))
        }
    }
    pub struct R<'e> {
        b: *const i32,
        e: &'e [i32; 2],
        i: i32,
    }
    pub struct S<'a> {
        b: &'a [i32],
        e: &'a [i32; 2],
        i: i32,
        t: [&'a mut [i32]; 2],
        v: &'a mut Vec<i32>,
    }
    impl S<'_> {
        fn h1(&mut self) -> Option<R<'_>> {
            true.then(|| R {
                b: self.b.as_ptr(),
                e: self.e,
                i: self.i,
            })
        }
        fn h2(&mut self) -> Option<R<'_>> {
            true.then(|| R {
                b: self.v.as_ptr(),
                e: self.e,
                i: self.t.each_mut().map(|t| t[0])[0],
            })
        }
    }
    pub struct Sc<'a> {
        kids: Vec<Option<&'a mut Sc<'a>>>,
        k: i32,
        next: u32,
    }
    pub struct P<'a> {
        cur: &'a mut Sc<'a>,
        kids: Vec<Option<&'a mut Sc<'a>>>,
    }
    impl<'a> P<'a> {
        fn at(&self) -> Option<usize> {
            None
        }
        fn f1(&mut self) {
            let f = self.at().and_then(|i| {
                self.cur.next = 1;
                self.cur.kids[i].take_if(|s| s.k == 1)
            });
            let Some(s) = f else { panic!() };
            s.k = 1;
            self.go(s);
        }
        fn go(&mut self, _s: &'a mut Sc<'a>) {}
    }
}
fn main() {}
