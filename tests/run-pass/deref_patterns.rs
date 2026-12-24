#![feature(deref_patterns)]
#![allow(incomplete_features)]
use std::rc::Rc;
enum E { A(Rc<E>), B(Box<E>), N(u32), S(String) }
fn f(e: &E) -> u32 { match e { E::A(E::N(n)) => *n, E::A(E::B(E::N(n))) => n * 10, E::B(E::A(E::S(s))) => s.len() as u32, E::N(n) => n + 100, _ => 0 } }
fn main(){
  let mut v = vec![1, 2, 3];
  if let [first, rest @ ..] = &mut v { *first = 9; for r in rest { *r += *first; } } println!("{v:?}");
  if let [a, _, _] = v { println!("{a}"); }
  let w = vec![5u8]; match w { [] => println!("e"), [x] => println!("one {x}"), _ => println!("many") }
  println!("{} {} {} {} {}", f(&E::A(Rc::new(E::N(4)))), f(&E::A(Rc::new(E::B(Box::new(E::N(5)))))), f(&E::B(Box::new(E::A(Rc::new(E::S("abc".into())))))), f(&E::N(1)), f(&E::A(Rc::new(E::S(String::new())))));
  let s = String::from("hi"); match s { "yo" => println!("yo"), "hi" => println!("HI"), _ => println!("?") }
  let mut o = Some(vec![(1, 2)]); let c = || { if let Some([(a, b)]) = &mut o { *b += *a; } }; let mut c = c; c(); c(); println!("{o:?}");
}
