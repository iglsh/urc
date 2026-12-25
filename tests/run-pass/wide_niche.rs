use std::num::*;
#[inline(never)] fn id<T>(x:T)->T{std::hint::black_box(x)}
enum E { A, B(NonZeroU128), C }
fn name(e:&E)->String{ match e {E::A=>"a".into(),E::B(n)=>format!("b{n:x}"),E::C=>"c".into()} }
fn main(){
  for v in [0u128,1,1<<64,0xFFFF_FFFF_FFFF_FFFF_0000_0000_0000_0000,u128::MAX, 0xFFFF_FFFF_FFFF_FFFF] {
    let o=NonZeroU128::new(id(v)); println!("{v:x} {:?} {} {}",o,o.is_none(),matches!(o,Some(n) if n.get()==v));
    let s=NonZeroI128::new(id(v as i128)); println!("{:?}",s);
    if let Some(n)=o { println!("{}",name(&id(E::B(n)))); let oo=id(Some(Some(n))); println!("{:?} {}",oo, std::mem::size_of_val(&oo)); }
    println!("{}", id(v)==id(1<<64));
    match id(v) { 0 => println!("zero"), 0x1_0000_0000_0000_0000 => println!("2^64"), _ => println!("other") }
  }
  println!("{} {}",name(&id(E::A)),name(&id(E::C)));
  const X:Option<NonZeroU128>=NonZeroU128::new(1<<100); println!("{X:?} {}", std::mem::size_of::<E>());
  static S:Option<NonZeroU128>=NonZeroU128::new(1<<100); println!("{:?}", id(&S));
  let h:Option<Option<NonZeroU128>>=id(Some(None)); println!("{h:?}");
}
