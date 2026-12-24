// edition: 2024
use std::ops::Deref;
#[derive(Clone,Copy,Debug)] struct Cx<'t>{ t:&'t str, n:usize }
trait HasT<'t>{ fn t(&self)->&'t str; }
impl<'t> HasT<'t> for Cx<'t>{ fn t(&self)->&'t str{ self.t } }
#[derive(Clone,Copy,Debug)] struct Inner<'a>(&'a Fields);
#[derive(Debug)] struct Fields{ fields: Offs, size: usize }
#[derive(Debug)] struct Offs(Vec<usize>);
impl Offs{ fn count(&self)->usize{self.0.len()} fn offset(&self,i:usize)->usize{self.0[i]} }
impl<'a> Deref for Inner<'a>{ type Target=Fields; fn deref(&self)->&Fields{ self.0 } }
#[derive(Clone,Copy,Debug)] struct Lay<'a>{ ty:&'a str, layout: Inner<'a> }
impl<'a> Deref for Lay<'a>{ type Target=Fields; fn deref(&self)->&Fields{ &self.layout } }
impl<'a> Lay<'a>{ fn field<'t:'a,C>(self,cx:&C,i:usize)->Lay<'a> where C:HasT<'t>{ let _=i; Lay{ty:cx.t(),layout:self.layout} } fn is_zst(&self)->bool{ self.size==0 } }
fn non_zst<'t,'a>(cx:&'a Cx<'t>, layout:&'a Lay<'t>)->impl Iterator<Item=(usize,Lay<'t>)>{
  (0..layout.layout.fields.count()).filter_map(|i|{ let field=layout.field(cx,i); let z=field.is_zst(); (!z).then(|| (layout.fields.offset(i),field)) })
}
fn clobber(n:usize)->usize{ let a=[n;64]; a.iter().sum() }
fn skip<'t>(cx:&Cx<'t>, l:&Lay<'t>)->usize{ let mut f=non_zst(cx,l); let k=clobber(3); let Some(a)=f.next() else{ return 0 }; println!("{:?} {k}",a.1.ty); clobber(9)+f.map(|x|x.0+x.1.ty.len()).sum::<usize>() }
fn only_cx<'a>(cx:&'a Cx<'a>)->impl Fn(usize)->usize+'a{ |i| take(cx)+i }
fn take(c:&Cx)->usize{c.n}
fn gen_take<C:std::fmt::Debug>(c:&C)->String{format!("{c:?}")}
fn only_gen<'a>(cx:&'a Cx<'a>)->impl Fn(usize)->String+'a{ |i| gen_take(cx)+&i.to_string() }
fn copyout<'a>(cx:&'a Cx<'a>)->impl Fn()->usize+'a{ || { let c=*cx; c.n } }
fn field<'a>(cx:&'a Cx<'a>)->impl Fn()->&'a str+'a{ || cx.t }
fn main(){ let s=String::from("ty!"); let fs=Fields{fields:Offs(vec![1,2,3]),size:8}; let cx=Cx{t:&s,n:4}; let l=Lay{ty:"z",layout:Inner(&fs)};
 println!("{}",skip(&cx,&l)); let a=only_cx(&cx); let b=only_gen(&cx); let c=copyout(&cx); let d=field(&cx); clobber(7); println!("{} {} {} {}",a(1),b(2),c(),d());
 println!("{} {} {}",size_of_val(&a),size_of_val(&b),size_of_val(&c)); }
