// Constants in types that take the MIR interpreter: loops, methods, tables, memory.
#![allow(dead_code, unused)]
mod c1 {
    use std::mem::{align_of, size_of};
    const N:usize={let v=[3usize,4];let [a,b]=v;a*b}; static A:[u8;N]=[0;12];
    pub fn show() {
        println!("c1 {}", A.len());
    }
}
mod c2 {
    use std::mem::{align_of, size_of};
    const fn gcd(a:usize,b:usize)->usize{if b==0{a}else{gcd(b,a%b)}} static A:[u8;gcd(12,18)]=[0;6];
    pub fn show() {
        println!("c2 {}", A.len());
    }
}
mod c3 {
    use std::mem::{align_of, size_of};
    struct Bs([u8;4]); impl Bs{const fn with(mut self,i:usize,v:u8)->Self{self.0[i]=v;self} const fn get(&self,i:usize)->u8{self.0[i]}} static A:[u8;Bs([0;4]).with(2,9).get(2) as usize]=[0;9];
    pub fn show() {
        println!("c3 {}", A.len());
    }
}
mod c4 {
    use std::mem::{align_of, size_of};
    const S:&[&str]=&["ab","cde"]; const fn tot(s:&[&str])->usize{let mut i=0;let mut n=0;while i<s.len(){n+=s[i].len();i+=1}n} static A:[u8;tot(S)]=[0;5];
    pub fn show() {
        println!("c4 {}", A.len());
    }
}
mod c5 {
    use std::mem::{align_of, size_of};
    const fn cat<const N:usize>(a:&[u8],b:&[u8])->[u8;N]{let mut o=[0;N];let mut i=0;while i<a.len(){o[i]=a[i];i+=1}let mut j=0;while j<b.len(){o[i+j]=b[j];j+=1}o} const X:&[u8]=b"ab";const Y:&[u8]=b"cde"; static A:[u8;X.len()+Y.len()]=cat(X,Y);
    pub fn show() {
        println!("c5 {}", A.len());
    }
}
mod c6 {
    use std::mem::{align_of, size_of};
    #[repr(u8)] enum D{A=f(2),B=f(3)} const fn f(x:u8)->u8{let mut i=0;let mut r=1;while i<x{r*=2;i+=1}r} static A:[u8;D::B as usize]=[0;8];
    pub fn show() {
        println!("c6 {}", A.len());
    }
}
mod c7 {
    use std::mem::{align_of, size_of};
    use std::num::NonZeroUsize; const N:NonZeroUsize=NonZeroUsize::new(5).unwrap(); static A:[u8;N.get()]=[0;5];
    pub fn show() {
        println!("c7 {}", A.len());
    }
}
mod c8 {
    use std::mem::{align_of, size_of};
    const N:usize=u32::MAX.count_ones() as usize+5usize.next_power_of_two()+(7i32.rem_euclid(4)) as usize+10usize.saturating_sub(20)+9usize.isqrt(); static A:[u8;N]=[0;46];
    pub fn show() {
        println!("c8 {}", A.len());
    }
}
mod c9 {
    use std::mem::{align_of, size_of};
    const T:(u8,&str)=(3,"xyz"); static A:[u8;T.0 as usize+T.1.len()]=[0;6]; const N:Option<&str>=None; const M:usize=if let Some(s)=N{s.len()}else{2}; static B:[u8;M]=[0;2];
    pub fn show() {
        println!("c9 {}", A.len());
    }
}
mod d1 {
    use std::mem::{align_of, size_of};
    use std::time::Duration; const N:u64=Duration::from_secs(3).as_millis() as u64; static A:[u8;(N/1000) as usize]=[0;3]; const L:usize=std::alloc::Layout::new::<[u32;5]>().size(); static B:[u8;L]=[0;20];
    pub fn show() {
        println!("d1 {}", A.len());
    }
}
mod d2 {
    use std::mem::{align_of, size_of};
    trait H{const K:usize;fn g()->usize{Self::K}} impl H for u8{const K:usize={const fn z(n:usize)->usize{n*n}z(3)};} static A:[u8;<u8 as H>::K]=[0;9]; struct Z<T>(T);impl<T:H> Z<T>{const Q:usize=T::K+z2(T::K);} const fn z2(a:usize)->usize{let mut x=a;while x>3{x-=3}x} static B:[u8;Z::<u8>::Q]=[0;12];
    pub fn show() {
        println!("d2 {}", A.len());
    }
}
mod d3 {
    use std::mem::{align_of, size_of};
    const fn is(a:&str,b:&str)->bool{let(a,b)=(a.as_bytes(),b.as_bytes());if a.len()!=b.len(){return false}let mut i=0;while i<a.len(){if a[i]!=b[i]{return false}i+=1}true} static A:[u8;is("a","a") as usize*3]=[0;3]; const F:f64=2.5*4.0; static B:[u8;F as usize]=[0;10];
    pub fn show() {
        println!("d3 {}", A.len());
    }
}
mod d4 {
    use std::mem::{align_of, size_of};
    const N:usize={let x=5usize;let r=&x;let p=r as *const usize;unsafe{*p}}; static A:[u8;N]=[0;5]; const P:usize="a,b,c".split_at(2).1.len(); static B:[u8;P]=[0;3];
    pub fn show() {
        println!("d4 {}", A.len());
    }
}
mod e1 {
    use std::mem::{align_of, size_of};
    const fn sw()->usize{let mut a=3usize;let mut b=9usize;core::mem::swap(&mut a,&mut b);a*10+b} static A:[u8;sw()]=[0;93];
    pub fn show() {
        println!("e1 {}", A.len());
    }
}
mod e2 {
    use std::mem::{align_of, size_of};
    const fn rp()->usize{let mut o=Some(4usize);let t=o.take();let r=match t{Some(x)=>x,None=>0};r+(o.is_none() as usize)+core::mem::replace(&mut o,Some(1)).is_some() as usize} static A:[u8;rp()]=[0;5];
    pub fn show() {
        println!("e2 {}", A.len());
    }
}
mod e3 {
    use std::mem::{align_of, size_of};
    const fn sorted<const N:usize>(mut a:[u8;N])->[u8;N]{let mut i=0;while i<N{let mut j=i+1;while j<N{if a[j]<a[i]{let t=a[i];a[i]=a[j];a[j]=t}j+=1}i+=1}a} const Z:[u8;5]=sorted([3,1,2,9,4]); static A:[u8;Z[3] as usize*10+Z[0] as usize]=[0;41];
    pub fn show() {
        println!("e3 {}", A.len());
    }
}
mod e4 {
    use std::mem::{align_of, size_of};
    struct Buf{d:[u8;8],n:usize} impl Buf{const fn push(&mut self,b:u8){self.d[self.n]=b;self.n+=1} const fn all(&mut self,s:&[u8]){let mut i=0;while i<s.len(){self.push(s[i]);i+=1}}} const B:Buf={let mut b=Buf{d:[0;8],n:0};b.all(b"abc");b.push(7);b}; static A:[u8;B.n+B.d[3] as usize]=[0;11];
    pub fn show() {
        println!("e4 {}", A.len());
    }
}
mod e5 {
    use std::mem::{align_of, size_of};
    const fn c()->usize{let mut a=[0u8;4];a.copy_from_slice(&[1,2,3,4]);let (l,r)=a.split_at_mut(2);l[0]=r[1];a[0] as usize+a[1] as usize} static A:[u8;c()]=[0;6];
    pub fn show() {
        println!("e5 {}", A.len());
    }
}
mod e6 {
    use std::mem::{align_of, size_of};
    const X:usize=i32::from_be_bytes([0,0,1,2]) as usize; static A:[u8;X]=[0;258]; const Y:[u8;4]=0x01020304u32.to_le_bytes(); static B:[u8;Y[0] as usize]=[0;4]; const Z:u32=(-7i32).unsigned_abs(); static C:[u8;Z as usize]=[0;7];
    pub fn show() {
        println!("e6 {}", A.len());
    }
}
mod e7 {
    use std::mem::{align_of, size_of};
    const fn it(b:&[u8])->usize{let mut n=0;let mut s=b;while let [h,t @ ..]=s{n+=*h as usize;s=t}n} static A:[u8;it(&[1,2,3])]=[0;6]; const F:&[u8]=match b"abcd".first_chunk::<2>(){Some(x)=>x,None=>&[]}; static B:[u8;F.len()]=[0;2];
    pub fn show() {
        println!("e7 {}", A.len());
    }
}
mod e8 {
    use std::mem::{align_of, size_of};
    use core::mem::MaybeUninit; const M:usize=unsafe{let mut m=MaybeUninit::<usize>::uninit();m.write(6);m.assume_init()}; static A:[u8;M]=[0;6]; const O:usize=core::mem::offset_of!((u8,u32),1); static B:[u8;O+1]=[0;1+core::mem::offset_of!((u8,u32),1)];
    pub fn show() {
        println!("e8 {}", A.len());
    }
}
mod e9 {
    use std::mem::{align_of, size_of};
    const C:char=match char::from_digit(7,10){Some(c)=>c,None=>'x'}; static A:[u8;C as usize]=[0;55]; const S:&str=unsafe{core::str::from_utf8_unchecked(&[104,105])}; static B:[u8;S.len()]=[0;2]; const U:usize=match core::str::from_utf8(b"abc"){Ok(s)=>s.len(),Err(_)=>0}; static D:[u8;U]=[0;3];
    pub fn show() {
        println!("e9 {}", A.len());
    }
}
fn main() {
    c1::show();
    c2::show();
    c3::show();
    c4::show();
    c5::show();
    c6::show();
    c7::show();
    c8::show();
    c9::show();
    d1::show();
    d2::show();
    d3::show();
    d4::show();
    e1::show();
    e2::show();
    e3::show();
    e4::show();
    e5::show();
    e6::show();
    e7::show();
    e8::show();
    e9::show();
}
