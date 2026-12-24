#![feature(trait_alias)]
//! Associated types reached through a trait alias.

use std::fmt::Debug;
use std::ops::Deref;

trait Types {
    type Value: Copy + Debug + PartialEq;
    type Block: Copy;
}

trait Consts: Types {
    fn constant(&self, value: u64) -> Self::Value;
}

trait Layouts<'a> {
    type Layout;
    fn layout(&self, size: &'a u32) -> Self::Layout;
}

trait Methods<'a> = Layouts<'a, Layout = (u32, &'a u32)> + Consts;

trait Object = Copy + Debug;

trait Builder<'a>: Types + Sized + Deref<Target = Self::Cx> {
    type Cx: Methods<'a, Value = Self::Value, Block = Self::Block>;
    fn build(cx: &'a Self::Cx, block: Self::Block) -> Self;
    fn add(&self, a: Self::Value, b: Self::Value) -> Self::Value;
}

struct Cx {
    base: u64,
}

struct Emit<'a> {
    cx: &'a Cx,
    block: u8,
}

impl Types for Cx {
    type Value = u64;
    type Block = u8;
}
impl Types for Emit<'_> {
    type Value = u64;
    type Block = u8;
}
impl Consts for Cx {
    fn constant(&self, value: u64) -> u64 {
        self.base + value
    }
}
impl<'a> Layouts<'a> for Cx {
    type Layout = (u32, &'a u32);
    fn layout(&self, size: &'a u32) -> (u32, &'a u32) {
        (*size * 2, size)
    }
}
impl Deref for Emit<'_> {
    type Target = Cx;
    fn deref(&self) -> &Cx {
        self.cx
    }
}
impl<'a> Builder<'a> for Emit<'a> {
    type Cx = Cx;
    fn build(cx: &'a Cx, block: u8) -> Self {
        Emit { cx, block }
    }
    fn add(&self, a: u64, b: u64) -> u64 {
        a + b + self.block as u64
    }
}

fn emit<'a, Bx: Builder<'a>>(cx: &'a Bx::Cx, block: Bx::Block, size: &'a u32) -> Vec<Bx::Value> {
    let bx = Bx::build(cx, block);
    let mut values: Vec<Bx::Value> = vec![cx.constant(1)];
    values.extend([bx.constant(2), bx.add(cx.constant(3), bx.constant(4))]);
    let (double, same) = cx.layout(size);
    values.push(if double > *same { bx.constant(double as u64) } else { values[0] });
    values
}

fn through_alias<'a, C: Methods<'a>>(cx: &C) -> C::Value {
    cx.constant(5)
}

fn show<T: Object>(value: T) -> String {
    format!("{value:?}{value:?}")
}

fn main() {
    let cx = Cx { base: 10 };
    println!("{:?}", emit::<Emit>(&cx, 7, &21));
    println!("{:?} {}", through_alias(&cx), show(3));
}
