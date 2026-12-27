//! Lifetimes that aren't declared, or not clear where they are left out.
use std::cell::Ref;

struct View<'a>(&'a str);
trait Look<'a> {
    type Out;
}

fn undeclared(x: &'a str) {} //~ E0261
fn undeclared_argument(x: View<'b>) {} //~ E0261
fn no_inputs() -> &str { //~ E0106
    ""
}
fn two_inputs(a: &str, b: &str) -> &str { //~ E0106
    a
}
fn no_inputs_in_path() -> View { //~ E0106
    View("")
}
fn no_inputs_std() -> Option<Ref<u8>> { //~ E0106
    None
}
struct Field(&str); //~ E0106
struct FieldPath {
    view: View, //~ E0106
}
enum Variant {
    One(&'_ str), //~ E0106
}
type Alias = &str; //~ E0106
struct Declared<'a>(&'b &'a str); //~ E0261
fn twice<'a, 'a>(x: &'a u8) {} //~ E0403
fn reserved<'static>(x: &'static u8) {} //~ E0262
fn underscore<'_>() {} //~ E0637
struct Shadowed<'a>(&'a u8);
impl<'a> Shadowed<'a> {
    fn shadow<'a>(&self, x: &'a u8) {} //~ E0496
    fn undeclared(&self) -> &'c u8 { //~ E0261
        self.0
    }
}
impl Look<'_> for View { //~ E0726
    type Out = &'_ u8; //~ E0637
}
fn bound<T: Look<'_>>(x: T) {} //~ E0637
fn bound_reference<T>(x: T)
where
    T: PartialEq<&u8>, //~ E0637
{
}
fn pointer_output<'a>(x: fn() -> &'a u8) -> &u8 { //~ E0106
    x()
}
extern "C" {
    static FOREIGN: &u8; //~ E0106
}
fn pointer(x: fn(&u8, &u8) -> &u8) {} //~ E0106
fn closure_trait(x: &dyn Fn() -> &u8) {} //~ E0106
fn too_many(x: View<'static, 'static>) {} //~ E0107
fn in_body() {
    let x: &'a u8 = &1; //~ E0261
    let g = |x: &'c u8| {}; //~ E0261
}
async fn hidden(x: View) {} //~ E0726
fn outlives<'a: 'z, 'b>(x: &'a &'b u8) //~ E0261
where
    'b: 'y, //~ E0261
{
}

// All of these are fine.
struct Holder<'a, T: 'a>(&'a T, fn(&T) -> &u8);
impl<'a, T: 'a> Holder<'a, T> {
    const NAME: &'static str = "holder";
    fn get(&self, other: &u8) -> &T {
        self.0
    }
    fn view(self: &Holder<'a, T>, other: &str) -> View<'_> {
        View("")
    }
    fn boxed(self: Box<Self>, other: &u8) -> &u8 {
        &1
    }
}
impl Look<'_> for &u8 {
    type Out = u8;
}
static WORDS: &[&str] = &["a"];
const EMPTY: Option<View> = None;
fn same<'a>(a: &'a u8, b: &'a u8, c: impl for<'b> Fn(&'b u8) -> &'b u8) -> Option<&'a u8> {
    None
}
fn beside_pointer(x: &u8, y: fn(&u8) -> &u8, z: &dyn Fn(&u8) -> &u8) -> &'static u8 {
    &1
}
fn pointer_only(x: Vec<&u8>, y: fn(&u8) -> &u8) -> &u8 {
    x[0]
}
fn one(x: Ref<u8>, y: fn(&u8)) -> &'static u8 {
    &1
}
fn elided(x: View) -> &str {
    x.0
}
fn higher<T>(x: T)
where
    for<'a> T: Look<'a, Out = &'a u8>,
    T: Fn(&u8) -> &u8,
{
}
fn captures<'a, T>(x: &'a T) -> impl Sized + use<'a, T> {}
fn main() {}
