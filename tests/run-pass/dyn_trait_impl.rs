use std::fmt::{self, Debug, Display};

trait Expected: Debug {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result;
}

#[derive(Debug)]
struct Label(&'static str);
impl Expected for Label {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str(self.0)
    }
}

// This is a concrete implementation on a dyn type, separate from its vtable.
impl Display for dyn Expected + '_ {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        Expected::fmt(self, output)
    }
}

trait Render {
    fn render<T: Display>(&self, suffix: T) -> String;
}
impl Render for dyn Expected + '_ {
    fn render<T: Display>(&self, suffix: T) -> String {
        format!("{self}={suffix}")
    }
}

fn print_expected(value: &dyn Expected) {
    println!("{} {:?} {}", value, value, value.render(17_u32));
}

fn main() {
    print_expected(&Label("expected"));
    let boxed: Box<dyn Expected> = Box::new(Label("boxed"));
    println!("{} {}", boxed, boxed.render("ok"));
}
