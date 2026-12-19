mod outer {
    mod consumer {
        use super::{check, query};
        pub fn run() { check(); query(); }
    }
    mod check {
        use super::query;
        pub fn check() { query(); }
    }
    mod query {
        pub fn query() {}
    }
    pub use check::*;
    pub use consumer::*;
    pub use query::*;
}
fn main() { outer::run(); }
