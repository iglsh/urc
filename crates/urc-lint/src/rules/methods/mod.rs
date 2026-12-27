//! Calls of the standard library's methods. After clippy's `methods`.

mod clones;
mod iter;
pub mod option;
pub mod strings;

use crate::cx::BodyCx;
use urc_hir::ExprId;

pub fn check(cx: &BodyCx<'_>, e: ExprId) {
    if cx.span(e).from_expansion() {
        return;
    }
    let (Some(method), Some(name)) = (cx.method(e), cx.std_call(e)) else {
        return;
    };
    option::check(cx, e, name, method);
    iter::check(cx, e, name, method);
    strings::check(cx, e, name, method);
    clones::check(cx, e, name, method);
    super::loops::adapter(cx, e, &method);
}
