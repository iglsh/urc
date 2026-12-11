mod hash {
    pub trait Context {
        fn finish(self: Box<Self>) -> usize;
    }
}
fn finish(context: &dyn hash::Context) -> usize {
    context.finish()
}
