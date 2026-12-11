use std::{future::Future, pin::Pin};
async fn never() -> ! {
    panic!("not polled")
}
fn future() -> Pin<Box<dyn Future<Output = Result<(), std::io::Error>>>> {
    Box::pin(async move { never().await })
}
fn main() {
    drop(future());
}
