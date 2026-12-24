fn go<F>(f: F) -> F::Output
where
    F: std::future::Future,
{
    use std::task::Poll::Ready;
    let mut f = std::pin::pin!(f);
    let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
    loop {
        if let Ready(v) = (|| f.as_mut().poll(&mut cx))() {
            return v;
        }
    }
}
fn main() {
    println!("{}", go(async { 3 }));
}
