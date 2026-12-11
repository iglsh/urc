use std::cell::Cell;
use std::future::{pending, Future};
use std::pin::pin;
use std::task::{Context, Poll, Waker};
struct Resource<'a>(&'a Cell<u8>);
impl Drop for Resource<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}
async fn owned(_: Resource<'_>) {
    pending::<()>().await;
}
async fn outer(drops: &Cell<u8>) {
    let mut f = pin!(owned(Resource(drops)));
    assert_eq!(
        drops.get(),
        0,
        "pin dropped a resource before the first poll"
    );
    f.as_mut().await;
}
fn main() {
    let drops = Cell::new(0);
    {
        let mut f = pin!(outer(&drops));
        assert_eq!(
            f.as_mut().poll(&mut Context::from_waker(Waker::noop())),
            Poll::Pending
        );
        assert_eq!(drops.get(), 0);
    }
    assert_eq!(drops.get(), 1);
}
