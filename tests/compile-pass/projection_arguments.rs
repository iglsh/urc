use std::marker::PhantomData;
trait Transaction {
    type Outgoing;
    type Incoming;
}
struct Client;
impl Transaction for Client {
    type Outgoing = u32;
    type Incoming = u64;
}
trait Dispatch {
    type Send;
    type Recv;
}
struct ClientDispatch;
impl Dispatch for ClientDispatch {
    type Send = u32;
    type Recv = u64;
}
struct Connection<T>(PhantomData<T>);
struct Dispatcher<D, T>(D, Connection<T>);
impl<D, T> Dispatcher<D, T>
where
    T: Transaction,
    D: Dispatch<Send = T::Outgoing, Recv = T::Incoming>,
{
    fn new(dispatch: D, conn: Connection<T>) -> Self {
        Dispatcher(dispatch, conn)
    }
}
fn connect() -> Dispatcher<ClientDispatch, Client> {
    Dispatcher::new(ClientDispatch, Connection::<Client>(PhantomData))
}
fn main() {}
