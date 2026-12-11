struct Node<T> {
    value: T,
    next: Option<Box<Node<T>>>,
}
enum Tree<T> {
    Leaf(T),
    Pair(Box<Tree<T>>, Box<Tree<T>>),
}
struct A<T> {
    value: T,
    next: Option<Box<B<T>>>,
}
struct B<T> {
    back: Box<A<T>>,
    next: Option<Box<B<T>>>,
}
fn require_send<T: Send>(_: T) {}
fn require_sync<T: Sync>(_: &T) {}
fn recursive<T: Send + Sync>(node: Node<T>, tree: Tree<T>, mutual: A<T>) {
    require_sync(&node);
    require_sync(&tree);
    require_sync(&mutual);
    require_send(node);
    require_send(tree);
    require_send(mutual);
}
trait Source { type Item: Send + Sync; }
fn recursive_projection<S: Source>(node: Node<S::Item>) {
    require_sync(&node);
    require_send(node);
}
