use std::ops::Sub;
trait Graph {
    type Edge;
    type Weight;
}
impl<G: Graph> Graph for &G {
    type Edge = G::Edge;
    type Weight = G::Weight;
}
fn residual<G: Graph>(_: G, _edge: G::Edge, weight: G::Weight) -> G::Weight
where
    G::Weight: Sub<Output = G::Weight>,
{
    weight
}
fn caller<G: Graph>(g: G, edge: G::Edge, weight: G::Weight) -> G::Weight
where
    G::Weight: Sub<Output = G::Weight>,
{
    let value = residual(&g, edge, weight);
    value
}
struct Network;
impl Graph for Network {
    type Edge = u8;
    type Weight = u16;
}
fn main() {
    assert_eq!(caller(Network, 1, 21), 21);
}
