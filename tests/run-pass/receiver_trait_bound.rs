trait Node {
    type Id;
}
trait Data: Node {
    type Weight;
}
trait NodeMatcher<G: Node> {
    fn matches(&mut self, g: &G, node: G::Id) -> bool;
}
impl<G: Data, F: FnMut(&G::Weight) -> bool> NodeMatcher<G> for F {
    fn matches(&mut self, _: &G, _: G::Id) -> bool {
        false
    }
}
trait EdgeMatcher<G: Node> {
    fn matches(&mut self, g: &G, edge: (G::Id, G::Id)) -> bool;
}
impl<G: Data, F: FnMut(&G::Weight, &G::Weight) -> bool> EdgeMatcher<G> for F {
    fn matches(&mut self, _: &G, _: (G::Id, G::Id)) -> bool {
        false
    }
}
fn test<G: Node, N: NodeMatcher<G>, E: EdgeMatcher<G>>(
    g: &G,
    nodes: (G::Id, G::Id),
    _: &mut N,
    edges: &mut E,
) -> bool {
    edges.matches(g, nodes)
}
struct Graph;
impl Node for Graph {
    type Id = u8;
}
struct Edges;
impl EdgeMatcher<Graph> for Edges {
    fn matches(&mut self, _: &Graph, edge: (u8, u8)) -> bool {
        edge == (1, 2)
    }
}
struct Nodes;
impl NodeMatcher<Graph> for Nodes {
    fn matches(&mut self, _: &Graph, _: u8) -> bool {
        false
    }
}
fn main() {
    assert!(test(&Graph, (1, 2), &mut Nodes, &mut Edges));
}
