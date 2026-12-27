// `Send` and `Sync` of types that hold themselves, while a part of them isn't known yet.
use std::sync::{Arc, Mutex};

#[derive(Clone)]
struct List<T>(Option<Arc<Node<T>>>);
struct Node<T>(T, Option<Arc<Node<T>>>);

impl<T> List<T> {
    fn push(&mut self, value: T) {
        self.0 = Some(Arc::new(Node(value, self.0.take())));
    }
}

struct Graph<T> {
    nodes: Vec<Arc<Mutex<Vertex<T>>>>,
    parent: Option<Arc<Graph<T>>>,
}

struct Vertex<T> {
    value: T,
    graph: Option<Arc<Graph<T>>>,
    next: Vec<Arc<Mutex<Vertex<T>>>>,
}

fn check<T: Send + Sync>(_: &T) {}

fn main() {
    let mut list = List(None);
    let size = 1000;
    for i in 0..size {
        list.push(i);
    }
    let other = list.clone();
    let sum = std::thread::spawn(move || {
        let (mut sum, mut at) = (0, &other.0);
        while let Some(node) = at {
            sum += node.0;
            at = &node.1;
        }
        sum
    });
    println!("{}", sum.join().unwrap());

    let mut graph = Graph {
        nodes: Vec::new(),
        parent: None,
    };
    check(&graph);
    graph.nodes.push(Arc::new(Mutex::new(Vertex {
        value: 1,
        graph: None,
        next: Vec::new(),
    })));
    let values: Vec<_> = graph.nodes.iter().map(|n| n.lock().unwrap().value).collect();
    println!("{values:?} {}", graph.parent.is_none());
    let vertex = graph.nodes[0].lock().unwrap();
    println!("{} {}", vertex.graph.is_none(), vertex.next.len());
}
