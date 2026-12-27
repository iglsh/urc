// Functions that call themselves and return `impl Trait`: what is known of the type then is
// what the signature says.

struct Tree {
    children: Vec<Tree>,
    value: Option<u32>,
}

impl Tree {
    fn values(&self) -> impl Iterator<Item = Option<u32>> {
        let mut all = vec![self.value];
        for child in &self.children {
            for value in child.values() {
                all.push(value);
            }
        }
        all.into_iter()
    }
}

fn down(n: u32) -> impl Iterator<Item = u32> {
    let mut all = vec![n];
    if n > 0 {
        let mut rest = down(n - 1);
        let next: Option<u32> = rest.next();
        all.extend(next);
        all.extend(rest.by_ref().map(|n| n * 10));
    }
    all.into_iter()
}

fn boxed(n: usize) -> impl Fn(usize) -> usize {
    let below: Box<dyn Fn(usize) -> usize> = match n {
        0 => Box::new(|x| x),
        _ => Box::new(boxed(n - 1)),
    };
    move |x| below(x) + 1
}

fn main() {
    let leaf = |value| Tree {
        children: Vec::new(),
        value,
    };
    let tree = Tree {
        children: vec![leaf(Some(1)), leaf(None), leaf(Some(3))],
        value: Some(0),
    };
    println!("{:?}", tree.values().collect::<Vec<_>>());
    println!("{:?}", down(3).collect::<Vec<_>>());
    println!("{}", boxed(4)(10));
}
