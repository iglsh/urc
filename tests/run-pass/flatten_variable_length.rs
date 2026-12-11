fn main() {
    let mut values = Vec::new();
    values.extend((0..3).flat_map(|n| vec![n, n + 10]));
    assert_eq!(values, vec![0, 10, 1, 11, 2, 12]);
    let varying = (0..4)
        .flat_map(|n| (0..n).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    assert_eq!(varying, vec![0, 0, 1, 0, 1, 2]);
    let fixed = (0..3).flat_map(|n| [n, n + 10]).collect::<Vec<_>>();
    assert_eq!(fixed, values);
    let nested = vec![vec![1, 2], vec![], vec![3]]
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
    assert_eq!(nested, vec![1, 2, 3]);
    println!("variable flatten ok");
}
