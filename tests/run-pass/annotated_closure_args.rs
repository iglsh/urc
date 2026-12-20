fn map_each<T: Send, R: Send>(
    items: Vec<T>,
    parallel: bool,
    work: &(dyn Fn(T) -> R + Sync),
) -> Vec<R> {
    assert!(!parallel);
    items.into_iter().map(work).collect()
}

fn main() {
    let places: &[u32] = &[1, 2];
    let mut entries = [(1u32, places), (2, places), (3, places)];
    let tasks = entries.chunks_mut(2);
    let sums = map_each(tasks.collect(), false, &|task: &mut [_]| {
        let mut sum = 0;
        for (index, locations) in task.iter_mut() {
            sum += *index + locations.iter().sum::<u32>();
        }
        sum
    });
    assert_eq!(sums, [9, 6]);
}
