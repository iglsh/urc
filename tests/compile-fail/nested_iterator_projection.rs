struct Arg {
    requires: Vec<(u8, u32)>,
}
fn required(used: &[u32], args: &[Arg], conflicting: &[u32]) -> Vec<String> {
    used.iter()
        .filter_map(|_| args.first())
        .flat_map(|arg| arg.requires.iter().map(|item| &item.1))
        .filter(|key| !used.contains(key) && !conflicting.contains(key))
        .chain(used.iter())
        .cloned()
        .collect()
}
fn main() {}
