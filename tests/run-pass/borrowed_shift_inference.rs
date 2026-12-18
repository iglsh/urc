fn main() {
    let count = &3u32;
    let side = 1 << count;
    let values = [1, 2, 3];
    assert_eq!(values.iter().step_by(side).count(), 1);
    let words = [4u32, 8];
    let mask = words.iter().fold(0, |any, it| any | it ^ it << 1);
    assert_eq!(mask & 0xff80_ff80, 0);
}
