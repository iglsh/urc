unsafe extern "C" {
    fn puts(value: *const u8) -> i32;
}
fn total<I: IntoIterator<Item = Option<u32>>>(iter: I) -> u32 {
    iter.into_iter().flatten().fold(0, |sum, value| sum + value)
}
fn main() {
    let values = [Some(1u32), None, Some(3), Some(7)];
    assert!(total(values) == 11);
    assert!(values.into_iter().flatten().sum::<u32>() == 11);
    assert!(values.iter().flatten().map(|value| *value).sum::<u32>() == 11);
    let values = [Ok::<_, u8>(2u32), Err(1), Ok(5)];
    assert!(values.into_iter().flatten().sum::<u32>() == 7);
    assert!(values.iter().flatten().copied().sum::<u32>() == 7);
    let values = [Some(2u32), None, Some(5)];
    assert!(
        values.into_iter().flatten().try_fold(0u32, |sum, value| {
            if value == 5 {
                Err(sum)
            } else {
                Ok(sum + value)
            }
        }) == Err(2)
    );
    assert!(
        values
            .into_iter()
            .flatten()
            .try_fold(0u32, |sum, value| { Some(sum + value) })
            == Some(7)
    );
    let mut visits = 0u32;
    values
        .into_iter()
        .flatten()
        .for_each(|value| visits += value);
    assert!(visits == 7);
    unsafe {
        puts(b"flatten folds passed\0".as_ptr());
    }
}
