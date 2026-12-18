fn main() {
    let mut values = [1, 2, 3];
    let mut slice = values.as_mut_slice();

    *slice.split_off_first_mut().unwrap() = 4;
    let receiver = &mut slice;
    *receiver.split_off_first_mut().unwrap() = 5;

    let mut shared = values.as_slice();
    println!("{:?} {:?}", shared.split_off(..2).unwrap(), shared);
}
