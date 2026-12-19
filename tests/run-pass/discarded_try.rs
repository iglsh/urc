fn failure<T>() -> Result<T, u8> {
    println!("{}", std::any::type_name::<T>());
    Err(3)
}

fn fail() -> Result<(), u8> {
    failure()?;
    Ok(())
}

fn main() {
    assert_eq!(fail(), Err(3));
}
