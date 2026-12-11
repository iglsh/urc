fn update() {
    // Legacy editions allow this call without an unsafe block.
    std::env::set_var("URC_TEST", "value");
}
fn read() -> Option<String> { std::env::var("URC_TEST").ok() }
