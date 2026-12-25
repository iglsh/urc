//! `urc`: the compiler driver executable.

#[global_allocator]
static GLOBAL: urc::Allocator<mimalloc::MiMalloc> = urc::Allocator(mimalloc::MiMalloc);

fn main() {
    urc::enable_images();
    std::process::exit(urc::main_with_args(std::env::args_os()));
}
