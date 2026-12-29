// `try` and `async` are plain names in the 2015 edition.
mod try {
    pub fn async(try: u32) -> u32 {
        try
    }
}

pub fn dyn() -> u32 {
    ::try::async(1)
}
