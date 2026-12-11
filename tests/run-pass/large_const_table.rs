const fn table() -> [[u32; 256]; 8] {
    let mut result = [[0; 256]; 8];
    let mut row = 0;
    while row < 8 {
        let mut column = 0;
        while column < 256 {
            let mut value = column as u32;
            let mut bit = 0;
            while bit < 8 * (40 - row) {
                value = if value & 1 == 0 {
                    value >> 1
                } else {
                    (value >> 1) ^ 0xedb8_8320
                };
                bit += 1;
            }
            result[row][column] = value;
            column += 1;
        }
        row += 1;
    }
    result
}

static TABLE: [[u32; 256]; 8] = table();

fn main() {
    // Read the emitted table through a runtime address.
    let row = std::hint::black_box(7);
    let col = std::hint::black_box(255);
    let mut expected = col as u32;
    for _ in 0..8 * (40 - row) {
        expected = (expected >> 1) ^ (0xedb8_8320 * (expected & 1));
    }
    assert_eq!(TABLE[row][col], expected);
    assert_eq!(TABLE[0][0], 0);
}
