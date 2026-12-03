// XOR, AND and a range check, on four-bit values.
fn main(x: u8, y: u8) -> pub u8 {
    assert(x < 16);
    (x ^ y) & 0x35
}
