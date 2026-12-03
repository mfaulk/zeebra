// A read at an index known only when proving, which compiles to memory opcodes.
fn main(a: [Field; 3], i: u32) -> pub Field {
    a[i]
}
