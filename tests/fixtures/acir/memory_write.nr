// A write and then a read, both at indices known only when proving.
fn main(mut a: [Field; 3], i: u32, x: Field, j: u32) -> pub Field {
    a[i] = x;
    a[j]
}
