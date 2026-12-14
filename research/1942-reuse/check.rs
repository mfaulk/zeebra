//! Test the observer without compiling the solver.
#[path = "../../src/util/json.rs"]
mod util;
#[path = "probe.rs.in"]
mod probe;

#[test]
fn cross_batch_hits_are_scoped_and_keep_multiplicity() {
    use probe::{begin, record, report, symbolic};
    let a = &[1, 0];
    let b = &[0, 1];
    record(b); // Outside any batch.
    {
        let _guard = begin(2, 1);
        symbolic(true);
        record(a);
        record(a);
        symbolic(false);
        record(b);
    }
    {
        let _guard = begin(2, 2);
        symbolic(true);
        record(b); // Seen, but not yet during symbolic preprocessing.
        record(a);
        record(a);
        symbolic(false);
    }
    let data = report(2);
    let rows = data.items();
    let read = |i: usize, scope: &str| {
        let counts = rows[i].get(scope).unwrap();
        ["calls", "bytes", "hits", "distinct", "old", "retained"]
            .map(|k| counts.get(k).unwrap().as_int().unwrap())
    };
    assert_eq!(read(0, "all"), [3, 24, 0, 2, 0, 2]);
    assert_eq!(read(0, "symbolic"), [2, 16, 0, 1, 0, 1]);
    assert_eq!(read(1, "all"), [3, 24, 3, 2, 2, 2]);
    assert_eq!(read(1, "symbolic"), [3, 24, 2, 2, 1, 2]);
}
