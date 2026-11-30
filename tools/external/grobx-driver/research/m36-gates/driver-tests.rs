#[cfg(test)]
mod m36_gate_tests {
    use super::*;
    use serde_json::json;
    const RANDOM_MODES: [&str; 3] = ["reduce=combinations", "reduce=tests", "reduce=sketches"];
    fn controls() -> Vec<(Vec<&'static str>, Vec<&'static str>)> {
        vec![
            (
                vec!["a", "b", "c", "d", "e"],
                vec![
                    "a+b+c+d+e",
                    "a*b+b*c+c*d+d*e+e*a",
                    "a*b*c+b*c*d+c*d*e+d*e*a+e*a*b",
                    "a*b*c*d+b*c*d*e+c*d*e*a+d*e*a*b+e*a*b*c",
                    "a*b*c*d*e-1",
                ],
            ),
            (
                vec!["x0", "x1", "x2", "x3", "x4", "x5"],
                vec![
                    "x0+2*x1+2*x2+2*x3+2*x4+2*x5-1",
                    "x0^2+2*x1^2+2*x2^2+2*x3^2+2*x4^2+2*x5^2-x0",
                    "2*x0*x1+2*x1*x2+2*x2*x3+2*x3*x4+2*x4*x5-x1",
                    "x1^2+2*x0*x2+2*x1*x3+2*x2*x4+2*x3*x5-x2",
                    "2*x1*x2+2*x0*x3+2*x1*x4+2*x2*x5-x3",
                    "x2^2+2*x1*x3+2*x0*x4+2*x1*x5-x4",
                ],
            ),
        ]
    }
    fn request(variables: &[&str], generators: &[&str], modulus: u64) -> Value {
        json!({"variables":variables,"modulus":modulus,"order":"grevlex","workers":1,"mode":"raw",
            "wall_ns":60000000000u64,"rss_bytes":4294967296u64,"generators":generators})
    }
    fn runs(out: &Value) -> Vec<String> {
        out["report"]
            .as_str()
            .unwrap()
            .lines()
            .filter(|l| l.contains(" run number="))
            .map(str::to_owned)
            .collect()
    }
    // #1332: a closed gate keeps the open gate's basis, takes no random draw, and every run line
    // names a deterministic mode; the open gate, on the same controls, draws and says so.
    #[test]
    fn a_closed_gate_keeps_the_basis_and_draws_nothing() {
        let (mut open_draws, mut open_modes) = (0, 0);
        for modulus in [32003u64, 2147483647, 18446744073709551557] {
            for (variables, generators) in controls() {
                for signatures in [true, false] {
                    let mut closed = request(&variables, &generators, modulus);
                    closed["signatures"] = json!(signatures);
                    let mut open = closed.clone();
                    open["research_random"] = json!(true);
                    let (closed, open) = (solve(&closed).unwrap(), solve(&open).unwrap());
                    assert!(closed["stopped"].is_null() && open["stopped"].is_null());
                    assert_eq!(closed["basis"], open["basis"], "{modulus} {variables:?}");
                    assert_eq!(closed["research_gates"]["random_tests"], false);
                    assert_eq!(closed["research_gates"]["draws"], 0);
                    let lines = runs(&closed);
                    assert!(!lines.is_empty());
                    assert!(
                        lines
                            .iter()
                            .all(|l| RANDOM_MODES.iter().all(|m| !l.contains(m)))
                    );
                    assert!(
                        lines
                            .iter()
                            .all(|l| l.contains("reduce=rows reduce-by=research-gate"))
                    );
                    open_draws += open["research_gates"]["draws"].as_u64().unwrap();
                    open_modes += runs(&open)
                        .iter()
                        .filter(|l| RANDOM_MODES.iter().any(|m| l.contains(m)))
                        .count();
                }
            }
        }
        assert!(open_draws > 0, "no control exercised a random test");
        assert!(open_modes > 0);
    }
    // GF(2) takes the sketches where grobx would; closed, it takes none and keeps the basis.
    #[test]
    fn a_closed_gate_takes_no_sketch_over_gf2() {
        let (variables, generators) = &controls()[1];
        let closed = solve(&request(variables, generators, 2)).unwrap();
        let mut open = request(variables, generators, 2);
        open["research_random"] = json!(true);
        let open = solve(&open).unwrap();
        assert_eq!(closed["basis"], open["basis"]);
        assert_eq!(closed["research_gates"]["draws"], 0);
        assert!(runs(&closed).iter().all(|l| !l.contains("reduce=sketches")));
    }
    // The binary says it is modified, and an invalid gate request is refused.
    #[test]
    fn the_build_is_labelled_modified_and_fails_closed() {
        let id = identity();
        assert_eq!(id["configuration"], "modified");
        let digest: Value =
            serde_json::from_str(id["research_identity"].as_str().unwrap()).unwrap();
        assert_eq!(digest["digest"].as_str().unwrap().len(), 64);
        let (variables, generators) = &controls()[0];
        let mut bad = request(variables, generators, 32003);
        bad["research_random"] = json!("true");
        assert!(solve(&bad).is_err());
    }
}
