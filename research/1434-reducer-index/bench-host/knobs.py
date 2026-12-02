"""knobs.py ENGINE_RS: scratch instrument. Reads SCAN_AT_MOST and VISIT_COST from the environment
(ZB_SCAN_AT_MOST, ZB_VISIT_COST) and prints the index's work at the end of a run. Never committed
to src/; kept beside the data so the sweep can be rebuilt."""
import sys

p = sys.argv[1]
s = open(p).read()
a = """        let indexed = self.options.lead_index
            && added > SCAN_AT_MOST
            && (queries == 0 || u64::from(added) * queries > VISIT_COST * visited);"""
assert s.count(a) == 1
s = s.replace(
    a,
    """        let (scan_at_most, visit_cost) = *KNOBS.get_or_init(|| {
            let get = |k: &str, d: u64| std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
            (get("ZB_SCAN_AT_MOST", u64::from(SCAN_AT_MOST)) as u32, get("ZB_VISIT_COST", VISIT_COST))
        });
        let indexed = self.options.lead_index
            && added > scan_at_most
            && (queries == 0 || u64::from(added) * queries > visit_cost * visited);""",
)
a = "const SCAN_AT_MOST: u32 = 32;\n"
assert s.count(a) == 1
s = s.replace(a, a + "static KNOBS: std::sync::OnceLock<(u32, u64)> = std::sync::OnceLock::new();\n")
a = "    engine.stats.signature_basis_elements = engine.basis.len();\n"
assert s.count(a) == 1
s = s.replace(
    a,
    '    eprintln!("ZBIDX visited={} queries={}", engine.index_work.0, engine.index_work.1);\n' + a,
)
open(p, "w").write(s)
