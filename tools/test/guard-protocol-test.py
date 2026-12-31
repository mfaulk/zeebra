#!/usr/bin/env python3
"""guard_protocol decides a guard cell from records alone: the screen, the layout read against a
measured floor, the set gate, and the three exit statuses of each subcommand (#2590)."""
import gzip
import importlib.util
import json
import math
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOOL = ROOT / "tools/guard_protocol.py"
spec = importlib.util.spec_from_file_location("guard_protocol", TOOL)
gp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gp)

ROW = "babybear/katsura-13"


def rec(arm, rep, seconds, *, row=ROW, workers=8, job="j1", flagged=False, complete=True, digest="d0"):
    return dict(arm=arm, instance=row, workers=workers, job=job, rep=rep, clock_ns=round(seconds * 1e9),
                flagged=flagged, complete=complete, digest=digest)


def screen(ratio, *, reps=3, row=ROW, workers=8, num="final", den="z0", job="j1"):
    """`reps` pairs of the default links at one ratio."""
    out = []
    for k in range(reps):
        out += [rec(f"guard-{den}", k, 10.0, row=row, workers=workers, job=job),
                rec(f"guard-{num}", k, 10.0 * ratio, row=row, workers=workers, job=job)]
    return out


def layouts(num_s, den_s, *, reps=9, row=ROW, workers=8, num="final", den="z0", job="j2", group="guard8"):
    """`reps` repetitions of every layout arm; `num_s[i]` and `den_s[i]` are layout i's times."""
    out = []
    for k in range(reps):
        for i, t in enumerate(den_s):
            out.append(rec(f"{group}-{den}.l{i}", k, t, row=row, workers=workers, job=job))
        for i, t in enumerate(num_s):
            out.append(rec(f"{group}-{num}.l{i}", k, t, row=row, workers=workers, job=job))
    return out


def floor_of(s, workers=8):
    return {workers: gp.Floor(s=s, rows=24, layouts=3, tree="z0", per_row={})}


def gate(records, floors=None, **kw):
    return gp.gate(records, "final", "z0", floors or {}, **kw)


def only(result):
    (cell,) = result.cells
    return cell


class Arms(unittest.TestCase):
    def test_arm_names(self):
        """An arm is `<group>-<tree>[.l<N>]`, a group starts with `guard`, and no suffix is the default link."""
        self.assertEqual(gp.parse_arm("guard-z0"), ("z0", 0))
        self.assertEqual(gp.parse_arm("guard8-final.l2"), ("final", 2))
        self.assertEqual(gp.parse_arm("guard32-v0.11.0.l1"), ("v0.11.0", 1))
        self.assertIsNone(gp.parse_arm("wide-final"))
        self.assertIsNone(gp.parse_arm("z0"))

    def test_flagged_and_incomplete_attempts_are_not_read(self):
        """A flagged or incomplete attempt leaves its repetition out of the cell."""
        records = screen(1.0, reps=4)
        records[1]["flagged"] = True
        records[2]["complete"] = False
        cells = gp.cells_of(records)
        self.assertEqual(sorted(cells[(ROW, 8)][("final", 0)]), ["j1:1", "j1:2", "j1:3"])
        self.assertEqual(sorted(cells[(ROW, 8)][("z0", 0)]), ["j1:0", "j1:2", "j1:3"])


class Floor(unittest.TestCase):
    def test_floor_is_the_pooled_spread_of_one_trees_layouts(self):
        """The floor is the root mean over rows of the sample variance of the log arm medians."""
        records = []
        for row, spread in (("a", 0.01), ("b", 0.03)):
            for k in range(3):
                for i, f in enumerate((1.0, math.exp(spread), math.exp(-spread))):
                    records.append(rec(f"guard-z0.l{i}", k, 5.0 * f, row=row))
        floors = gp.floors(records, "z0")
        self.assertEqual(sorted(floors), [8])
        self.assertAlmostEqual(floors[8].s, math.sqrt((0.01 ** 2 + 0.03 ** 2) / 2), places=6)
        self.assertEqual(floors[8].rows, 2)
        self.assertAlmostEqual(floors[8].per_row["b"], 0.03, places=6)

    def test_floor_needs_three_layouts_and_three_repetitions_on_every_row(self):
        """A row short of three layouts, or of three repetitions holding all of them, makes the floor unreadable."""
        two = [rec(f"guard-z0.l{i}", k, 5.0) for k in range(3) for i in range(2)]
        with self.assertRaises(gp.Unreadable):
            gp.floors(two, "z0")
        short = [rec(f"guard-z0.l{i}", k, 5.0) for k in range(2) for i in range(3)]
        with self.assertRaises(gp.Unreadable):
            gp.floors(short, "z0")
        with self.assertRaises(gp.Unreadable):
            gp.floors([], "z0")

    def test_floor_round_trips_through_its_file(self):
        """The floor file carries the tree, the layout count and each worker count's figure."""
        floors = floor_of(0.0075)
        with tempfile.TemporaryDirectory() as d:
            path = pathlib.Path(d) / "floor.json"
            gp.write_floors(floors, path)
            again = gp.read_floors(path)
        self.assertEqual(again[8].s, 0.0075)
        self.assertEqual(again[8].tree, "z0")


class Screen(unittest.TestCase):
    def test_a_cell_at_or_under_the_screen_passes_on_three_pairs(self):
        """A default-link ratio at or under 1.015 on three pairs passes with no layout read."""
        cell = only(gate(screen(1.01)))
        self.assertEqual((cell.outcome, cell.stage), ("pass", "screen"))
        self.assertAlmostEqual(cell.default.median, 1.01, places=6)

    def test_a_cell_over_the_screen_is_due_a_layout_read(self):
        """A default-link ratio over 1.015 is not decided on the default links: the cell is due a layout read."""
        result = gate(screen(1.018))
        self.assertEqual(only(result).outcome, "due")
        self.assertEqual(result.status, 2)
        self.assertEqual(gp.due(result), [f"{ROW}:8"])

    def test_fewer_than_three_clean_pairs_is_short(self):
        """A cell with fewer than three clean pairs is unread, not passed."""
        result = gate(screen(1.0, reps=2))
        self.assertEqual(only(result).outcome, "short")
        self.assertEqual(result.status, 2)

    def test_a_pair_is_inside_one_job(self):
        """Repetition 0 of one job does not pair with repetition 0 of another."""
        records = [rec("guard-z0", k, 10.0, job="a") for k in range(3)]
        records += [rec("guard-final", k, 10.0, job="b") for k in range(3)]
        self.assertEqual(only(gate(records)).outcome, "short")

    def test_two_digests_in_a_cell_fail_it(self):
        """A cell whose arms do not share one basis digest fails whatever its ratio."""
        records = screen(1.0)
        records[1]["digest"] = "other"
        result = gate(records)
        self.assertEqual(only(result).outcome, "digest")
        self.assertEqual(result.status, 1)

    def test_m46_katsura_13_cell_replays_and_is_due(self):
        """M46's records reprint katsura-13@babybear at 8 workers as 1.020 [1.014, 1.024] on nine pairs, due a layout read."""
        with gzip.open(ROOT / "research/2460-integration/records-s1.jsonl.gz", "rt") as handle:
            records = [json.loads(line) for line in handle]
        result = gate(records)
        by = {(c.row, c.workers): c for c in result.cells}
        self.assertEqual(len(by), 72)
        cell = by[(ROW, 8)]
        self.assertEqual(cell.default.n, 9)
        self.assertEqual(gp.fmt(cell.default), "1.020 [1.014, 1.024]")
        self.assertEqual(cell.outcome, "due")
        self.assertEqual(by[("babybear/katsura-12", 8)].outcome, "pass")


class LayoutRead(unittest.TestCase):
    def test_an_excess_one_layout_carries_alone_is_a_layout_move(self):
        """The default links read 1.03 and the layout-averaged ratio is under the bar: a layout move, which passes."""
        records = screen(1.03) + layouts([10.3, 10.0, 9.95], [10.0, 10.0, 10.0])
        cell = only(gate(records, floor_of(0.008)))
        self.assertEqual((cell.outcome, cell.stage), ("layout-move", "layout"))
        self.assertAlmostEqual(cell.engine.median, (1.03 * 1.0 * 0.995) ** (1 / 3), places=6)
        self.assertEqual(cell.engine.n, 9)
        self.assertTrue(gp.passes(cell))

    def test_an_excess_every_layout_carries_is_an_engine_regression(self):
        """Every layout of the candidate is 6% slower than every layout of Z0: the cell fails."""
        records = screen(1.06) + layouts([10.6, 10.65, 10.55], [10.0, 10.05, 9.95])
        result = gate(records, floor_of(0.008))
        cell = only(result)
        self.assertEqual(cell.outcome, "fail")
        self.assertEqual(result.status, 1)
        self.assertFalse(gp.passes(cell))

    def test_the_limit_is_the_bar_widened_by_two_standard_errors_of_layout(self):
        """With a floor of 0.01 and three layouts the limit is 1.02·exp(2·0.01·√(2/3)), and a ratio under it passes as inside the floor."""
        limit = 1.02 * math.exp(2 * 0.01 * math.sqrt(2 / 3))
        inside = only(gate(layouts([10.3] * 3, [10.0] * 3), floor_of(0.01)))
        self.assertAlmostEqual(inside.limit, limit, places=9)
        self.assertEqual(inside.outcome, "inside-floor")
        over = only(gate(layouts([10.4] * 3, [10.0] * 3), floor_of(0.01)))
        self.assertEqual(over.outcome, "fail")

    def test_a_ratio_under_the_bar_passes_plainly_when_the_default_links_were_under_it_too(self):
        """A cell screened between 1.015 and 1.02 whose layout-averaged ratio is under the bar is a plain pass."""
        records = screen(1.018) + layouts([10.18, 10.1, 10.1], [10.0] * 3)
        self.assertEqual(only(gate(records, floor_of(0.008))).outcome, "pass")

    def test_the_cells_own_spread_widens_the_limit_when_it_exceeds_the_floor(self):
        """A cell whose own layouts spread wider than the pooled floor is judged against its own spread."""
        num, den = [10.25 * f for f in (1.03, 1.0, 0.97)], [10.0 * f for f in (1.03, 1.0, 0.97)]
        cell = only(gate(layouts(num, den), floor_of(0.001)))
        own = math.sqrt(sum(math.log(f) ** 2 for f in (1.03, 1.0, 0.97)) / 2
                        - 3 * (sum(math.log(f) for f in (1.03, 1.0, 0.97)) / 3) ** 2 / 2)
        self.assertAlmostEqual(cell.spread, own, places=6)
        self.assertEqual(cell.outcome, "inside-floor")

    def test_no_floor_licenses_more_than_the_cap(self):
        """However wide the floor, a layout-averaged ratio over 1.05 fails."""
        cell = only(gate(layouts([10.6] * 3, [10.0] * 3), floor_of(0.05)))
        self.assertEqual(cell.limit, 1.05)
        self.assertEqual(cell.outcome, "fail")

    def test_a_layout_read_needs_nine_repetitions_holding_every_arm(self):
        """Eight full repetitions do not decide a cell: it stays due."""
        records = screen(1.03) + layouts([10.3] * 3, [10.0] * 3, reps=8)
        self.assertEqual(only(gate(records, floor_of(0.008))).outcome, "due")
        flagged = screen(1.03) + layouts([10.3] * 3, [10.0] * 3)
        flagged[-1]["flagged"] = True
        self.assertEqual(only(gate(flagged, floor_of(0.008))).outcome, "due")

    def test_a_layout_read_short_of_nine_repetitions_is_due_not_screened(self):
        """#2658: a cell holding layout repetitions but fewer than nine full ones stays due; the
        layout job's l0 pairs must not pool with the screen's and pass it on the default links."""
        records = screen(1.003) + layouts([10.0, 10.05, 9.97], [10.0, 10.05, 9.97], reps=8)
        result = gate(records, floor_of(0.008))
        cell = only(result)
        self.assertEqual((cell.outcome, cell.stage), ("due", "layout"))
        self.assertEqual(result.status, 2)
        self.assertEqual(gp.due(result), [f"{ROW}:8"])

    def test_a_layout_read_without_a_floor_for_its_count_is_unreadable(self):
        """A layout read at a worker count the floor file does not hold cannot be decided."""
        with self.assertRaises(gp.Unreadable):
            gate(layouts([10.3] * 3, [10.0] * 3), floor_of(0.008, workers=32))

    def test_a_layout_read_decides_a_cell_the_screen_would_pass(self):
        """A cell declared straight into a layout read is decided by it, whatever its default links read."""
        cell = only(gate(layouts([10.7, 10.6, 10.6], [10.0] * 3), floor_of(0.008)))
        self.assertEqual((cell.outcome, cell.stage), ("fail", "layout"))


class SetGate(unittest.TestCase):
    def rows(self, ratio, n=24):
        out = []
        for i in range(n):
            out += screen(ratio, row=f"r{i}")
        return out

    def test_a_shift_every_cell_passes_alone_fails_the_set(self):
        """Twenty-four cells at 1.012 each pass and their geometric mean is over 1.01: the set fails."""
        result = gate(self.rows(1.012))
        self.assertTrue(all(c.outcome == "pass" for c in result.cells))
        self.assertEqual(result.sets[8].outcome, "fail")
        self.assertAlmostEqual(result.sets[8].mean, 1.012, places=6)
        self.assertEqual(result.status, 1)

    def test_a_clean_set_passes(self):
        """Twenty-four cells at 1.00 pass and so does their set."""
        result = gate(self.rows(1.0))
        self.assertEqual(result.sets[8].outcome, "pass")
        self.assertEqual(result.status, 0)

    def test_the_set_waits_for_its_due_cells(self):
        """A set with a cell still due is not scored, and the read is incomplete."""
        result = gate(self.rows(1.0, n=3) + screen(1.03))
        self.assertEqual(result.sets[8].outcome, "due")
        self.assertEqual(result.status, 2)

    def test_a_failing_cell_outranks_an_incomplete_read(self):
        """One failing cell beside a due cell reports the failure."""
        records = screen(1.03, row="due") + layouts([10.8] * 3, [10.0] * 3, row="bad")
        self.assertEqual(gate(records, floor_of(0.008)).status, 1)


class Undecided(unittest.TestCase):
    def test_a_layout_read_with_no_floor_given_is_undecided_not_passed(self):
        """Without a floor a cell holding a layout read is left undecided, and the read's status is 2."""
        result = gp.gate(layouts([10.3] * 3, [10.0] * 3), "final", "z0", None)
        self.assertEqual(only(result).outcome, "read")
        self.assertEqual(result.status, 2)


class Manifest(unittest.TestCase):
    TREES = {"z0": "a" * 64, "final": "b" * 64}

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        d = pathlib.Path(self.dir.name)
        self.store = d / "store"
        self.builds = {}
        for tree, fill in self.TREES.items():
            layouts = {f"l{i}": fill[:-1] + str(i) for i in range(3)}
            for digest in layouts.values():
                (self.store / "sha256" / digest).mkdir(parents=True)
                (self.store / "sha256" / digest / "m34_matrix").write_text("")
            path = d / f"build-{tree}.json"
            path.write_text(json.dumps(dict(tree=tree, commit=fill[:40], sha256=layouts["l0"], layouts=layouts,
                                            recipe="git archive {} | tar -x; cargo build")))
            self.builds[tree] = path

    def tearDown(self):
        self.dir.cleanup()

    def make(self, job, trees, **kw):
        return gp.manifest(job, {t: gp.read_build(self.builds[t]) for t in trees}, agent="a", issue=2590,
                           store=self.store, **kw)

    def test_floor_reads_every_layout_of_one_tree_on_the_guard_rows(self):
        """`floor` reads the three layouts of one tree on the 24 guard rows, three repetitions, arms `guard-<tree>.l<N>`."""
        m = self.make("floor", ["z0"], workers=[8], mode="dev")
        self.assertEqual([a["name"] for a in m["arms"]], ["guard-z0.l0", "guard-z0.l1", "guard-z0.l2"])
        self.assertEqual(m["arms"][1]["sha256"], "a" * 63 + "1")
        self.assertEqual(m["arms"][1]["binary"], str(self.store / "sha256" / ("a" * 63 + "1") / "m34_matrix"))
        self.assertEqual(len(m["instances"]), 24)
        self.assertEqual(m["arms"][0]["workers"], [8])
        self.assertEqual((m["run"]["repetitions"], m["run"]["interleave"], m["mode"]), (3, "rotate", "dev"))
        self.assertEqual(m["context"]["issue"], 2590)

    def test_a_floor_is_one_tree(self):
        """A floor of two trees is refused: it is the spread of one tree's links."""
        with self.assertRaises(gp.Unreadable):
            self.make("floor", ["z0", "final"], workers=[8])

    def test_screen_reads_the_default_links_of_two_trees(self):
        """`screen` reads `l0` of the tree and the baseline on the guard rows at 1, 8 and 32 workers, three pairs."""
        m = self.make("screen", ["z0", "final"])
        self.assertEqual([a["name"] for a in m["arms"]], ["guard-z0", "guard-final"])
        self.assertEqual(m["arms"][1]["sha256"], "b" * 63 + "0")
        self.assertEqual(m["run"]["workers"], [1, 8, 32])
        self.assertEqual(m["run"]["repetitions"], 3)

    def test_layout_reads_six_arms_on_the_cells_named_one_group_a_worker_count(self):
        """`layout` reads every layout of both trees, nine repetitions, on the cells given, one group a worker count."""
        m = self.make("layout", ["z0", "final"], cells=[("babybear/katsura-13", 8), ("babybear/eco-12", 32)])
        names = [a["name"] for a in m["arms"]]
        self.assertEqual(len(names), 12)
        self.assertIn("guard8-final.l2", names)
        by = {a["name"]: a for a in m["arms"]}
        self.assertEqual((by["guard8-z0.l1"]["workers"], by["guard8-z0.l1"]["instances"]), ([8], ["babybear/katsura-13"]))
        self.assertEqual(by["guard32-z0.l0"]["instances"], ["babybear/eco-12"])
        self.assertEqual(m["run"]["repetitions"], 9)
        self.assertTrue(all(gp.parse_arm(n) for n in names))

    def test_a_row_that_is_not_a_guard_row_is_refused(self):
        """A layout read on a row outside the guard set is refused."""
        with self.assertRaises(gp.Unreadable):
            self.make("layout", ["z0", "final"], cells=[("babybear/not-a-row", 8)])

    def test_a_layout_missing_from_the_store_is_refused(self):
        """An arm whose binary is not in the pinned store is refused, not written."""
        (self.store / "sha256" / ("b" * 63 + "2") / "m34_matrix").unlink()
        with self.assertRaises(gp.Unreadable):
            self.make("layout", ["z0", "final"], cells=[("babybear/katsura-13", 8)])

    def test_the_wall_budget_covers_the_estimate(self):
        """The job's aggregate wall is at least the summed M46 attempt walls of its cells plus one attempt cap."""
        m = self.make("floor", ["z0"], workers=[8])
        self.assertGreater(m["run"]["limits"]["aggregate_wall_seconds"], 9 * 85 + 330)


class Build(unittest.TestCase):
    NM = ("0000000000001000 0000000000000010 T alpha\n"
          "0000000000001010 0000000000000020 t beta\n"
          "0000000000001030 0000000000000008 T gamma\n"
          "0000000000004000 0000000000000100 D table\n")

    def test_layout_commands(self):
        """Layout 0 is the plain release build; layout N adds only a seeded section shuffle to the example's link."""
        l0 = gp.build_command(0, "m34_matrix", jobs=24)
        self.assertEqual(l0, ["cargo", "build", "--release", "--locked", "-j24", "--example", "m34_matrix"])
        l2 = gp.build_command(2, "m34_matrix", jobs=24)
        self.assertEqual(l2, ["cargo", "rustc", "--release", "--locked", "-j24", "--example", "m34_matrix", "--",
                              "-C", "link-arg=-Wl,--shuffle-sections=.text*=2"])

    def test_a_relink_has_the_same_functions_in_another_order(self):
        """Two links of one compile define the same functions at the same sizes; a shuffled one orders them differently."""
        shuffled = ("0000000000001000 0000000000000008 T gamma\n"
                    "0000000000001010 0000000000000010 T alpha\n"
                    "0000000000001020 0000000000000020 t beta\n"
                    "0000000000004000 0000000000000100 D table\n")
        self.assertIsNone(gp.relink_problem(self.NM, shuffled))

    def test_a_relink_that_changed_a_function_is_refused(self):
        """A function whose size differs means the two binaries are not one compile."""
        other = self.NM.replace("0000000000000020 t beta", "0000000000000024 t beta")
        self.assertIn("beta", gp.relink_problem(self.NM, other))

    def test_a_relink_in_the_same_order_is_refused(self):
        """A variant whose functions sit in the default order was not shuffled."""
        self.assertIn("order", gp.relink_problem(self.NM, self.NM))

    def test_a_binary_without_symbols_is_refused(self):
        """With no function symbols there is nothing to compare, which is a refusal and not a pass."""
        self.assertIn("no function symbols", gp.relink_problem("", ""))


class Cli(unittest.TestCase):
    def run_tool(self, *args):
        return subprocess.run([sys.executable, str(TOOL), *map(str, args)], capture_output=True, text=True)

    def write(self, directory, name, records):
        path = pathlib.Path(directory) / name
        with gzip.open(path, "wt") as handle:
            for r in records:
                handle.write(json.dumps(r) + "\n")
        return path

    def test_gate_statuses(self):
        """`gate` exits 0 when every cell and set passes, 1 on a failure, 2 when a read is still owed or missing."""
        with tempfile.TemporaryDirectory() as d:
            floor = pathlib.Path(d) / "floor.json"
            gp.write_floors(floor_of(0.008), floor)
            ok = self.write(d, "ok.jsonl.gz", screen(1.0))
            done = self.run_tool("gate", ok, "--num", "final", "--den", "z0", "--floor", floor)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn("| `babybear/katsura-13` | 8 |", done.stdout)
            bad = self.write(d, "bad.jsonl.gz", layouts([10.8] * 3, [10.0] * 3))
            self.assertEqual(self.run_tool("gate", bad, "--num", "final", "--den", "z0", "--floor", floor).returncode, 1)
            owed = self.write(d, "owed.jsonl.gz", screen(1.03))
            self.assertEqual(self.run_tool("gate", owed, "--num", "final", "--den", "z0", "--floor", floor).returncode, 2)
            self.assertEqual(self.run_tool("gate", pathlib.Path(d) / "absent.jsonl.gz", "--num", "final", "--den", "z0",
                                           "--floor", floor).returncode, 2)
            empty = self.write(d, "empty.jsonl.gz", [])
            self.assertEqual(self.run_tool("gate", empty, "--num", "final", "--den", "z0", "--floor", floor).returncode, 2)

    def test_gate_pools_several_record_files(self):
        """The screen's records and the layout read's are given together and decide one cell."""
        with tempfile.TemporaryDirectory() as d:
            floor = pathlib.Path(d) / "floor.json"
            gp.write_floors(floor_of(0.008), floor)
            a = self.write(d, "a.jsonl.gz", screen(1.03))
            b = self.write(d, "b.jsonl.gz", layouts([10.3, 10.0, 9.95], [10.0] * 3))
            done = self.run_tool("gate", a, b, "--num", "final", "--den", "z0", "--floor", floor)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn("layout-move", done.stdout)

    def test_due_statuses(self):
        """`due` prints ROW:WORKERS cells and exits 0, exits 1 when none is due, and 2 when it cannot read."""
        with tempfile.TemporaryDirectory() as d:
            owed = self.write(d, "owed.jsonl.gz", screen(1.03) + screen(1.0, row="r"))
            done = self.run_tool("due", owed, "--num", "final", "--den", "z0")
            self.assertEqual((done.returncode, done.stdout.strip()), (0, f"{ROW}:8"))
            none = self.write(d, "none.jsonl.gz", screen(1.0))
            self.assertEqual(self.run_tool("due", none, "--num", "final", "--den", "z0").returncode, 1)
            self.assertEqual(self.run_tool("due", pathlib.Path(d) / "absent", "--num", "final", "--den", "z0").returncode, 2)

    def test_manifest_statuses(self):
        """`manifest` prints a bench-job manifest and exits 0, and exits 2 on a build file it cannot read."""
        with tempfile.TemporaryDirectory() as d:
            store = pathlib.Path(d) / "store"
            layouts = {f"l{i}": "c" * 63 + str(i) for i in range(3)}
            for digest in layouts.values():
                (store / "sha256" / digest).mkdir(parents=True)
                (store / "sha256" / digest / "m34_matrix").write_text("")
            build = pathlib.Path(d) / "build-z0.json"
            build.write_text(json.dumps(dict(tree="z0", commit="c" * 40, sha256=layouts["l0"], layouts=layouts,
                                             recipe="r")))
            env = dict(os.environ, ZEEBRA_PINNED_STORE=str(store))
            done = subprocess.run([sys.executable, str(TOOL), "manifest", "floor", "--build", build, "--workers", "8",
                                   "--agent", "a", "--issue", "2590", "--mode", "dev"],
                                  capture_output=True, text=True, env=env)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertEqual(json.loads(done.stdout)["schema"], "bench-job-manifest-v1")
            missing = subprocess.run([sys.executable, str(TOOL), "manifest", "floor", "--build",
                                      pathlib.Path(d) / "absent.json", "--agent", "a", "--issue", "2590"],
                                     capture_output=True, text=True, env=env)
            self.assertEqual(missing.returncode, 2)

    def test_floor_statuses(self):
        """`floor` writes the file and exits 0, and exits 2 when a row cannot give a spread."""
        with tempfile.TemporaryDirectory() as d:
            records = [rec(f"guard-z0.l{i}", k, 5.0 + 0.01 * i) for k in range(3) for i in range(3)]
            good = self.write(d, "good.jsonl.gz", records)
            out = pathlib.Path(d) / "floor.json"
            done = self.run_tool("floor", good, "--tree", "z0", "--out", out)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn(8, gp.read_floors(out))
            short = self.write(d, "short.jsonl.gz", records[:6])
            self.assertEqual(self.run_tool("floor", short, "--tree", "z0", "--out", out).returncode, 2)


if __name__ == "__main__":
    unittest.main()
