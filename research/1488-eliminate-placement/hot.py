"""Lines of a `perf annotate --stdio` listing, for its N-th symbol (0 is the hottest).

usage: hot.py LISTING N                    instructions at or over 0.4% of the symbol's samples
       hot.py LISTING N LO HI              every instruction with LO <= address <= HI (hex)
"""
import re
import sys

LINE = re.compile(r"^\s*([0-9.]+)\s+:\s+([0-9a-f]+):\s+(.*)$")


def main(path, nth, lo=None, hi=None):
    inside, seen = False, -1
    for raw in open(path, errors="replace"):
        if "Percent" in raw and "Source code" in raw:
            seen += 1
            inside = seen == int(nth)
            continue
        m = LINE.match(raw)
        if not inside or not m:
            continue
        percent, address, text = float(m[1]), int(m[2], 16), m[3]
        text = re.sub(r"<.*", "<…>", text).strip()
        wanted = percent >= 0.4 if lo is None else int(lo, 16) <= address <= int(hi, 16)
        if wanted:
            print(f"{percent:6.2f}  {address:x} (+{address % 64:02x})  {text}")


if __name__ == "__main__":
    main(*sys.argv[1:])
