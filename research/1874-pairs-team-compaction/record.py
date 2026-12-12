import json
import re
import sys

label, workers, rid, rc, cpus, out, err, extra = sys.argv[1:]
text = open(out).read().strip()
errtext = open(err).read()
try:
    reply = json.loads(text.splitlines()[-1]) if text else None
except ValueError:
    reply = text[-2000:]
rss = re.search(r'Maximum resident set size \(kbytes\): (\d+)', errtext)
count = re.search(r'compaction-count \[([0-9,]+)\]', errtext)
print(json.dumps(dict(
    label=label, workers=int(workers), id=rid, rc=int(rc), cpus=cpus, args=extra,
    rss_kb=int(rss.group(1)) if rss else 0,
    count=[int(x) for x in count.group(1).split(',')] if count else None,
    reply=reply)))
