"""#1800: Chandrasekhar-H N at GF(65521) in msolve's format, as #1351's panel writes it.

    python3 inputs.py OUT_DIR [N ...]     # default 11 12; run from anywhere in the checkout

Dense MQ-12 and Katsura-9 come from `m33_qualify --field gf65521 --name mq-full-12-s0
--input-only` (and `katsura-9`): variables on line 1, the modulus on line 2, the generators joined
by ",\\n" (the README has the commands).
"""
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'tools'))
sys.path.insert(0, os.path.join(ROOT, 'research/1351-small-prime-panel'))
os.chdir(ROOT)
import campaign_manifest as cm  # noqa: E402
import panel  # noqa: E402

out = sys.argv[1]
for n in [int(x) for x in sys.argv[2:]] or (11, 12):
    record = cm.chandrasekhar_record(dict(kind='chandrasekhar-h', n=n, c=[51, 50], field='gf65521',
                                          characteristic='65521'))
    with open(os.path.join(out, f'chandrasekhar-h-{n}.ms'), 'w') as handle:
        handle.write(panel.ms_text(record))
