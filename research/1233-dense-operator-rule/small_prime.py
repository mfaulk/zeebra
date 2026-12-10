#!/usr/bin/env python3
"""The three `lex_pipeline` conversion arms at p = 65537, for #1017's bench-host step 1 (#1233).

    small_prime.py --pipeline BIN --out FILE.jsonl FAMILY...

Each FAMILY (`katsura-11`, `pquad-10-1`) runs `--arm classical`, `wiedemann` and `adaptive` at 16
workers under `--budget lifted`, confined with `taskset` to CPUs 8-23 and not reserved: development
figures. The Wiedemann sequence is on one thread, which is `FglmOptions::recommended()`. One line
per run is appended to FILE and a summary line printed: seconds by stage and the counts.
"""
import argparse
import json
import os
import subprocess


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--pipeline', required=True)
    p.add_argument('--out', required=True)
    p.add_argument('families', nargs='+')
    a = p.parse_args()
    for family in a.families:
        for arm in ('classical', 'wiedemann', 'adaptive'):
            argv = [a.pipeline, '--family', family, '--arm', arm, '--workers', '16',
                    '--budget', 'lifted']
            load = os.getloadavg()[0]
            out = subprocess.run(['taskset', '-c', '8-23'] + argv, capture_output=True, text=True)
            reply = json.loads(out.stdout)
            with open(a.out, 'a') as f:
                f.write(json.dumps(dict(family=family, arm=arm, argv=argv[1:], load_before=load,
                                        reply=reply)) + '\n')
            s = reply.get('fglm') or reply
            ms = {k[:-3]: round(s[k] / 1e6, 1) for k in
                  ('operator_ns', 'sequence_ns', 'certificate_ns', 'classical_walk_ns') if k in s}
            print(family, arm, s.get('route'), s.get('fallback'), s.get('dimension'),
                  'conversion_ms', round(reply.get('conversion_ns', 0) / 1e6, 1), ms,
                  'cells', s.get('operator_cells'), 'R', s.get('span_row_operations'),
                  'nf', s.get('normal_form_calls'), flush=True)


if __name__ == '__main__':
    main()
