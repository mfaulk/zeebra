#!/usr/bin/env python3
"""#2628: the guard screen's one re-read, and the stage split of its due row, from jobs/screen.json.

    reread.py --agent ID > jobs/reread.json

Arms `guard-z0` and `guard-cand` keep the screen's command line and read again the cells the
screen left short (fewer than three clean pairs) and the one it left due,
`babybear/mq-full-11-s0` at 8 and 32 workers. Arms `mqst-z0` and `mqst-cand` read that row with
`--stages`, so the engine's select and setup clocks say whether the two maps cost it anything.
Nine repetitions, rotated, in dev mode on the screen's placement.
"""
import argparse
import copy
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
SHORT = ['babybear/eco-12', 'babybear/gen-chandrasekhar-h-11', 'babybear/katsura-12', 'w59/eco-12',
         'w59/gen-chandrasekhar-h-11']
DUE = 'babybear/mq-full-11-s0'


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--agent', required=True)
    a = p.parse_args()
    screen = json.loads((HERE / 'jobs' / 'screen.json').read_text())
    arms = []
    for arm in screen['arms']:
        tree = arm['name'].split('-', 1)[1]
        short = dict(copy.deepcopy(arm), workers=[32], instances=SHORT)
        due = dict(copy.deepcopy(arm), name=f'guard8-{tree}', workers=[8, 32], instances=[DUE])
        staged = dict(copy.deepcopy(arm), name=f'mqst-{tree}', workers=[8, 32], instances=[DUE],
                      argv=arm['argv'] + ['--stages'])
        arms += [short, due, staged]
    instances = [i for i in screen['instances'] if i['name'] in SHORT + [DUE]]
    run = dict(screen['run'], repetitions=9, workers=[8, 32])
    run['limits'] = dict(run['limits'], aggregate_wall_seconds=1500)
    print(json.dumps(dict(screen, arms=arms, instances=instances, run=run,
                          context=dict(screen['context'], agent=a.agent, job='guard-reread-cand')), indent=1))


if __name__ == '__main__':
    main()
