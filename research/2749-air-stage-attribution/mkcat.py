import sys, json
sys.path.insert(0, 'tools')
import air_chain_corpus, campaign_record
air_chain_corpus.HEIGHTS = tuple(range(1, 9))
S = sys.argv[1]
for h in map(int, sys.argv[2:]):
    # the width check in record() is 16 + 298h, which holds past 4
    r = air_chain_corpus.record(h, f'{S}/target/release/examples/air_chain', f'{S}/air8', campaign_record.head())
    json.dump([r], open(f'{S}/inputs/chain{h}.json', 'w'))
    print(h, r['normalized_input_digest'][:8], len(r['equations']))
