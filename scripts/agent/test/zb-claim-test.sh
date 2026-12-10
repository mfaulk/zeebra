#!/usr/bin/env bash
# Unit tests for the pure, network-free half of zb-claim.sh.
#
# Only the parsing and lease-arithmetic functions are covered here. The
# subcommands that call `gh` are not: they are thin wrappers whose failure modes
# are the API's, and a test that mocked `gh` would pin the mock rather than the
# behaviour.
set -uo pipefail

LIB="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)/zb-claim.sh"
# shellcheck source=../zb-claim.sh
. "$LIB"

pass=0 fail=0

check() { # <label> <expected> <actual>
  if [ "$2" = "$3" ]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    printf 'FAIL  %s\n  expected: %q\n  actual:   %q\n' "$1" "$2" "$3" >&2
  fi
}

check_rc() { # <label> <expected-rc> <actual-rc>
  if [ "$2" -eq "$3" ]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    printf 'FAIL  %s\n  expected rc: %s\n  actual rc:   %s\n' "$1" "$2" "$3" >&2
  fi
}

marker() { # <agent> <at> <until>
  printf '<!-- zb-claim agent="%s" at="%s" until="%s" -->' "$1" "$2" "$3"
}

# A marker in the post-#325 format, which also records the claim token.
marker_tok() { # <agent> <token> <at> <until>
  printf '<!-- zb-claim agent="%s" token="%s" at="%s" until="%s" -->' "$1" "$2" "$3" "$4"
}

# --- zb_parse_claims -------------------------------------------------------

# A single claim marker in one comment yields one agent/at/until row.
one=$(jq -n --arg b "🔒 Claimed. $(marker alpha@feat/x 2026-01-01T00:00:00Z 2026-01-01T04:00:00Z)" '[$b]' \
  | zb_parse_claims)
check "parse: single marker, tokenless, reads as token -" \
  "$(printf 'alpha@feat/x\t2026-01-01T00:00:00Z\t2026-01-01T04:00:00Z\t-')" "$one"

# Comments carrying no marker contribute no rows, and the read still succeeds.
none=$(jq -n '["just a normal comment", "another one"]' | zb_parse_claims)
rc=$?
check "parse: no markers is empty" "" "$none"
check_rc "parse: no markers returns 1" 1 "$rc"

# Multiple markers across comments are emitted in document order.
multi=$(jq -n \
  --arg a "$(marker alpha@a 2026-01-01T00:00:00Z 2026-01-01T04:00:00Z)" \
  --arg b "$(marker beta@b 2026-01-01T01:00:00Z 2026-01-01T05:00:00Z)" \
  '[$a, $b]' | zb_parse_claims)
check "parse: two markers, document order" \
  "$(printf 'alpha@a\t2026-01-01T00:00:00Z\t2026-01-01T04:00:00Z\t-\nbeta@b\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\t-')" \
  "$multi"

# Two markers inside one comment body are both extracted.
twoinone=$(jq -n --arg b "$(marker alpha@a 2026-01-01T00:00:00Z 2026-01-01T04:00:00Z) and $(marker beta@b 2026-01-01T02:00:00Z 2026-01-01T06:00:00Z)" '[$b]' \
  | zb_parse_claims)
check "parse: two markers in one body" \
  "$(printf 'alpha@a\t2026-01-01T00:00:00Z\t2026-01-01T04:00:00Z\t-\nbeta@b\t2026-01-01T02:00:00Z\t2026-01-01T06:00:00Z\t-')" \
  "$twoinone"

# Malformed input that is not a JSON array is an UNREADABLE read, not an empty one.
printf 'not json' | zb_parse_claims >/dev/null 2>&1
check_rc "parse: non-JSON input returns 2 (unreadable), not 1 (empty)" 2 $?

# A JSON object rather than an array is likewise unreadable.
printf '{"message":"Bad credentials"}' | zb_parse_claims >/dev/null 2>&1
check_rc "parse: JSON object returns 2" 2 $?

# --- zb_newest_claim / zb_earliest_claim -----------------------------------

rows=$(printf 'alpha@a\t2026-01-01T03:00:00Z\t2026-01-01T07:00:00Z\nbeta@b\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\n')

# The newest claim is the one with the greatest at=, regardless of input order.
check "newest: greatest at= wins" \
  "$(printf 'alpha@a\t2026-01-01T03:00:00Z\t2026-01-01T07:00:00Z')" \
  "$(printf '%s' "$rows" | zb_newest_claim)"

# The race winner is the EARLIEST at=, which is how two agents racing resolve.
check "earliest: least at= wins the race" \
  "$(printf 'beta@b\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z')" \
  "$(printf '%s' "$rows" | zb_earliest_claim)"

# With no rows at all there is no claim to report.
printf '' | zb_newest_claim >/dev/null 2>&1
check_rc "newest: empty input returns 1" 1 $?

# --- zb_lease_state --------------------------------------------------------

# --- portable date arithmetic (#1023) --------------------------------------
# BSD date on macOS has no `-d`; every conversion goes through these helpers,
# so the same assertions hold on GNU and BSD hosts.

check "date: ISO to epoch" 1767225600 "$(zb_iso_to_epoch 2026-01-01T00:00:00Z)"
check "date: ISO to epoch is UTC in summer too" 1782907200 \
  "$(zb_iso_to_epoch 2026-07-01T12:00:00Z)"
check "date: epoch to ISO" 2026-01-01T06:00:00Z "$(zb_epoch_to_iso 1767247200)"
check "date: shift forward" 2026-01-01T10:00:00Z "$(zb_iso_shift 2026-01-01T06:00:00Z 14400)"
check "date: shift backward across midnight" 2025-12-31T22:00:00Z \
  "$(zb_iso_shift 2026-01-01T02:00:00Z -14400)"

for bad in "" not-a-date 2026-01-01T00:00:00 2026-13-45T00:00:00Z "2026-01-01 00:00:00Z"; do
  rc=0; out="$(zb_iso_to_epoch "$bad" 2>/dev/null)" || rc=$?
  check_rc "date: '$bad' is rejected" 1 "$rc"
  check "date: '$bad' prints nothing" "" "$out"
done
rc=0; zb_iso_shift not-a-date 60 >/dev/null 2>&1 || rc=$?
check_rc "date: shifting an unparseable time fails" 1 "$rc"
rc=0; zb_epoch_to_iso abc >/dev/null 2>&1 || rc=$?
check_rc "date: a non-numeric epoch is rejected" 1 "$rc"

# zb_until is what a claim writes as until=; an empty value made fresh claims
# read as stale on macOS. It must parse, and lie one lease after zb_now.
u="$(zb_until)"; n="$(zb_now)"
rc=0; ue="$(zb_iso_to_epoch "$u")" || rc=$?
check_rc "date: zb_until produces a parseable time" 0 "$rc"
ne="$(zb_iso_to_epoch "$n")"
d=$(( ${ue:-0} - ${ne:-0} ))
if [ "$d" -ge $((ZB_LEASE_SECONDS - 2)) ] && [ "$d" -le "$ZB_LEASE_SECONDS" ]; then
  pass=$((pass + 1))
else
  fail=$((fail + 1)); printf 'FAIL  date: zb_until is one lease after zb_now (got %ss)\n' "$d" >&2
fi

# A marker whose times do not parse is refused before anything is posted.
check_rc "marker times: valid pair accepted" 0 \
  "$(zb_marker_times_ok 2026-01-01T00:00:00Z 2026-01-01T04:00:00Z; echo $?)"
check_rc "marker times: empty until= refused" 1 \
  "$(zb_marker_times_ok 2026-01-01T00:00:00Z "" 2>/dev/null; echo $?)"
check_rc "marker times: until= not after at= refused" 1 \
  "$(zb_marker_times_ok 2026-01-01T04:00:00Z 2026-01-01T04:00:00Z 2>/dev/null; echo $?)"

# --- gh error hints ---------------------------------------------------------

check "hint: a missing project scope names the fix" \
  "zb-claim: the gh token lacks the project scope; run: gh auth refresh -s project" \
  "$(zb_gh_error_hint "GraphQL: Your token has not been granted the required scopes to execute this query. The 'projectV2' field requires one of the following scopes: ['read:project']")"
check "hint: other errors get no hint" "" "$(zb_gh_error_hint "HTTP 502: Bad Gateway")"

NOW=2026-01-01T06:00:00Z

# A lease whose until= is still in the future is live.
check "lease: future until= is live" live \
  "$(zb_lease_state 2026-01-01T08:00:00Z "$NOW" 0 -)"

# A lease whose until= has passed, with no PR and no recent commit, is stale.
check "lease: expired with no PR and no commits is stale" stale \
  "$(zb_lease_state 2026-01-01T04:00:00Z "$NOW" 0 -)"

# An open linked PR keeps the claim live even after until= has passed.
check "lease: open linked PR overrides expiry" live \
  "$(zb_lease_state 2026-01-01T04:00:00Z "$NOW" 1 -)"

# A commit pushed inside the lease window keeps an expired claim live.
recent=$(zb_iso_to_epoch 2026-01-01T05:00:00Z)
check "lease: recent branch commit overrides expiry" live \
  "$(zb_lease_state 2026-01-01T04:00:00Z "$NOW" 0 "$recent")"

# A commit older than the lease window does not rescue an expired claim.
old=$(zb_iso_to_epoch 2026-01-01T00:30:00Z)
check "lease: commit older than the window leaves it stale" stale \
  "$(zb_lease_state 2026-01-01T04:00:00Z "$NOW" 0 "$old")"

# The boundary is inclusive-of-future only: until= exactly now counts as expired.
check "lease: until= exactly now is stale" stale \
  "$(zb_lease_state "$NOW" "$NOW" 0 -)"

# An unparseable until= must not silently read as "live"; it is stale so the
# work can be reclaimed rather than stranded behind a corrupt marker.
check "lease: unparseable until= is stale" stale \
  "$(zb_lease_state "not-a-date" "$NOW" 0 -)"

# --- zb_agent_id -----------------------------------------------------------

# The agent id combines worktree basename and branch, which is what distinguishes
# two agents that commit as the same git user.
id="$(zb_agent_id)"
case "$id" in
  *@*) pass=$((pass + 1)) ;;
  *) fail=$((fail + 1)); printf 'FAIL  agent id lacks @: %q\n' "$id" >&2 ;;
esac

# --- zb_agent_token --------------------------------------------------------

IDENTITY_DIR="$(mktemp -d)"
trap 'rm -rf "$IDENTITY_DIR"' EXIT
export ZB_IDENTITY_FILE="$IDENTITY_DIR/zb-claim-identity"

# The token is minted on first use and then stable: it is what ownership is
# proved with, so a second read must not produce a second identity.
first="$(zb_agent_token)"
check "token: a second read returns the same token" "$first" "$(zb_agent_token)"
case "$first" in
  '' ) fail=$((fail + 1)); printf 'FAIL  token is empty\n' >&2 ;;
  *) pass=$((pass + 1)) ;;
esac

# A token stored with trailing whitespace reads back without it, so it still
# compares equal to the one written into a marker.
printf '  deadbeefcafe0001  \n' >"$ZB_IDENTITY_FILE"
check "token: surrounding whitespace is stripped" deadbeefcafe0001 "$(zb_agent_token)"

# --- zb_claim_is_ours ------------------------------------------------------

# The matching token wins even though the id has changed, which is the #325
# case: a branch rename must not orphan markers the agent already wrote.
check "ours: a matching token beats a changed id" token \
  "$(zb_claim_is_ours alpha@old-branch tok-1 alpha@new-branch tok-1)"

# A tokenless marker — every claim written before #325 — still resolves by id.
check "ours: a tokenless marker matches by id" id \
  "$(zb_claim_is_ours alpha@a - alpha@a tok-1)"

# A different agent's claim is not ours by either half.
zb_claim_is_ours beta@b tok-2 alpha@a tok-1
check_rc "ours: a different token and a different id is not ours" 1 $?

# Two tokenless markers from different ids stay distinct: the absent token must
# not read as a wildcard that matches everything.
zb_claim_is_ours beta@b - alpha@a -
check_rc "ours: absent tokens on both sides do not match each other" 1 $?

# --- zb_resolve_claim ------------------------------------------------------

CUTOFF=2026-01-01T00:00:00Z

# A claim written under one id is still held after the branch is renamed. This
# is the acceptance criterion of #325, and it fails against the old script,
# which compared the current id against the marker's and reported LOST RACE.
renamed="$(printf 'zb-a@feat/old\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\ttok-1\n')"
check "resolve: a renamed branch still holds its own claim" \
  "$(printf 'held\tzb-a@feat/old\ttoken')" \
  "$(printf '%s' "$renamed" | zb_resolve_claim zb-a@feat/new tok-1 "$CUTOFF")"
printf '%s' "$renamed" | zb_resolve_claim zb-a@feat/new tok-1 "$CUTOFF" >/dev/null
check_rc "resolve: a renamed branch exits 0, not 1" 0 $?

# The tiebreak is unchanged: against a genuinely competing claim the earliest
# at= still wins, and the token does not rescue a later claim.
contested="$(printf 'zb-b@feat/b\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\ttok-2\nzb-a@feat/old\t2026-01-01T02:00:00Z\t2026-01-01T06:00:00Z\ttok-1\n')"
check "resolve: an earlier competing claim still wins" \
  "$(printf 'lost\tzb-b@feat/b\t-')" \
  "$(printf '%s' "$contested" | zb_resolve_claim zb-a@feat/new tok-1 "$CUTOFF")"
printf '%s' "$contested" | zb_resolve_claim zb-a@feat/new tok-1 "$CUTOFF" >/dev/null
check_rc "resolve: losing the race still exits 1" 1 $?

# And winning it is still winning it, by the same earliest-at= rule.
check "resolve: our earlier claim beats a later competitor" \
  "$(printf 'held\tzb-a@feat/old\ttoken')" \
  "$(printf 'zb-a@feat/old\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\ttok-1\nzb-b@feat/b\t2026-01-01T02:00:00Z\t2026-01-01T06:00:00Z\ttok-2\n' \
     | zb_resolve_claim zb-a@feat/new tok-1 "$CUTOFF")"

# A claim older than the lease window is spent, not a holder: it must not win
# forever, which is why the window is applied before the tiebreak.
check "resolve: a claim older than the window is not a holder" \
  "$(printf 'none\t-\t-')" \
  "$(printf 'zb-a@feat/old\t2025-12-01T01:00:00Z\t2025-12-01T05:00:00Z\ttok-1\n' \
     | zb_resolve_claim zb-a@feat/new tok-1 "$CUTOFF")"

# A tokenless marker written by this very id still resolves as held, so claims
# made before #325 landed are not abandoned by the upgrade.
check "resolve: a pre-#325 marker is still held by its own id" \
  "$(printf 'held\tzb-a@feat/old\tid')" \
  "$(printf 'zb-a@feat/old\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\t-\n' \
     | zb_resolve_claim zb-a@feat/old tok-1 "$CUTOFF")"

# An issue claimed before #325 and heartbeaten after it, then renamed: the
# earliest live marker is the tokenless claim, so only the later heartbeat can
# prove the old id was ours. Without the alias step the agent loses a claim it
# demonstrably holds — the exact failure #325 reports, one marker further on.
legacy="$(printf 'zb-a@feat/old\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\t-\nzb-a@feat/old\t2026-01-01T02:00:00Z\t2026-01-01T06:00:00Z\ttok-1\n')"
check "resolve: a later token-bearing heartbeat proves the earlier tokenless claim" \
  "$(printf 'held\tzb-a@feat/old\talias')" \
  "$(printf '%s' "$legacy" | zb_resolve_claim zb-a@feat/new tok-1 "$CUTOFF")"

# The alias set is built only from markers carrying OUR token, so another
# agent's heartbeat cannot make its own earlier claim resolve as ours.
check "resolve: another agent's token builds no alias of ours" \
  "$(printf 'lost\tzb-b@feat/b\t-')" \
  "$(printf 'zb-b@feat/b\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\t-\nzb-b@feat/b\t2026-01-01T02:00:00Z\t2026-01-01T06:00:00Z\ttok-2\n' \
     | zb_resolve_claim zb-a@feat/new tok-1 "$CUTOFF")"

# An alias is only an alias inside the lease window: a spent marker of ours
# cannot vouch for an id, because the window is applied before anything else.
check "resolve: a marker outside the window builds no alias" \
  "$(printf 'lost\tzb-a@feat/old\t-')" \
  "$(printf 'zb-a@feat/old\t2025-11-01T02:00:00Z\t2025-11-01T06:00:00Z\ttok-1\nzb-a@feat/old\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\t-\n' \
     | zb_resolve_claim zb-a@feat/new tok-1 "$CUTOFF")"

# --- the marker round trip -------------------------------------------------

# A token-bearing marker parses into the fourth column, which is what connects
# the writer to the resolver.
tokrow=$(jq -n --arg b "🔒 Claimed. $(marker_tok alpha@feat/x tok-9 2026-01-01T00:00:00Z 2026-01-01T04:00:00Z)" '[$b]' \
  | zb_parse_claims)
check "parse: a token-bearing marker yields the token" \
  "$(printf 'alpha@feat/x\t2026-01-01T00:00:00Z\t2026-01-01T04:00:00Z\ttok-9')" "$tokrow"

# Mixed formats in one issue's comments both parse, in document order: an issue
# claimed before #325 and heartbeaten after it has one of each.
mixed=$(jq -n \
  --arg a "$(marker alpha@a 2026-01-01T00:00:00Z 2026-01-01T04:00:00Z)" \
  --arg b "$(marker_tok alpha@a tok-9 2026-01-01T01:00:00Z 2026-01-01T05:00:00Z)" \
  '[$a, $b]' | zb_parse_claims)
check "parse: tokenless and token-bearing markers coexist" \
  "$(printf 'alpha@a\t2026-01-01T00:00:00Z\t2026-01-01T04:00:00Z\t-\nalpha@a\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\ttok-9')" \
  "$mixed"

# --- pagination: zb_page_cursor --------------------------------------------

# One GraphQL response in the shape zb_orient's query returns, carrying only the
# pageInfo the cursor logic reads. $2 is JSON, so `null` and `"c1"` both work.
gql_page() { # <hasNextPage-json> <endCursor-json>
  jq -nc --argjson h "$1" --argjson c "$2" \
    '{data: {repository: {issues: {pageInfo: {hasNextPage: $h, endCursor: $c}, nodes: []}}}}'
}

# A page that reports more to come hands back the cursor to continue from.
cur="$(gql_page true '"c1"' | zb_page_cursor)"
check_rc "cursor: hasNextPage with a cursor exits 0" 0 $?
check "cursor: the endCursor is returned" c1 "$cur"

# The last page has no successor, which is genuinely empty rather than a failure.
gql_page false null | zb_page_cursor >/dev/null 2>&1
check_rc "cursor: hasNextPage false is 1 (the end), not 2" 1 $?

# The case #448 is about: more pages exist but nothing says where to resume, so
# the read is undecidable. Reporting "the end" here is exactly the silent
# truncation the issue reports, so this must be 2.
gql_page true null | zb_page_cursor >/dev/null 2>&1
check_rc "cursor: hasNextPage true with a null cursor is 2, not 1" 2 $?

# An empty endCursor string is no more resumable than a null one.
gql_page true '""' | zb_page_cursor >/dev/null 2>&1
check_rc "cursor: hasNextPage true with an empty cursor is 2" 2 $?

# A response with no pageInfo at all cannot be said to be complete.
printf '{"data":{"repository":{"issues":{"nodes":[]}}}}' | zb_page_cursor >/dev/null 2>&1
check_rc "cursor: a missing pageInfo is 2, not 1" 2 $?

# hasNextPage present but not a boolean is likewise undecidable.
gql_page '"yes"' '"c1"' | zb_page_cursor >/dev/null 2>&1
check_rc "cursor: a non-boolean hasNextPage is 2" 2 $?

# A read that produced nothing at exit 0 is the failure mode § 1 exists for.
printf '' | zb_page_cursor >/dev/null 2>&1
check_rc "cursor: empty input is 2" 2 $?

# Non-JSON input is unreadable, not the end of the list.
printf 'Bad credentials' | zb_page_cursor >/dev/null 2>&1
check_rc "cursor: non-JSON input is 2" 2 $?

# --- pagination: zb_merge_issue_pages --------------------------------------

# One issue node in the shape the orient query returns. Priority and Status are
# "-" for absent, which is how an issue on the board with no Priority set looks.
issue_node() { # <number> <title> <priority|-> <status|-> [label...]
  local n="$1" t="$2" p="$3" s="$4"
  shift 4
  jq -nc --argjson n "$n" --arg t "$t" --arg p "$p" --arg s "$s" \
    --argjson pn "$ZB_PROJECT_NUMBER" --args '
    { number: $n, title: $t,
      labels: {nodes: ($ARGS.positional | map({name: .}))},
      closedByPullRequestsReferences: {nodes: []},
      issueDependenciesSummary: {blockedBy: 0},
      projectItems: {nodes: [
        { project: {number: $pn},
          fieldValueByName: (if $p == "-" then null else {name: $p} end),
          s: (if $s == "-" then null else {name: $s} end) }]} }' "$@"
}

# The same node with a linked pull request in the given state.
with_linked_pr() { # <node-json> <OPEN|MERGED|CLOSED>
  printf '%s' "$1" | jq -c --arg s "$2" '.closedByPullRequestsReferences.nodes = [{state: $s}]'
}

# The same node with the given number of open blockers (GitHub's native blocked-by relationship).
with_open_blockers() { # <node-json> <count>
  printf '%s' "$1" | jq -c --argjson k "$2" '.issueDependenciesSummary.blockedBy = $k'
}

# One page of the paginated read: a compact JSON array of nodes on one line.
page_of() { printf '%s\n' "$@" | jq -sc .; }

p1="$(page_of "$(issue_node 58 'medium one' Medium Todo)" "$(issue_node 100 'low one' Low Todo)")"
p2="$(page_of "$(issue_node 447 'high one' High Todo)" "$(issue_node 448 'unset one' - Todo)")"

# The acceptance criterion of #448: issues that only exist on the second page
# appear in the queue, and ranking is applied across the merged pages rather
# than within each one — a High on page 2 outranks a Medium on page 1.
check "merge: two pages rank as one list" \
  "$(printf 'High\t#447\thigh one\nMedium\t#58\tmedium one\nLow\t#100\tlow one\n—\t#448\tunset one')" \
  "$(printf '%s\n%s\n' "$p1" "$p2" | zb_merge_issue_pages)"
printf '%s\n%s\n' "$p1" "$p2" | zb_merge_issue_pages >/dev/null
check_rc "merge: pages with work exit 0" 0 $?

# A single page still works, so the loop's last iteration needs no special case.
check "merge: one page alone ranks correctly" \
  "$(printf 'Medium\t#58\tmedium one\nLow\t#100\tlow one')" \
  "$(printf '%s\n' "$p1" | zb_merge_issue_pages)"

# The filter spans pages: a claimed, blocked or Done issue on any page is out.
filtered="$(page_of \
  "$(issue_node 200 'claimed' High Todo agent:claimed)" \
  "$(with_open_blockers "$(issue_node 201 'blocked' High Todo)" 2)" \
  "$(issue_node 202 'done' High Done)")"
printf '%s\n' "$filtered" | zb_merge_issue_pages >/dev/null 2>&1
check_rc "merge: claimed, blocked and Done issues leave nothing (1)" 1 $?

# Blocked means an open native blocker (#1810). The count is of open blockers only, so an issue
# whose blockers have all closed reads 0 and is listed again.
check "merge: an issue with no open blocker is listed" \
  "$(printf 'High\t#210\tblockers all closed')" \
  "$(page_of "$(with_open_blockers "$(issue_node 210 'blockers all closed' High Todo)" 0)" | zb_merge_issue_pages)"

# The retired `blocked` label blocks nothing: it cannot name a prerequisite or clear itself.
check "merge: the blocked label alone does not hide an issue" \
  "$(printf 'High\t#211\tlabel only')" \
  "$(page_of "$(issue_node 211 'label only' High Todo blocked)" | zb_merge_issue_pages)"

# A page whose nodes lack the dependency summary is unreadable, not a page of unblocked issues.
page_of "$(issue_node 212 'no summary' High Todo | jq -c 'del(.issueDependenciesSummary)')" \
  | zb_merge_issue_pages >/dev/null 2>&1
check_rc "merge: a node without its dependency summary is 2" 2 $?

# Pages that are structurally fine but contain no issues are genuinely empty.
printf '[]\n[]\n' | zb_merge_issue_pages >/dev/null 2>&1
check_rc "merge: empty pages are 1, not 2" 1 $?

# Cursor-paginated reads over a dataset that changes mid-walk can repeat a node;
# the queue must not list the same issue twice.
check "merge: a node repeated across pages is listed once" \
  "$(printf 'High\t#447\thigh one')" \
  "$(printf '%s\n%s\n' \
      "$(page_of "$(issue_node 447 'high one' High Todo)")" \
      "$(page_of "$(issue_node 447 'high one' High Todo)")" \
    | zb_merge_issue_pages)"

# No input at all is a failed read, never an empty queue.
printf '' | zb_merge_issue_pages >/dev/null 2>&1
check_rc "merge: no pages at all is 2" 2 $?

# A page that is not a JSON array is unreadable: silently skipping it would drop
# a whole page of issues, which is the defect being fixed.
printf '%s\n{"message":"Bad credentials"}\n' "$p1" | zb_merge_issue_pages >/dev/null 2>&1
check_rc "merge: a non-array page is 2, not a short list" 2 $?

# And non-JSON on any line fails the whole merge rather than part of it.
printf '%s\nnot json\n' "$p1" | zb_merge_issue_pages >/dev/null 2>&1
check_rc "merge: non-JSON on any page is 2" 2 $?


# --- orient: an open linked PR is a live claim ------------------------------

# §4 makes an open linked PR live unconditionally, and §6 tells the finishing
# agent to drop the label and leave the issue for the PR to close. Keying the
# queue on the label alone therefore re-offered finished work (#544).
check "merge: an issue with an open linked PR is not offered" "" \
  "$(printf '%s\n' "$(page_of "$(with_linked_pr "$(issue_node 149 'has an open PR' High Todo)" OPEN)")" \
     | zb_merge_issue_pages)"
printf '%s\n' "$(page_of "$(with_linked_pr "$(issue_node 149 'has an open PR' High Todo)" OPEN)")" \
  | zb_merge_issue_pages >/dev/null 2>&1
check_rc "merge: a queue emptied by an open PR is 1, not 2" 1 $?

# A merged or closed PR says nothing about liveness — the issue is either closed
# already or the attempt was abandoned, and in the latter case it must come back.
check "merge: a MERGED linked PR does not hide the issue" \
  "$(printf 'High\t#149\tabandoned attempt')" \
  "$(printf '%s\n' "$(page_of "$(with_linked_pr "$(issue_node 149 'abandoned attempt' High Todo)" MERGED)")" \
     | zb_merge_issue_pages)"
check "merge: a CLOSED linked PR does not hide the issue" \
  "$(printf 'High\t#149\tabandoned attempt')" \
  "$(printf '%s\n' "$(page_of "$(with_linked_pr "$(issue_node 149 'abandoned attempt' High Todo)" CLOSED)")" \
     | zb_merge_issue_pages)"

# One issue's open PR must not suppress its neighbours.
check "merge: only the PR-covered issue is withheld" \
  "$(printf 'High\t#447\tstill available')" \
  "$(printf '%s\n' "$(page_of \
        "$(with_linked_pr "$(issue_node 149 'has an open PR' High Todo)" OPEN)" \
        "$(issue_node 447 'still available' High Todo)")" \
     | zb_merge_issue_pages)"

# --- zb_parse_withdrawals --------------------------------------------------

withdrawal() { # <agent> <token> <at>
  printf '<!-- zb-withdraw agent="%s" token="%s" at="%s" -->' "$1" "$2" "$3"
}

# A withdrawal marker yields one agent/at/token row, token last as the resolver
# reads it.
one_w=$(jq -n --arg b "🚫 withdrawn. $(withdrawal zb-a@feat/x tok-1 2026-01-01T03:00:00Z)" '[$b]' \
  | zb_parse_withdrawals)
check "withdraw-parse: single marker" \
  "$(printf 'zb-a@feat/x\t2026-01-01T03:00:00Z\ttok-1')" "$one_w"

# Claim markers are not withdrawals, and vice versa: the two parsers must not
# read each other's markers, or a claim would retract itself.
jq -n --arg b "🔒 $(marker_tok zb-a@feat/x tok-1 2026-01-01T00:00:00Z 2026-01-01T04:00:00Z)" '[$b]' \
  | zb_parse_withdrawals >/dev/null 2>&1
check_rc "withdraw-parse: a claim marker is not a withdrawal" 1 $?
jq -n --arg b "🚫 $(withdrawal zb-a@feat/x tok-1 2026-01-01T03:00:00Z)" '[$b]' \
  | zb_parse_claims >/dev/null 2>&1
check_rc "withdraw-parse: a withdrawal marker is not a claim" 1 $?

# An unreadable body is status 2, never an empty withdrawal set — the same
# three-outcome rule the rest of the script keeps.
printf 'not json' | zb_parse_withdrawals >/dev/null 2>&1
check_rc "withdraw-parse: non-JSON input is 2, not 1" 2 $?

# --- zb_claim_is_withdrawn -------------------------------------------------

W_LATER="$(printf 'zb-a@feat/x\t2026-01-01T03:00:00Z\ttok-1\n')"

# A later withdrawal carrying the claim's token retracts it.
zb_claim_is_withdrawn zb-a@feat/x tok-1 2026-01-01T01:00:00Z "$W_LATER"
check_rc "withdrawn: a later withdrawal with our token retracts the claim" 0 $?

# An earlier withdrawal cannot retract a claim made after it, or a stale
# withdrawal would cancel every future claim from the same checkout.
zb_claim_is_withdrawn zb-a@feat/x tok-1 2026-01-01T05:00:00Z "$W_LATER"
check_rc "withdrawn: a withdrawal earlier than the claim retracts nothing" 1 $?

# A withdrawal at exactly the claim's instant is not strictly later.
zb_claim_is_withdrawn zb-a@feat/x tok-1 2026-01-01T03:00:00Z "$W_LATER"
check_rc "withdrawn: an equal timestamp is not strictly later" 1 $?

# Another agent's withdrawal cannot retract our claim. This is the property that
# keeps withdrawal from becoming a second way to break someone else's claim.
zb_claim_is_withdrawn zb-b@feat/y tok-2 2026-01-01T01:00:00Z "$W_LATER"
check_rc "withdrawn: a different token does not retract another agent's claim" 1 $?

# A tokenless claim is retracted by its own id, which is all a pre-token marker
# can be matched on — the same concession zb_claim_is_ours makes.
zb_claim_is_withdrawn zb-a@feat/x - 2026-01-01T01:00:00Z "$W_LATER"
check_rc "withdrawn: a tokenless claim is retracted by its own id" 0 $?

# But a tokenless claim under a different id is untouched.
zb_claim_is_withdrawn zb-b@feat/y - 2026-01-01T01:00:00Z "$W_LATER"
check_rc "withdrawn: a tokenless claim under another id is not retracted" 1 $?

# No withdrawals at all retracts nothing, and does not error.
zb_claim_is_withdrawn zb-a@feat/x tok-1 2026-01-01T01:00:00Z ""
check_rc "withdrawn: an empty withdrawal set retracts nothing" 1 $?

# --- zb_resolve_claim with withdrawals -------------------------------------

# The case the whole change exists for: we lost the race, withdrew, and the
# winner's claim is still theirs. Our withdrawal must not promote us.
lost_then_withdrawn="$(printf 'zb-b@feat/b\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\ttok-2\nzb-a@feat/a\t2026-01-01T02:00:00Z\t2026-01-01T06:00:00Z\ttok-1\n')"
check "resolve: our own withdrawal does not take the winner's claim" \
  "$(printf 'lost\tzb-b@feat/b\t-')" \
  "$(printf '%s' "$lost_then_withdrawn" \
     | zb_resolve_claim zb-a@feat/a tok-1 "$CUTOFF" "$(printf 'zb-a@feat/a\t2026-01-01T03:00:00Z\ttok-1\n')")"

# And from the winner's side, the loser's withdrawal leaves the winner holding
# it — the acceptance criterion of #544, asserted rather than argued.
check "resolve: the loser's withdrawal leaves the winner holding the claim" \
  "$(printf 'held\tzb-b@feat/b\ttoken')" \
  "$(printf '%s' "$lost_then_withdrawn" \
     | zb_resolve_claim zb-b@feat/b tok-2 "$CUTOFF" "$(printf 'zb-a@feat/a\t2026-01-01T03:00:00Z\ttok-1\n')")"

# A withdrawn earlier claim stops winning the tiebreak, so the next-earliest
# standing claim takes it. This is what makes withdrawal mean something.
check "resolve: withdrawing the earliest claim hands the race to the next" \
  "$(printf 'held\tzb-a@feat/a\ttoken')" \
  "$(printf 'zb-b@feat/b\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\ttok-2\nzb-a@feat/a\t2026-01-01T02:00:00Z\t2026-01-01T06:00:00Z\ttok-1\n' \
     | zb_resolve_claim zb-a@feat/a tok-1 "$CUTOFF" "$(printf 'zb-b@feat/b\t2026-01-01T03:00:00Z\ttok-2\n')")"

# Every standing claim withdrawn is the same as no claim: the issue is free.
check "resolve: withdrawing the only claim leaves the issue unclaimed" \
  "$(printf 'none\t-\t-')" \
  "$(printf 'zb-a@feat/a\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\ttok-1\n' \
     | zb_resolve_claim zb-a@feat/a tok-1 "$CUTOFF" "$(printf 'zb-a@feat/a\t2026-01-01T03:00:00Z\ttok-1\n')")"

# Omitting the withdrawal argument entirely is the pre-#544 behaviour, so every
# caller that does not read withdrawals is unaffected.
check "resolve: no withdrawal argument resolves exactly as before" \
  "$(printf 'held\tzb-a@feat/old\ttoken')" \
  "$(printf 'zb-a@feat/old\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\ttok-1\n' \
     | zb_resolve_claim zb-a@feat/new tok-1 "$CUTOFF")"

# A withdrawal by a later heartbeat's id, proved ours by the token, retracts the
# earlier tokenless claim it belongs to — the §3 alias case, withdrawn.
check "resolve: a withdrawal retracts the pre-token claim of the same id" \
  "$(printf 'none\t-\t-')" \
  "$(printf 'zb-a@feat/old\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\t-\n' \
     | zb_resolve_claim zb-a@feat/old tok-1 "$CUTOFF" "$(printf 'zb-a@feat/old\t2026-01-01T03:00:00Z\ttok-1\n')")"
# --- zb_claims_lease_state (#1074) -----------------------------------------

LS_NOW=2026-01-01T06:00:00Z
# The #1009 shape: A claimed and expired at 05:00; B claimed later, lost and withdrew.
LS_CLAIMS="$(printf 'zb-a@feat/x\t2026-01-01T01:00:00Z\t2026-01-01T05:00:00Z\ttok-a\nzb-b@feat/y\t2026-01-01T02:00:00Z\t2026-01-01T06:30:00Z\ttok-b\n')"
LS_W_B="$(printf 'zb-b@feat/y\t2026-01-01T02:05:00Z\ttok-b\n')"

# A withdrawn newest claim does not hold the lease open; the expired standing claim decides.
check "lease-state: a withdrawn newest claim is skipped, so the expired claim is stale" \
  stale "$(printf '%s\n' "$LS_CLAIMS" | zb_claims_lease_state "$LS_NOW" 0 "$LS_W_B")"

# Without the withdrawal the same markers are live, as before.
check "lease-state: with no withdrawals the newest unexpired claim is live" \
  live "$(printf '%s\n' "$LS_CLAIMS" | zb_claims_lease_state "$LS_NOW" 0 "")"

# A claim followed by a withdrawal from the same token, and nothing else, is stale.
check "lease-state: a lone claim withdrawn by its own token is stale" \
  stale "$(printf 'zb-b@feat/y\t2026-01-01T05:00:00Z\t2026-01-01T09:00:00Z\ttok-b\n' \
     | zb_claims_lease_state "$LS_NOW" 0 "$(printf 'zb-b@feat/y\t2026-01-01T05:10:00Z\ttok-b\n')")"

# An open PR keeps the issue live even when every claim is withdrawn.
check "lease-state: an open PR is live whatever the withdrawals" \
  live "$(printf 'zb-b@feat/y\t2026-01-01T05:00:00Z\t2026-01-01T09:00:00Z\ttok-b\n' \
     | zb_claims_lease_state "$LS_NOW" 1 "$(printf 'zb-b@feat/y\t2026-01-01T05:10:00Z\ttok-b\n')")"

# Another agent's withdrawal cannot retract a claim that carries a different token.
check "lease-state: a withdrawal under another token leaves the claim live" \
  live "$(printf 'zb-b@feat/y\t2026-01-01T05:00:00Z\t2026-01-01T09:00:00Z\ttok-b\n' \
     | zb_claims_lease_state "$LS_NOW" 0 "$(printf 'zb-b@feat/y\t2026-01-01T05:10:00Z\ttok-z\n')")"

# --- release --abandon writes a withdrawal (#1177) -------------------------

# The marker `withdraw` and `release --abandon` both post is the one the parser reads.
check "withdraw-marker: round-trips through the parser" \
  "$(printf 'zb-a@feat/x\t2026-01-01T03:00:00Z\ttok-1')" \
  "$(jq -n --arg b "$(zb_withdraw_marker zb-a@feat/x tok-1 2026-01-01T03:00:00Z)" '[$b]' | zb_parse_withdrawals)"

# The #1156 shape, end to end over comment bodies: A claims, then abandons; B claims
# afterwards. Before #1177 the abandon wrote nothing, A's lease stayed live, and B lost.
AB_NOW=2026-01-01T03:00:00Z
AB_BODIES="$(jq -n \
  --arg c1 "$(marker_tok zb-a@feat/x tok-a 2026-01-01T01:00:00Z 2026-01-01T05:00:00Z)" \
  --arg w1 "$(zb_abandon_comment zb-a@feat/x tok-a 2026-01-01T02:00:00Z)" \
  '[$c1, $w1]')"
AB_CLAIMS="$(printf '%s' "$AB_BODIES" | zb_parse_claims)"
AB_W="$(printf '%s' "$AB_BODIES" | zb_parse_withdrawals)"
check "abandon: the abandoned claim no longer holds the lease" \
  stale "$(printf '%s\n' "$AB_CLAIMS" | zb_claims_lease_state "$AB_NOW" 0 "$AB_W")"

AB_BODIES2="$(printf '%s' "$AB_BODIES" | jq \
  --arg c2 "$(marker_tok zb-b@feat/y tok-b 2026-01-01T02:30:00Z 2026-01-01T06:30:00Z)" '. + [$c2]')"
check "abandon: the next claimer wins the race against an abandoned claim" \
  "$(printf 'held\tzb-b@feat/y\ttoken')" \
  "$(printf '%s' "$AB_BODIES2" | zb_parse_claims \
     | zb_resolve_claim zb-b@feat/y tok-b "$CUTOFF" "$(printf '%s' "$AB_BODIES2" | zb_parse_withdrawals)")"

# ---------------------------------------------------------------------------

printf '\n%d passed, %d failed\n' "$pass" "$fail"
[ "$fail" -eq 0 ]
