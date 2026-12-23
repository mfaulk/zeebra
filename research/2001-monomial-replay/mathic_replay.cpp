// Replay a monomial trace's inserts and divisor queries through Mathic's DivList and KDTree
// (#2001). Usage: mathic_replay TRACE [PASSES]. One JSON object per arm on stdout.
//
// Mathic wants a dense monomial ("what is the exponent of variable x"), so each monomial is one
// byte per variable here. Every answer is checked against the trace's exhaustive scan: `any` is
// Mathic's findDivisor, which may return any divisor; `first` is findAllDivisors keeping the
// smallest index, which is what a first-applicable reducer search needs.
#include "trace.h"

#include <mathic/DivList.h>
#include <mathic/KDTree.h>

#include <algorithm>
#include <vector>

namespace {

struct Entry {
    const uint8_t *exps;
    uint32_t index;
};

template <bool Mask, bool Count, size_t Leaf>
class Conf {
  public:
    typedef int Exponent;
    typedef const uint8_t *Monomial;
    typedef ::Entry Entry;

    explicit Conf(size_t vars) : _vars(vars) {}

    static constexpr bool UseDivMask = Mask;
    static constexpr bool UseTreeDivMask = Mask;
    static constexpr bool PackedTree = false;
    static constexpr size_t LeafSize = Leaf;
    static constexpr bool AllowRemovals = false;
    static constexpr bool UseLinkedList = false;

    size_t getVarCount() const { return _vars; }
    bool getSortOnInsert() const { return false; }
    size_t getLeafSize() const { return Leaf; }
    // MathicGB's settings (StaticMonoMap.hpp): divisor cache on, rebuild ratio 0.5, minimum 50.
    bool getUseDivisorCache() const { return true; }
    bool getDoAutomaticRebuilds() const { return Mask; }
    double getRebuildRatio() const { return 0.5; }
    size_t getRebuildMin() const { return 50; }

    Exponent getExponent(Monomial m, size_t var) const {
        if (Count) ++exponentReads;
        return m[var];
    }
    Exponent getExponent(const Entry &e, size_t var) const { return getExponent(e.exps, var); }

    bool divides(Monomial a, Monomial b) const {
        if (Count) ++divideCalls;
        for (size_t var = 0; var < _vars; ++var) {
            if (Count) ++exponentReads;
            if (b[var] < a[var]) return false;
        }
        return true;
    }
    bool divides(const Entry &a, Monomial b) const { return divides(a.exps, b); }
    bool divides(Monomial a, const Entry &b) const { return divides(a, b.exps); }
    bool divides(const Entry &a, const Entry &b) const { return divides(a.exps, b.exps); }

    bool isLessThan(Monomial a, Monomial b) const {
        return std::lexicographical_compare(a, a + _vars, b, b + _vars);
    }
    bool isLessThan(const Entry &a, Monomial b) const { return isLessThan(a.exps, b); }
    bool isLessThan(Monomial a, const Entry &b) const { return isLessThan(a, b.exps); }
    bool isLessThan(const Entry &a, const Entry &b) const { return isLessThan(a.exps, b.exps); }

    mutable uint64_t divideCalls = 0;
    mutable uint64_t exponentReads = 0;

  private:
    size_t _vars;
};

struct Smallest {
    uint32_t best = UINT32_MAX;
    uint32_t seen = 0;
    bool proceed(const Entry &e) {
        best = std::min(best, e.index);
        ++seen;
        return true;
    }
};

struct Dense {
    std::vector<uint8_t> leads, queries;
    size_t vars;
    const uint8_t *lead(uint32_t i) const { return leads.data() + (size_t)i * vars; }
    const uint8_t *query(uint32_t i) const { return queries.data() + (size_t)i * vars; }
};

void fill(std::vector<uint8_t> &out, const zb_trace &t, const zb_monomial *list, uint32_t count) {
    out.assign((size_t)count * t.variables, 0);
    for (uint32_t i = 0; i < count; i++)
        for (uint32_t j = 0; j < list[i].count; j++) {
            const zb_entry &e = t.entries[list[i].start + j];
            out[(size_t)i * t.variables + e.variable] = (uint8_t)e.exponent;
        }
}

bool plainDivides(const uint8_t *a, const uint8_t *b, size_t vars) {
    for (size_t v = 0; v < vars; v++)
        if (b[v] < a[v]) return false;
    return true;
}

struct Result {
    uint64_t insertNs = 0, queryNs = 0, divideCalls = 0, exponentReads = 0, notFirst = 0;
    uint64_t skipped = 0;
    size_t memory = 0;
};

// One pass over the trace. `all` selects findAllDivisors with the smallest index kept.
// The KD tree refuses a monomial it already holds, and a basis under construction repeats
// leads, so `repeats` (when given) marks the later copies and they are not inserted: the
// first-applicable answer is the earlier copy either way.
template <class Finder, class C>
Result pass(const zb_trace &t, const Dense &d, bool all, const std::vector<bool> *repeats) {
    Finder finder{C(t.variables)};
    Result r;
    uint32_t inserted = 0;
    for (uint32_t b = 0; b < t.n_batches; b++) {
        const zb_batch &batch = t.batches[b];
        uint64_t started = zb_now_ns();
        for (; inserted < batch.basis_len; inserted++) {
            if (repeats && (*repeats)[inserted]) {
                r.skipped++;
                continue;
            }
            Entry e = {d.lead(inserted), inserted};
            finder.insert(e);
        }
        uint64_t middle = zb_now_ns();
        for (uint32_t i = 0; i < batch.query_count; i++) {
            const zb_query &q = t.query[batch.first_query + i];
            const uint8_t *monomial = d.query(q.monomial);
            if (all) {
                Smallest out;
                finder.findAllDivisors(monomial, out);
                int32_t first = out.seen ? (int32_t)out.best : -1;
                if (first != q.first || (!r.skipped && out.seen != q.divisors))
                    zb_fail("all divisors differ");
            } else {
                const Entry *e = finder.findDivisor(monomial);
                if ((e == nullptr) != (q.first < 0)) zb_fail("a divisor was missed or invented");
                if (e) {
                    if (!plainDivides(e->exps, monomial, t.variables)) zb_fail("not a divisor");
                    if ((int32_t)e->index != q.first) r.notFirst++;
                }
            }
        }
        r.insertNs += middle - started;
        r.queryNs += zb_now_ns() - middle;
    }
    r.divideCalls = finder.getConfiguration().divideCalls;
    r.exponentReads = finder.getConfiguration().exponentReads;
    r.memory = finder.getMemoryUse();
    return r;
}

template <template <class> class Finder, bool Mask, size_t Leaf>
void arm(const char *name, const zb_trace &t, const Dense &d, int passes,
         const std::vector<bool> *repeats = nullptr) {
    typedef Conf<Mask, true, Leaf> Counted;
    typedef Conf<Mask, false, Leaf> Timed;
    for (int all = 0; all < 2; all++) {
        Result counted = pass<Finder<Counted>, Counted>(t, d, all, repeats);
        uint64_t insertNs = UINT64_MAX, queryNs = UINT64_MAX;
        for (int k = 0; k < passes; k++) {
            Result timed = pass<Finder<Timed>, Timed>(t, d, all, repeats);
            insertNs = std::min(insertNs, timed.insertNs);
            queryNs = std::min(queryNs, timed.queryNs);
        }
        printf("{\"arm\":\"%s\",\"mode\":\"%s\",\"divide_calls\":%llu,\"exponent_reads\":%llu,"
               "\"not_first\":%llu,\"repeated_leads_skipped\":%llu,\"insert_ns\":%llu,\"query_ns\":%llu,\"index_bytes\":%zu,"
               "\"bytes_per_term\":%u}\n",
               name, all ? "first" : "any", (unsigned long long)counted.divideCalls,
               (unsigned long long)counted.exponentReads, (unsigned long long)counted.notFirst,
               (unsigned long long)counted.skipped,
               (unsigned long long)insertNs, (unsigned long long)queryNs, counted.memory,
               t.variables);
    }
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 2) zb_fail("usage: mathic_replay TRACE [PASSES]");
    int passes = argc > 2 ? atoi(argv[2]) : 5;
    zb_trace t = zb_load(argv[1]);
    if (t.max_exponent > 255) zb_fail("an exponent does not fit one byte");
    Dense d;
    d.vars = t.variables;
    fill(d.leads, t, t.leads, t.n_leads);
    fill(d.queries, t, t.queries, t.n_queries);
    arm<mathic::DivList, false, 1>("list", t, d, passes);
    arm<mathic::DivList, true, 1>("list-mask", t, d, passes);
    std::vector<uint32_t> order(t.n_leads);
    for (uint32_t i = 0; i < t.n_leads; i++) order[i] = i;
    std::stable_sort(order.begin(), order.end(), [&](uint32_t a, uint32_t b) {
        return memcmp(d.lead(a), d.lead(b), d.vars) < 0;
    });
    std::vector<bool> repeats(t.n_leads, false);
    for (uint32_t i = 1; i < t.n_leads; i++)
        repeats[order[i]] = !memcmp(d.lead(order[i - 1]), d.lead(order[i]), d.vars);
    arm<mathic::KDTree, false, 1>("tree-leaf1", t, d, passes, &repeats);
    arm<mathic::KDTree, true, 1>("tree-mask-leaf1", t, d, passes, &repeats);
    arm<mathic::KDTree, true, 8>("tree-mask-leaf8", t, d, passes, &repeats);
    return 0;
}
