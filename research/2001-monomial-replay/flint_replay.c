/* Replay a monomial trace on FLINT's packed exponent vectors (#2001).
 * Usage: flint_replay TRACE [PASSES]. One JSON object on stdout.
 *
 * Packs every term at the width FLINT would choose (mpoly_fix_bits), sorts each shuffled term
 * list with nmod_mpoly_sort_terms and with a counted comparison sort, checks both against the
 * stored order, runs the first-applicable divisor scan on packed leads with and without a
 * 128-bit folded support mask in front, and repacks every term at the next width. A self-test
 * on a small ring first checks packing, comparison and division against plain definitions. */
#include "trace.h"

#include <flint/flint.h>
#include <flint/mpoly.h>
#include <flint/nmod_mpoly.h>

static flint_bitcnt_t bit_count(ulong x) {
    flint_bitcnt_t bits = 0;
    for (; x; x >>= 1) bits++;
    return bits;
}

static void unpack_sparse(ulong *user, const zb_trace *t, zb_monomial m) {
    memset(user, 0, t->variables * sizeof(ulong));
    for (uint32_t j = 0; j < m.count; j++) {
        zb_entry e = t->entries[m.start + j];
        user[e.variable] = e.exponent;
    }
}

static ulong *pack_all(const zb_trace *t, const zb_monomial *list, uint32_t count,
                       flint_bitcnt_t bits, slong N, const mpoly_ctx_t mctx, uint64_t *ns) {
    ulong *out = (ulong *)malloc((size_t)(count ? count : 1) * N * sizeof(ulong));
    ulong *user = (ulong *)malloc(t->variables * sizeof(ulong));
    uint64_t started = zb_now_ns();
    for (uint32_t i = 0; i < count; i++) {
        unpack_sparse(user, t, list[i]);
        mpoly_set_monomial_ui(out + (size_t)i * N, user, bits, mctx);
    }
    if (ns) *ns = zb_now_ns() - started;
    free(user);
    return out;
}

/* Graded reverse lexicographic with x_0 the largest variable, from the definition. */
static int plain_grevlex(const ulong *a, const ulong *b, slong vars) {
    ulong da = 0, db = 0;
    for (slong i = 0; i < vars; i++) da += a[i], db += b[i];
    if (da != db) return da < db ? -1 : 1;
    for (slong i = vars - 1; i >= 0; i--)
        if (a[i] != b[i]) return a[i] > b[i] ? -1 : 1;
    return 0;
}

static uint64_t selftest(void) {
    enum { V = 4, D = 3 };
    mpoly_ctx_t mctx;
    mpoly_ctx_init(mctx, V, ORD_DEGREVLEX);
    flint_bitcnt_t bits = mpoly_fix_bits(bit_count(D) + 1, mctx);
    slong N = mpoly_words_per_exp(bits, mctx);
    ulong mask = mpoly_overflow_mask_sp(bits);
    ulong cmpmask[8], pa[8], pb[8], q[8], back[V];
    mpoly_get_cmpmask(cmpmask, N, bits, mctx);
    ulong all[256][V];
    int count = 0;
    for (ulong a = 0; a <= D; a++)
        for (ulong b = 0; a + b <= D; b++)
            for (ulong c = 0; a + b + c <= D; c++)
                for (ulong d = 0; a + b + c + d <= D; d++) {
                    ulong m[V] = {a, b, c, d};
                    memcpy(all[count++], m, sizeof m);
                }
    uint64_t checks = 0;
    for (int i = 0; i < count; i++) {
        mpoly_set_monomial_ui(pa, all[i], bits, mctx);
        mpoly_get_monomial_ui(back, pa, bits, mctx);
        if (memcmp(back, all[i], sizeof back)) zb_fail("selftest: a zero exponent or a round trip");
        for (int j = 0; j < count; j++) {
            mpoly_set_monomial_ui(pb, all[j], bits, mctx);
            int want = plain_grevlex(all[i], all[j], V);
            int got = mpoly_monomial_cmp(pa, pb, N, cmpmask);
            if ((got > 0) - (got < 0) != want) zb_fail("selftest: order or a tie");
            int divides = 1;
            for (int v = 0; v < V; v++) divides &= all[i][v] >= all[j][v];
            if (mpoly_monomial_divides(q, pa, pb, N, mask) != divides)
                zb_fail("selftest: a failed division");
            checks += 2;
        }
    }
    /* The degree boundary: `bits` holds degrees below 2^(bits-1), and the next degree needs
     * a wider field. */
    ulong largest = (UWORD(1) << (bits - 1)) - 1;
    if (mpoly_fix_bits(bit_count(largest) + 1, mctx) != bits ||
        mpoly_fix_bits(bit_count(largest + 1) + 1, mctx) <= bits)
        zb_fail("selftest: the degree boundary");
    ulong top[V] = {largest, 0, 0, 0}, one[V] = {1, 0, 0, 0};
    mpoly_set_monomial_ui(pa, top, bits, mctx);
    mpoly_set_monomial_ui(pb, one, bits, mctx);
    mpoly_get_monomial_ui(back, pa, bits, mctx);
    if (back[0] != largest || !mpoly_monomial_divides(q, pa, pb, N, mask) ||
        mpoly_monomial_divides(q, pb, pa, N, mask))
        zb_fail("selftest: division at the degree boundary");
    mpoly_ctx_clear(mctx);
    return checks + 4;
}

static slong cmp_words;
static const ulong *cmp_mask;
static uint64_t cmp_calls;
static int descending(const void *a, const void *b) {
    cmp_calls++;
    return -mpoly_monomial_cmp((const ulong *)a, (const ulong *)b, cmp_words, cmp_mask);
}

static unsigned __int128 folded(const zb_trace *t, zb_monomial m) {
    unsigned __int128 mask = 0;
    for (uint32_t j = 0; j < m.count; j++)
        mask |= (unsigned __int128)1 << (t->entries[m.start + j].variable % 128);
    return mask;
}

int main(int argc, char **argv) {
    if (argc < 2) zb_fail("usage: flint_replay TRACE [PASSES]");
    int passes = argc > 2 ? atoi(argv[2]) : 5;
    uint64_t selftests = selftest();
    zb_trace t = zb_load(argv[1]);

    nmod_mpoly_ctx_t ctx;
    nmod_mpoly_ctx_init(ctx, t.variables, ORD_DEGREVLEX, 2013265921u);
    const mpoly_ctx_struct *mctx = ctx->minfo;
    flint_bitcnt_t bits = mpoly_fix_bits(bit_count(t.max_degree) + 1, mctx);
    slong N = mpoly_words_per_exp(bits, mctx);
    ulong *cmpmask = (ulong *)malloc(N * sizeof(ulong));
    mpoly_get_cmpmask(cmpmask, N, bits, mctx);
    ulong ovf = mpoly_overflow_mask_sp(bits);
    size_t term_bytes = (size_t)N * sizeof(ulong);

    uint64_t pack_ns = UINT64_MAX, ns;
    ulong *terms = NULL;
    for (int k = 0; k < passes; k++) {
        free(terms);
        terms = pack_all(&t, t.terms, t.n_terms, bits, N, mctx, &ns);
        if (ns < pack_ns) pack_ns = ns;
    }
    ulong *leads = pack_all(&t, t.leads, t.n_leads, bits, N, mctx, NULL);
    ulong *queries = pack_all(&t, t.queries, t.n_queries, bits, N, mctx, NULL);

    /* Sorts. The stored order is descending, which is how FLINT keeps a polynomial's terms. */
    uint32_t longest = 0;
    for (uint32_t e = 0; e < t.n_leads; e++)
        if (t.elements[e].terms > longest) longest = t.elements[e].terms;
    uint32_t *order = (uint32_t *)malloc((longest + 1) * sizeof(uint32_t));
    ulong *scratch = (ulong *)malloc((size_t)(longest + 1) * term_bytes);
    nmod_mpoly_t A;
    nmod_mpoly_init3(A, longest + 1, bits, ctx);
    /* Class 0 is the elements present at the first batch (the generators), class 1 the rest. */
    uint32_t generators = t.n_batches ? t.batches[0].basis_len : 0;
    uint64_t radix_ns[2] = {UINT64_MAX, UINT64_MAX}, cmp_ns[2] = {UINT64_MAX, UINT64_MAX};
    uint64_t comparisons[2] = {0, 0}, sort_terms[2] = {0, 0};
    cmp_words = N;
    cmp_mask = cmpmask;
    for (int k = 0; k < passes; k++) {
        uint64_t radix[2] = {0, 0}, cmp[2] = {0, 0}, calls[2] = {0, 0};
        sort_terms[0] = sort_terms[1] = 0;
        for (uint32_t e = 0; e < t.n_leads; e++) {
            zb_element el = t.elements[e];
            int c = e >= generators;
            sort_terms[c] += el.terms;
            cmp_calls = 0;
            const ulong *stored = terms + (size_t)el.first_term * N;
            zb_shuffle(order, el.terms, e);
            nmod_mpoly_fit_length_reset_bits(A, el.terms, bits, ctx);
            for (uint32_t j = 0; j < el.terms; j++) {
                memcpy(A->exps + (size_t)j * N, stored + (size_t)order[j] * N, term_bytes);
                A->coeffs[j] = 1;
            }
            memcpy(scratch, A->exps, (size_t)el.terms * term_bytes);
            A->length = el.terms;
            uint64_t started = zb_now_ns();
            nmod_mpoly_sort_terms(A, ctx);
            radix[c] += zb_now_ns() - started;
            if (memcmp(A->exps, stored, (size_t)el.terms * term_bytes))
                zb_fail("nmod_mpoly_sort_terms differs from the stored order");
            started = zb_now_ns();
            qsort(scratch, el.terms, term_bytes, descending);
            cmp[c] += zb_now_ns() - started;
            calls[c] += cmp_calls;
            if (memcmp(scratch, stored, (size_t)el.terms * term_bytes))
                zb_fail("the comparison sort differs from the stored order");
        }
        for (int c = 0; c < 2; c++) {
            if (radix[c] < radix_ns[c]) radix_ns[c] = radix[c];
            if (cmp[c] < cmp_ns[c]) cmp_ns[c] = cmp[c];
            comparisons[c] = calls[c];
        }
    }

    /* The first-applicable scan on packed leads. */
    unsigned __int128 *lead_mask = (unsigned __int128 *)malloc((t.n_leads + 1) * sizeof *lead_mask);
    unsigned __int128 *query_mask =
        (unsigned __int128 *)malloc((t.n_queries + 1) * sizeof *query_mask);
    for (uint32_t i = 0; i < t.n_leads; i++) lead_mask[i] = folded(&t, t.leads[i]);
    for (uint32_t i = 0; i < t.n_queries; i++) query_mask[i] = folded(&t, t.queries[i]);
    ulong *quotient = (ulong *)malloc(term_bytes);
    uint64_t scan_ns = UINT64_MAX, mask_ns = UINT64_MAX, scan_tests = 0, mask_tests = 0;
    for (int k = 0; k < passes; k++) {
        for (int with_mask = 0; with_mask < 2; with_mask++) {
            uint64_t tests = 0, started = zb_now_ns();
            for (uint32_t b = 0; b < t.n_batches; b++) {
                zb_batch batch = t.batches[b];
                for (uint32_t i = 0; i < batch.query_count; i++) {
                    zb_query q = t.query[batch.first_query + i];
                    const ulong *packed = queries + (size_t)q.monomial * N;
                    unsigned __int128 mask = query_mask[q.monomial];
                    int32_t found = -1;
                    for (uint32_t l = 0; l < batch.basis_len; l++) {
                        if (with_mask && (lead_mask[l] & ~mask)) continue;
                        tests++;
                        if (mpoly_monomial_divides(quotient, packed, leads + (size_t)l * N, N,
                                                   ovf)) {
                            found = (int32_t)l;
                            break;
                        }
                    }
                    if (found != q.first) zb_fail("the packed scan differs");
                }
            }
            uint64_t took = zb_now_ns() - started;
            if (with_mask) {
                mask_tests = tests;
                if (took < mask_ns) mask_ns = took;
            } else {
                scan_tests = tests;
                if (took < scan_ns) scan_ns = took;
            }
        }
    }

    /* Widening: every basis term repacked at the next width FLINT would move to. */
    flint_bitcnt_t wide_bits = mpoly_fix_bits(bits + 1, mctx);
    slong wide_N = mpoly_words_per_exp(wide_bits, mctx);
    ulong *wide = (ulong *)malloc((size_t)(t.n_terms + 1) * wide_N * sizeof(ulong));
    uint64_t widen_ns = UINT64_MAX;
    for (int k = 0; k < passes; k++) {
        uint64_t started = zb_now_ns();
        if (!mpoly_repack_monomials(wide, wide_bits, terms, bits, t.n_terms, mctx))
            zb_fail("repack failed");
        uint64_t took = zb_now_ns() - started;
        if (took < widen_ns) widen_ns = took;
    }

    printf("{\"flint\":\"%s\",\"variables\":%u,\"bits\":%u,\"words_per_term\":%ld,"
           "\"bytes_per_term\":%zu,\"largest_degree_at_bits\":%llu,\"selftest_checks\":%llu,"
           "\"pack\":{\"terms\":%u,\"bytes\":%zu,\"ns\":%llu},"
           "\"sort_generators\":{\"terms\":%llu,\"radix_ns\":%llu,\"comparisons\":%llu,"
           "\"compare_ns\":%llu},"
           "\"sort_new_rows\":{\"terms\":%llu,\"radix_ns\":%llu,\"comparisons\":%llu,"
           "\"compare_ns\":%llu},"
           "\"scan\":{\"exponent_tests\":%llu,\"ns\":%llu},"
           "\"mask_scan\":{\"exponent_tests\":%llu,\"ns\":%llu},"
           "\"widen\":{\"bits\":%u,\"bytes_per_term\":%zu,\"bytes\":%zu,\"ns\":%llu},"
           "\"passes\":%d}\n",
           FLINT_VERSION, t.variables, (unsigned)bits, (long)N, term_bytes,
           (unsigned long long)((1ull << (bits - 1)) - 1), (unsigned long long)selftests,
           t.n_terms, (size_t)t.n_terms * term_bytes, (unsigned long long)pack_ns,
           (unsigned long long)sort_terms[0], (unsigned long long)radix_ns[0],
           (unsigned long long)comparisons[0], (unsigned long long)cmp_ns[0],
           (unsigned long long)sort_terms[1], (unsigned long long)radix_ns[1],
           (unsigned long long)comparisons[1], (unsigned long long)cmp_ns[1],
           (unsigned long long)scan_tests,
           (unsigned long long)scan_ns, (unsigned long long)mask_tests,
           (unsigned long long)mask_ns, (unsigned)wide_bits, (size_t)wide_N * sizeof(ulong),
           (size_t)t.n_terms * wide_N * sizeof(ulong), (unsigned long long)widen_ns, passes);
    return 0;
}
