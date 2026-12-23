/* Reader for the trace `examples/monomial_trace.rs` writes (layout: README.md). C and C++. */
#ifndef ZB_MONOMIAL_TRACE_H
#define ZB_MONOMIAL_TRACE_H

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    uint16_t variable, exponent;
} zb_entry;

/* One monomial: `count` entries starting at `entries[start]`, by ascending variable. */
typedef struct {
    uint64_t start;
    uint32_t count;
} zb_monomial;

typedef struct {
    uint32_t first_term, terms; /* into `terms`, in the stored (descending) order */
} zb_element;

typedef struct {
    uint32_t monomial;  /* into `queries` */
    int32_t first;      /* first divisor in index order, or -1 */
    uint32_t divisors;  /* how many elements divide */
} zb_query;

typedef struct {
    uint32_t basis_len;                /* elements present when the batch's queries ran */
    uint32_t first_query, query_count; /* into `query` */
} zb_batch;

typedef struct {
    uint32_t variables;
    zb_entry *entries;
    zb_monomial *leads, *terms, *queries;
    zb_element *elements;
    zb_query *query;
    zb_batch *batches;
    uint32_t n_leads, n_terms, n_queries, n_batches;
    uint32_t max_exponent, max_degree;
} zb_trace;

static void zb_fail(const char *what) {
    fprintf(stderr, "trace: %s\n", what);
    exit(2);
}

static uint32_t zb_u32(const uint8_t **p) {
    uint32_t v;
    memcpy(&v, *p, 4);
    *p += 4;
    return v;
}

static zb_monomial zb_read_monomial(zb_trace *t, const uint8_t **p, uint64_t *used) {
    uint16_t count;
    memcpy(&count, *p, 2);
    *p += 2;
    zb_monomial m = {*used, count};
    uint32_t degree = 0;
    for (uint16_t i = 0; i < count; i++) {
        zb_entry e;
        memcpy(&e, *p, 4);
        *p += 4;
        if (e.variable >= t->variables || e.exponent == 0) zb_fail("bad entry");
        if (i && e.variable <= t->entries[*used - 1].variable) zb_fail("unsorted support");
        t->entries[(*used)++] = e;
        degree += e.exponent;
        if (e.exponent > t->max_exponent) t->max_exponent = e.exponent;
    }
    if (degree > t->max_degree) t->max_degree = degree;
    return m;
}

static zb_trace zb_load(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) zb_fail("cannot open");
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *bytes = (uint8_t *)malloc((size_t)size);
    if (fread(bytes, 1, (size_t)size, f) != (size_t)size) zb_fail("short read");
    fclose(f);
    if (size < 17 || memcmp(bytes, "ZBMT0001", 8)) zb_fail("not a ZBMT0001 trace");
    const uint8_t *p = bytes + 8, *end = bytes + size;
    zb_trace t;
    memset(&t, 0, sizeof t);
    t.variables = zb_u32(&p);
    if (zb_u32(&p) != 1) zb_fail("order is not grevlex");
    /* Every record is at least 3 bytes and every entry 4, so `size` bounds each array. */
    size_t cap = (size_t)size;
    t.entries = (zb_entry *)malloc(cap * sizeof(zb_entry) / 4 + sizeof(zb_entry));
    t.leads = (zb_monomial *)malloc(cap / 3 * sizeof(zb_monomial));
    t.terms = (zb_monomial *)malloc(cap / 2 * sizeof(zb_monomial));
    t.queries = (zb_monomial *)malloc(cap / 3 * sizeof(zb_monomial));
    t.elements = (zb_element *)malloc(cap / 3 * sizeof(zb_element));
    t.query = (zb_query *)malloc(cap / 3 * sizeof(zb_query));
    t.batches = (zb_batch *)malloc(cap / 9 * sizeof(zb_batch) + sizeof(zb_batch));
    uint64_t used = 0;
    for (;;) {
        if (p >= end) zb_fail("no end record");
        uint8_t tag = *p++;
        if (tag == 'E') break;
        if (tag == 'B') {
            if (zb_u32(&p) != t.n_batches) zb_fail("batch out of order");
            zb_batch b = {zb_u32(&p), t.n_queries, 0};
            t.batches[t.n_batches++] = b;
        } else if (tag == 'I') {
            t.leads[t.n_leads++] = zb_read_monomial(&t, &p, &used);
        } else if (tag == 'S') {
            zb_element e = {t.n_terms, zb_u32(&p)};
            for (uint32_t i = 0; i < e.terms; i++)
                t.terms[t.n_terms++] = zb_read_monomial(&t, &p, &used);
            t.elements[t.n_leads - 1] = e;
        } else if (tag == 'Q') {
            zb_query q;
            q.monomial = t.n_queries;
            t.queries[t.n_queries] = zb_read_monomial(&t, &p, &used);
            q.first = (int32_t)zb_u32(&p);
            q.divisors = zb_u32(&p);
            t.query[t.n_queries++] = q;
            t.batches[t.n_batches - 1].query_count++;
        } else {
            zb_fail("unknown record");
        }
    }
    if (p != end) zb_fail("bytes after the end record");
    if (t.n_batches && t.batches[t.n_batches - 1].basis_len != t.n_leads)
        zb_fail("basis length differs from the inserts");
    free(bytes);
    return t;
}

/* The permutation every replay applies to a stored term list before sorting it. */
static void zb_shuffle(uint32_t *order, uint32_t len, uint32_t list_index) {
    uint64_t state = ((uint64_t)list_index + 1) * 0x9E3779B97F4A7C15ull;
    for (uint32_t j = 0; j < len; j++) order[j] = j;
    for (uint32_t j = len; j-- > 1;) {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        uint64_t draw = state * 0x2545F4914F6CDD1Dull;
        uint32_t k = (uint32_t)(draw % ((uint64_t)j + 1));
        uint32_t swap = order[j];
        order[j] = order[k];
        order[k] = swap;
    }
}

static uint64_t zb_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

#endif
