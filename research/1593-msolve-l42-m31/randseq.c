/* Is this libc's rand() a multiplicative generator modulo 2^31 - 1?
 * Prints RAND_MAX, the first values, and whether (r[n+1] + c) == 16807 * (r[n] + c) mod 2^31 - 1
 * for c = 0 or c = 1 over 100000 consecutive draws, with the default seed and with srand(12345). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void check(const char *label) {
    const uint64_t p = 2147483647ULL;
    uint64_t prev = (uint64_t)rand();
    printf("%s: first draws %llu", label, (unsigned long long)prev);
    long ok0 = 0, ok1 = 0, n = 100000;
    for (long i = 0; i < n; i++) {
        uint64_t next = (uint64_t)rand();
        if (i < 3) printf(" %llu", (unsigned long long)next);
        if (next % p == 16807 * prev % p) ok0++;
        if ((next + 1) % p == 16807 * (prev + 1) % p) ok1++;
        prev = next;
    }
    printf("\n  r' = 16807 r mod p on %ld of %ld; (r'+1) = 16807 (r+1) mod p on %ld of %ld\n", ok0, n, ok1, n);
}

int main(void) {
    printf("RAND_MAX = %lld\n", (long long)RAND_MAX);
    check("default seed");
    srand(12345);
    check("srand(12345)");
    return 0;
}
