/* Replace libc's rand() with a generator that is not multiplicative modulo 2^31 - 1 (splitmix64,
 * top 31 bits). macOS: cc -dynamiclib -o goodrand.dylib goodrand.c, then
 * DYLD_INSERT_LIBRARIES=goodrand.dylib msolve ...  Linux: cc -shared -fPIC, LD_PRELOAD. */
#include <stdint.h>
#include <stdlib.h>

static uint64_t state = 0x9E3779B97F4A7C15ULL;

int good_rand(void) {
    uint64_t z = (state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    z ^= z >> 31;
    return (int)(z >> 33);
}

#ifdef __APPLE__
__attribute__((used)) static struct {
    const void *replacement;
    const void *replacee;
} interpose_rand __attribute__((section("__DATA,__interpose"))) = {(const void *)good_rand, (const void *)rand};
#else
int rand(void) { return good_rand(); }
#endif
