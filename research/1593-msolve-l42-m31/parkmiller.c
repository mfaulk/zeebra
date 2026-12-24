/* Replace libc's rand() and srand() with the Park-Miller generator r' = 16807 r mod 2^31 - 1, as
 * macOS and the BSDs ship it, to read msolve's `-l 42` on a host whose own rand() is not that
 * generator. Linux: cc -shared -fPIC -o parkmiller.so parkmiller.c, then LD_PRELOAD. */
#include <stdint.h>
#include <stdlib.h>

static uint64_t state = 1;

void srand(unsigned seed) {
    state = (uint64_t)seed % 2147483647ULL;
    if (state == 0) state = 123459876ULL;
}

int rand(void) {
    state = 16807ULL * state % 2147483647ULL;
    return (int)state;
}
