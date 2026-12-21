/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Philox4x32-10 (Salmon, Moraes, Dror, Shaw 2011, "Parallel random numbers: as easy as 1, 2, 3"), checked against
 * the Random123 known-answer vectors in tests/unit/test_core.c. Stream layout: vernier.h. */
#include "vernier.h"

#define PHILOX_M0 0xD2511F53u
#define PHILOX_M1 0xCD9E8D57u
#define PHILOX_W0 0x9E3779B9u
#define PHILOX_W1 0xBB67AE85u

static inline uint32_t mulhilo(uint32_t a, uint32_t b, uint32_t *hi) {
    uint64_t p = (uint64_t)a * (uint64_t)b;
    *hi = (uint32_t)(p >> 32);
    return (uint32_t)p;
}

void vn_philox4x32_10(const uint32_t ctr[4], const uint32_t key[2], uint32_t out[4]) {
    uint32_t c0 = ctr[0], c1 = ctr[1], c2 = ctr[2], c3 = ctr[3];
    uint32_t k0 = key[0], k1 = key[1];
    for (int r = 0; r < 10; r++) {
        if (r > 0) {
            k0 += PHILOX_W0;
            k1 += PHILOX_W1;
        }
        uint32_t hi0, hi1;
        uint32_t lo0 = mulhilo(PHILOX_M0, c0, &hi0);
        uint32_t lo1 = mulhilo(PHILOX_M1, c2, &hi1);
        c0 = hi1 ^ c1 ^ k0;
        c1 = lo1;
        c2 = hi0 ^ c3 ^ k1;
        c3 = lo0;
    }
    out[0] = c0;
    out[1] = c1;
    out[2] = c2;
    out[3] = c3;
}

vn_rng_stream vn_rng_stream_make(uint64_t seed, uint32_t stage, uint32_t tile, vn_rng_purpose purpose,
                                 uint32_t rng_stream) {
    vn_rng_stream s;
    s.key[0] = (uint32_t)seed;
    s.key[1] = (uint32_t)(seed >> 32);
    s.ctr2 = tile;
    s.ctr3 = (stage & 0xffu) | (((uint32_t)purpose & 0xffu) << 8) | ((rng_stream & 0xffffu) << 16);
    return s;
}

void vn_rng_block(const vn_rng_stream *s, uint64_t index, uint32_t out[4]) {
    uint32_t ctr[4] = {(uint32_t)index, (uint32_t)(index >> 32), s->ctr2, s->ctr3};
    vn_philox4x32_10(ctr, s->key, out);
}

double vn_rng_u01(const vn_rng_stream *s, uint64_t index) {
    uint32_t o[4];
    vn_rng_block(s, index, o);
    uint64_t x = ((uint64_t)o[1] << 32) | o[0];
    return (double)(x >> 11) * 0x1.0p-53;
}
