/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * hash.c -- LAL's CRC-64 of SFT blocks, and the exported SHA-256 test hook (the SHA-256 itself is src/core/sha256.c,
 * single copy in src/core).
 */
#include <string.h>

#include "prep_internal.h"

void vn__sha256_buf_hex(const void *data, size_t n, char out[VN_SHA256_HEX]) { vn_sha256_hex(data, n, out); }

uint64_t vn__crc64(const uint8_t *data, size_t n, uint64_t crc) {
    uint64_t tab[256];  /* 2 kB on the stack; rebuilt per call (cheap next to file I/O), no global state */
    for (int i = 0; i < 256; i++) {
        uint64_t part = (uint64_t)i;
        for (int j = 0; j < 8; j++) part = (part & 1) ? (part >> 1) ^ 0xD800000000000000ULL : part >> 1;
        tab[i] = part;
    }
    for (size_t i = 0; i < n; i++) crc = tab[(crc ^ data[i]) & 0xff] ^ (crc >> 8);
    return crc;
}
