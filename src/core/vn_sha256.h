/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * vn_sha256.h -- single SHA-256 (FIPS 180-4) of the library: plan hash, checkpoints, data-layout
 * and SFT provenance hashes. Internal to libvernier (src/core helper, not part of vernier.h).
 */
#ifndef VN_SHA256_H
#define VN_SHA256_H

#include <stddef.h>
#include <stdint.h>

#include "vernier.h"

typedef struct {
    uint32_t h[8];
    uint64_t len;
    unsigned char buf[64];
    size_t nbuf;
} vn_sha256_ctx;

void vn_sha256_init(vn_sha256_ctx *c);
void vn_sha256_update(vn_sha256_ctx *c, const void *data, size_t n);
void vn_sha256_final(vn_sha256_ctx *c, unsigned char out[32]);
void vn_sha256_tohex(const unsigned char d[32], char out[VN_SHA256_HEX]);
void vn_sha256_hex(const void *data, size_t n, char out[VN_SHA256_HEX]);

#endif
