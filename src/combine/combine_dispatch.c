/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Top-level combiner dispatch, argument validation and deterministic survivor finalisation. */
#include "combine_internal.h"
#include "../gpu/gpu_internal.h"

static void vn_comb_ensure_sp_host(const vn_segspectra *sp) {
    if (!sp || !sp->data) return;
    size_t floats = (size_t)(sp->n_det_out > 0 ? sp->n_det_out : 1) * (size_t)sp->n_seg *
                    (size_t)sp->n_col * (size_t)sp->stride * (sp->emit == VN_EMIT_COMPLEX ? 4u : 1u);
    vn_gpu_res_ensure_host(sp->data, floats * sizeof(float));
}

static int vn_cmp_surv_rec(const void *pa, const void *pb) {
    const vn_surv_rec *a = (const vn_surv_rec *)pa;
    const vn_surv_rec *b = (const vn_surv_rec *)pb;
    for (int d = 0; d < VN_NDIM; d++) {
        if (a->c[d] < b->c[d]) return -1;
        if (a->c[d] > b->c[d]) return 1;
    }
    if (a->aux < b->aux) return -1;
    if (a->aux > b->aux) return 1;
    return 0;
}

vn_status vn_comb_finalize_survivors(vn_survivors *out, vn_arena *arena, vn_surv_rec *recs, int64_t n_recs,
                                     uint32_t shift_id) {
    if (!out || !arena) return VN_EINVAL;
    if (n_recs > 1) qsort(recs, (size_t)n_recs, sizeof *recs, vn_cmp_surv_rec);

    if (!out->stat || out->t.cap < n_recs) {
        int32_t stage = out->stage;
        int64_t need = n_recs > 0 ? n_recs : (out->t.cap > 0 ? out->t.cap : 1);
        vn_status st = vn_survivors_alloc(arena, need, stage, out);
        if (st != VN_OK) return st;
    }
    out->t.n = n_recs;
    for (int64_t i = 0; i < n_recs; i++) {
        for (int d = 0; d < VN_NDIM; d++) out->t.c[d][i] = recs[i].c[d];
        for (int d = 0; d < VN_NPHYS; d++) out->t.lam[d][i] = recs[i].lam[d];
        out->t.parent[i] = -1;
        out->t.shift_id[i] = shift_id;
        out->stat[i] = recs[i].stat;
        out->flags[i] = 0;
        out->cluster[i] = 0;
        if (out->aux) out->aux[i] = recs[i].aux;
    }
    return VN_OK;
}

vn_status vn_comb_validate_spectra(const vn_segspectra *sp, vn_emission req_emit, int32_t min_seg) {
    if (!sp || !sp->data || !sp->t_mid) return VN_EINVAL;
    if (req_emit == VN_EMIT_POWER || req_emit == VN_EMIT_COMPLEX) {
        if (sp->emit != req_emit) return VN_EINVAL;
    }
    if (sp->n_seg < min_seg || sp->n_col < 1 || sp->n_bins < 1 || sp->pad_bins < 0 || sp->P < 1) return VN_EINVAL;
    if (sp->T_seg <= 0.0) return VN_EINVAL;
    int64_t min_stride = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    if (sp->stride < min_stride) return VN_EINVAL;
    if (sp->emit == VN_EMIT_COMPLEX && (!sp->abc || sp->n_det_out < 1)) return VN_EINVAL;
    return VN_OK;
}

static int variant_matches_kind(vn_combiner_kind kind, vn_combiner_variant var) {
    if (var == VN_VAR_AUTO) return 1;
    switch (kind) {
        case VN_COMB_INCOH_DIRECT:
            return var == VN_VAR_ROW || var == VN_VAR_BLK64 || var == VN_VAR_BCC || var == VN_VAR_CHILD_BATCH ||
                   var == VN_VAR_SHARED;
        case VN_COMB_INCOH_TREE:
            return var == VN_VAR_FDMT || var == VN_VAR_MC_FDMT || var == VN_VAR_CS_FDMT;
        case VN_COMB_COH_SEGCOMB:
            return var == VN_VAR_SEG_REC || var == VN_VAR_SEG_SINCOS || var == VN_VAR_SEG_D4 || var == VN_VAR_XFFT;
        case VN_COMB_COH_DIRECT:
            return var == VN_VAR_SPAN_FFT || var == VN_VAR_ZOOM || var == VN_VAR_SPAN_DFT;
        case VN_COMB_MAXPLUS_TRACK:
            return var == VN_VAR_VANHERK || var == VN_VAR_MAXPLUS_NAIVE;
        default:
            return 0;
    }
}

vn_status vn_combine_full_bank_x(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                                 const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                                 vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    if (!spec || !sp || !bank || !sel || !arena || !out) return VN_EINVAL;
    vn_status bs = vn_comb_check_backend(spec->backend);
    if (bs != VN_OK) return bs;
    if (!variant_matches_kind(spec->kind, spec->variant)) return VN_EINVAL;
    if (spec->N < 1) return VN_EINVAL;

    /* lmax2 (stat==1) is supported by cuda COH_SEGCOMB; col_shift by INCOH_DIRECT and COH_SEGCOMB. */
    if (vn_gpu_should_use_combine(spec) &&
        (spec->stat == 0 || (spec->stat == 1 && spec->kind == VN_COMB_COH_SEGCOMB)) &&
        (!sp->col_fd_u || spec->kind == VN_COMB_INCOH_DIRECT || spec->kind == VN_COMB_COH_SEGCOMB)) {
        vn_status gst = VN_ENOTIMPL;
        switch (spec->kind) {
            case VN_COMB_INCOH_DIRECT:
                gst = vn_gpu_incoh_direct_full(spec, sp, bank, box, tile, sel, arena, out, cnt);
                break;
            case VN_COMB_COH_SEGCOMB:
                gst = vn_gpu_coh_segcomb_full(spec, sp, bank, box, tile, sel, arena, out, cnt);
                break;
            case VN_COMB_INCOH_TREE:
                gst = vn_gpu_incoh_tree_full(spec, sp, bank, box, tile, sel, arena, out, cnt);
                break;
            case VN_COMB_MAXPLUS_TRACK:
                gst = vn_gpu_maxplus_full(spec, sp, bank, box, tile, sel, arena, out, cnt);
                break;
            default:
                gst = VN_ENOTIMPL;
                break;
        }
        if (gst != VN_ENOTIMPL) return gst;
        if (spec->backend == VN_BACKEND_GPU && vn_gpu_get_active_backend() != VN_BACKEND_GPU) return VN_EBACKEND;
    }
    vn_comb_ensure_sp_host(sp);

    const unsigned int csr = vn_prec_save();
    vn_status st = VN_EINVAL;
    switch (spec->kind) {
        case VN_COMB_INCOH_DIRECT:
            st = vn_incoh_direct_full(spec, sp, bank, box, tile, sel, arena, out, cnt);
            break;
        case VN_COMB_INCOH_TREE:
            st = vn_incoh_tree_full(spec, sp, bank, box, tile, sel, arena, out, cnt);
            break;
        case VN_COMB_COH_SEGCOMB:
            st = vn_coh_segcomb_full(spec, sp, bank, box, tile, sel, arena, out, cnt);
            break;
        case VN_COMB_COH_DIRECT:
            st = vn_coh_direct_full(spec, sp, bank, box, tile, sel, arena, out, cnt);
            break;
        case VN_COMB_MAXPLUS_TRACK:
            st = vn_maxplus_full(spec, sp, bank, box, tile, sel, arena, out, cnt);
            break;
        default:
            st = VN_EINVAL;
            break;
    }
    vn_prec_restore(csr);
    return st;
}

vn_status vn_combine_full_bank(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                               const vn_select_spec *sel, vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    return vn_combine_full_bank_x(spec, sp, bank, NULL, NULL, sel, arena, out, cnt);
}

vn_status vn_combine_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl, float *stat,
                          vn_counters *cnt) {
    if (!spec || !sp || !tpl || (!stat && tpl->n > 0)) return VN_EINVAL;
    if (tpl->n < 0) return VN_EINVAL;
    if (tpl->n > 0 && (!tpl->lam[0] || !tpl->lam[1] || !tpl->lam[2])) return VN_EINVAL;
    vn_status bs = vn_comb_check_backend(spec->backend);
    if (bs != VN_OK) return bs;
    if (!variant_matches_kind(spec->kind, spec->variant)) return VN_EINVAL;
    if (spec->N < 1) return VN_EINVAL;

    /* lmax2 (stat==1) is supported by cuda COH_SEGCOMB; col_shift by INCOH_DIRECT and COH_SEGCOMB. */
    if (vn_gpu_should_use_combine(spec) &&
        (spec->stat == 0 || (spec->stat == 1 && spec->kind == VN_COMB_COH_SEGCOMB)) &&
        (!sp->col_fd_u || spec->kind == VN_COMB_INCOH_DIRECT || spec->kind == VN_COMB_COH_SEGCOMB)) {
        vn_status gst = VN_ENOTIMPL;
        switch (spec->kind) {
            case VN_COMB_INCOH_DIRECT:
                gst = vn_gpu_incoh_direct_list(spec, sp, tpl, stat, cnt);
                break;
            case VN_COMB_INCOH_TREE:
                gst = vn_gpu_incoh_tree_list(spec, sp, tpl, stat, cnt);
                break;
            case VN_COMB_COH_SEGCOMB:
                gst = vn_gpu_coh_segcomb_list(spec, sp, tpl, stat, cnt);
                break;
            case VN_COMB_MAXPLUS_TRACK:
                gst = vn_gpu_maxplus_list(spec, sp, tpl, stat, cnt);
                break;
            default:
                gst = VN_ENOTIMPL;
                break;
        }
        if (gst != VN_ENOTIMPL) return gst;
        if (spec->backend == VN_BACKEND_GPU && vn_gpu_get_active_backend() != VN_BACKEND_GPU) return VN_EBACKEND;
    }
    vn_comb_ensure_sp_host(sp);

    const unsigned int csr = vn_prec_save();
    vn_status st = VN_EINVAL;
    switch (spec->kind) {
        case VN_COMB_INCOH_DIRECT:
            st = vn_incoh_direct_list(spec, sp, tpl, stat, cnt);
            break;
        case VN_COMB_INCOH_TREE:
            st = vn_incoh_tree_list(spec, sp, tpl, stat, cnt);
            break;
        case VN_COMB_COH_SEGCOMB:
            st = vn_coh_segcomb_list(spec, sp, tpl, stat, cnt);
            break;
        case VN_COMB_COH_DIRECT:
            st = vn_coh_direct_list(spec, sp, tpl, stat, cnt);
            break;
        case VN_COMB_MAXPLUS_TRACK:
            st = vn_maxplus_list(spec, sp, tpl, stat, cnt);
            break;
        default:
            st = VN_EINVAL;
            break;
    }
    vn_prec_restore(csr);
    return st;
}

vn_status vn_maxplus_traceback(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_survivors *s, int64_t i,
                               int32_t *path, vn_counters *cnt) {
    if (!spec || !sp || !s || !path) return VN_EINVAL;
    if (spec->kind != VN_COMB_MAXPLUS_TRACK || spec->N < 1) return VN_EINVAL;
    if (i < 0 || i >= s->t.n) return VN_EINVAL;
    if (!s->t.lam[0] || !s->t.lam[1] || !s->t.lam[2] || !s->aux) return VN_EINVAL;
    vn_status bs = vn_comb_check_backend(spec->backend);
    if (bs != VN_OK) return bs;
    const unsigned int csr = vn_prec_save();
    vn_status st = vn_maxplus_trace_impl(spec, sp, s, i, path, cnt);
    vn_prec_restore(csr);
    return st;
}
