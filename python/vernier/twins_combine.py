# SPDX-License-Identifier: GPL-3.0-or-later
"""Model twins for the five combiners (registered in vernier.twins.REGISTRY).

Covers:
  - INCOH_DIRECT  (row, blk64, bcc, child_batch)
  - INCOH_TREE    (fdmt, mc_fdmt, cs_fdmt)
  - COH_SEGCOMB   (rec, sincos, d4, xfft)
  - COH_DIRECT    (span_fft, zoom, dft)
  - MAXPLUS_TRACK (vanherk, naive; asymmetric (delta-, delta+) and J in {0, 1} with J_cells)

Exact mode uses 256-bit flint.arb interval arithmetic (outwardly enclosing every tail and miss probability).
"""
import math

import numpy as np
from scipy import optimize, stats

from .prices import FFT_MAXLOG2, FFT_RADICES
from .twins import Twin, register

try:
    import flint
except ImportError:  # pragma: no cover
    flint = None

VN_THRESH_GUARD = 1.0e-6
VN_ROW_PAD_FLOATS = 16
VN_ALIGN = 64


def round_up(n, m):
    return ((n + m - 1) // m) * m


def fft_class(n):
    """Return Vernier FFT size class for n = r * 2^m with r in {1, 3, 5, 9}, or -1."""
    if n < 1:
        return -1
    m = 0
    x = int(n)
    while (x & 1) == 0:
        x >>= 1
        m += 1
    if m >= FFT_MAXLOG2:
        return -1
    for r_idx, r in enumerate(FFT_RADICES):
        if x == r:
            return r_idx * FFT_MAXLOG2 + m
    return -1


def g_of_c(c):
    """Isotropic CW orientation factor g(cos iota), normalized so E_{c~U(0,1)}[g(c)] = 1 (R8/R10)."""
    return ((1.0 + c * c) ** 2 / 4.0 + c * c) / 0.8


def _guarded_x(x, exact=False):
    if exact:
        if flint is None:
            raise RuntimeError("python-flint is required for exact=True mode")
        with flint.ctx.workprec(256):
            return flint.arb(str(x)) * (flint.arb(1) - flint.arb("1e-6"))
    return float(x) * (1.0 - VN_THRESH_GUARD)


def chi2_sf(x, dof, exact=False):
    """Survival function P(chi2_dof >= x); flint.arb enclosure if exact=True."""
    if exact:
        if flint is None:
            raise RuntimeError("python-flint is required for exact=True mode")
        with flint.ctx.workprec(256):
            xa = x if isinstance(x, flint.arb) else flint.arb(str(x))
            if xa <= 0:
                return flint.arb(1)
            z = xa / 2
            if dof % 2 == 0:
                k = dof // 2
                # Exact finite Poisson sum: Q(k, z) = exp(-z) * sum_{j=0}^{k-1} z^j / j!
                term = flint.arb(1)
                total = term
                for j in range(1, k):
                    term = term * z / j
                    total = total + term
                val = (-z).exp() * total
            else:
                half_dof = flint.arb(dof) / 2
                val = half_dof.gamma_upper(z) / half_dof.gamma()
            # Clamp to [0, 1] without losing outward enclosure.
            if val > 1:
                val = flint.arb(1)
            return val
    if x <= 0.0:
        return 1.0
    return float(stats.chi2.sf(float(x), int(dof)))


def chi2_logsf(x, dof):
    """Log survival function log P(chi2_dof >= x) without float64 underflow."""
    if x <= 0.0:
        return 0.0
    return float(stats.chi2.logsf(float(x), int(dof)))


def ncx2_cdf(x, dof, lam, exact=False):
    """CDF P(ncx2_dof(lam) < x); flint.arb enclosure if exact=True."""
    if exact:
        if flint is None:
            raise RuntimeError("python-flint is required for exact=True mode")
        with flint.ctx.workprec(256):
            xa = x if isinstance(x, flint.arb) else flint.arb(str(x))
            la = lam if isinstance(lam, flint.arb) else flint.arb(str(lam))
            if xa <= 0:
                return flint.arb(0)
            if la <= 0:
                return flint.arb(1) - chi2_sf(xa, dof, exact=True)
            mu = la / 2
            # Poisson mixture: sum_{j=0}^M P(Pois(mu) = j) * P(chi2_{dof + 2j} < x),
            # with rigorous remainder in [0, 1 - sum_{j=0}^M p_j].
            mu_f = float(mu.mid())
            M = max(40, int(mu_f + 12.0 * math.sqrt(max(mu_f, 1.0)) + 40))
            exp_m = (-mu).exp()
            w = exp_m
            w_sum = flint.arb(0)
            cdf = flint.arb(0)
            for j in range(M + 1):
                if j > 0:
                    w = w * mu / j
                w_sum = w_sum + w
                p_j = flint.arb(1) - chi2_sf(xa, dof + 2 * j, exact=True)
                cdf = cdf + w * p_j
                # Stop once remaining Poisson tail mass is < 1e-35.
                if j > mu_f + 10 and float(w.mid()) < 1e-38:
                    break
            rem = flint.arb(1) - w_sum
            if rem < 0:
                rem = flint.arb(0)
            # Remainder multiplies CDF values in [0, 1], so add [0, rem].
            half_rem = rem / 2
            return cdf + flint.arb(half_rem.mid(), half_rem.upper())
    if x <= 0.0:
        return 0.0
    if lam <= 0.0:
        return float(stats.chi2.cdf(float(x), int(dof)))
    return float(stats.ncx2.cdf(float(x), int(dof), float(lam)))


def _floor_divmod(a, b):
    q = a // b
    r = a - q * b
    return q, r


def exact_brady_subtree_nodes(L_sub, G_inc, d_lo, d_hi, out_j0, out_len):
    """Exact node count of run_brady_subtree_tile in src/combine/incoh_tree.c."""
    M_sub = 1 << L_sub
    if L_sub == 0:
        return (G_inc - 1) * out_len if G_inc > 1 else 0

    dl = [0] * (L_sub + 1)
    dh = [0] * (L_sub + 1)
    j_lo = [0] * (L_sub + 1)
    j_hi = [0] * (L_sub + 1)
    dl[L_sub] = d_lo
    dh[L_sub] = d_hi
    j_lo[L_sub] = out_j0
    j_hi[L_sub] = out_j0 + out_len
    for l in range(L_sub - 1, -1, -1):
        dl[l] = dl[l + 1] >> 1
        dh[l] = dh[l + 1] >> 1
        max_sh = (dh[l + 1] + 1) >> 1
        j_lo[l] = max(0, j_lo[l + 1] - max_sh)
        j_hi[l] = j_hi[l + 1]

    nodes = 0
    if G_inc > 1:
        nodes += M_sub * (G_inc - 1) * (j_hi[0] - j_lo[0])

    nblk = M_sub >> 1
    nd1 = dh[1] - dl[1] + 1
    nodes += nblk * nd1 * (j_hi[1] - j_lo[1])

    for l in range(2, L_sub + 1):
        nblk = M_sub >> l
        nd = dh[l] - dl[l] + 1
        nodes += nblk * nd * (j_hi[l] - j_lo[l])
    return nodes


def exact_tree_counts(L_tree, G_inc, M_s, Nf, c1_lo, c1_hi, c2_lo, c2_hi, c3_count=1, TF=512, mid_slope=0.0):
    """Exact (templates, tree_nodes) of vn_incoh_tree_full in src/combine/incoh_tree.c."""
    M_tree = 1 << L_tree
    M_half = (M_tree >> 1) if L_tree >= 1 else 1
    L_half = L_tree - 1 if L_tree >= 1 else 0
    R_cs = 2 * M_s + 1

    # Strip partition matching src/combine/incoh_tree.c.
    strips = []
    if M_tree == 1:
        for c1 in range(c1_lo, c1_hi):
            strips.append((0, 0, 0, c1))
    else:
        mod_t = M_tree - 1
        c1 = c1_lo
        while c1 < c1_hi:
            q_s, d_lo = _floor_divmod(c1, mod_t)
            c1_base = q_s * mod_t
            c1_end = min(c1_base + mod_t, c1_hi)
            d_hi = (c1_end - 1) - c1_base
            if c1_end == c1_hi - 1 and (c1_end - c1_base) == mod_t:
                d_hi = mod_t
                c1_end = c1_hi
            strips.append((q_s, d_lo, d_hi, c1_base))
            c1 = c1_end

    # Coarse fdd layer partition matching src/combine/incoh_tree.c.
    layers = []
    max_mint = 0
    c2 = c2_lo
    while c2 < c2_hi:
        nsub = min(R_cs, c2_hi - c2)
        mid = c2 + nsub // 2
        m_ints = [(c2 + im) - mid for im in range(nsub)]
        for m in m_ints:
            max_mint = max(max_mint, abs(m))
        layers.append((c2, mid, m_ints))
        c2 += nsub

    max_mid_shift = 0
    for _, d_lo, d_hi, _ in strips:
        s_lo = math.floor(d_lo * mid_slope + 0.5)
        s_hi = math.floor(d_hi * mid_slope + 0.5)
        max_mid_shift = max(max_mid_shift, abs(s_lo), abs(s_hi))

    max_rsh_ws = M_half + max_mint
    halo_L = round_up(M_half + max_rsh_ws + max_mid_shift + 16, 8)

    total_nodes = 0
    total_tpls = 0
    for _, _, m_ints in layers:
        for _, d_lo, d_hi, _ in strips:
            s_lo = math.floor(d_lo * mid_slope + 0.5)
            s_hi = math.floor(d_hi * mid_slope + 0.5)
            sh_min, sh_max = (s_lo, s_hi) if s_lo <= s_hi else (s_hi, s_lo)
            sh_span = sh_max - sh_min

            if L_tree == 0:
                for k0 in range(0, Nf, TF):
                    ln = min(TF, Nf - k0)
                    if G_inc > 1:
                        total_nodes += (G_inc - 1) * ln
                    total_tpls += ln
            elif len(m_ints) == 1 and m_ints[0] == 0:
                q_lo, q_hi = d_lo >> 1, d_hi >> 1
                max_rsh = (d_hi + 1) >> 1
                for k0 in range(0, Nf, TF):
                    ln = min(TF, Nf - k0)
                    tile_l0 = halo_L + sh_min
                    tile_len = ln + sh_span
                    total_nodes += exact_brady_subtree_nodes(L_half, G_inc, q_lo, q_hi, tile_l0, tile_len)
                    total_nodes += exact_brady_subtree_nodes(
                        L_half, G_inc, q_lo, q_hi, tile_l0 - max_rsh, tile_len + max_rsh
                    )
                    nd = d_hi - d_lo + 1
                    total_nodes += nd * ln
                    total_tpls += nd * ln
            else:
                mod_h = M_half - 1
                q_lo, q_hi = d_lo >> 1, d_hi >> 1
                lay_max_m = max(abs(m) for m in m_ints)
                need = {}
                for q0 in range(q_lo, q_hi + 1):
                    for m in m_ints:
                        for v in (q0 + 2 * m, q0 - 2 * m):
                            qH, dH = _floor_divmod(v, mod_h)
                            if qH not in need:
                                need[qH] = [dH, dH]
                            else:
                                need[qH][0] = min(need[qH][0], dH)
                                need[qH][1] = max(need[qH][1], dH)
                max_rsh = ((d_hi + 1) >> 1) + lay_max_m
                for k0 in range(0, Nf, TF):
                    ln = min(TF, Nf - k0)
                    tile_l0 = halo_L + sh_min
                    tile_len = ln + sh_span
                    for qH, (nlo, nhi) in need.items():
                        total_nodes += exact_brady_subtree_nodes(
                            L_half, G_inc, nlo, nhi, tile_l0 - lay_max_m, tile_len + 2 * lay_max_m
                        )
                        total_nodes += exact_brady_subtree_nodes(
                            L_half, G_inc, nlo, nhi, tile_l0 - max_rsh, tile_len + max_rsh + lay_max_m
                        )
                    nd = d_hi - d_lo + 1
                    total_nodes += len(m_ints) * nd * ln
                    total_tpls += len(m_ints) * nd * ln

    return total_tpls * c3_count, total_nodes * c3_count


class _CombinerTwinBase(Twin):
    """Shared helpers for all five combiner twins."""

    def _N(self):
        return int(self.ctx.get("N", self.spec.get("N", 1)))

    def _dof(self):
        return int(self.ctx.get("dof", 4 * self._N()))

    def _templates(self):
        return int(self.ctx.get("templates", self.ctx.get("K", 1)))

    def _m_max(self):
        return int(self.ctx.get("m_max", 0))

    def _span_L(self):
        if "L" in self.ctx:
            return float(self.ctx["L"])
        T = float(self.ctx.get("T", self.ctx.get("T_seg", 1.0)))
        return self._N() * T

    def _retained_factor(self):
        if "retained" in self.ctx:
            return float(self.ctx["retained"])
        mu = float(self.ctx.get("mu", 0.0))
        return max(0.0, 1.0 - mu)

    def null_tail(self, x, exact=False):
        x_eff = _guarded_x(x, exact=exact)
        return chi2_sf(x_eff, self._dof(), exact=exact)

    def miss_law(self, depth, c, exact=False):
        x = self.ctx.get("x")
        if x is None:
            raise ValueError("ctx['x'] (stage threshold) is required for miss_law")
        x_eff = _guarded_x(x, exact=exact)
        K_snr = float(self.ctx.get("K_snr", 0.24))
        L = self._span_L()
        eta = self._retained_factor()
        if exact:
            if flint is None:
                raise RuntimeError("python-flint is required for exact=True mode")
            with flint.ctx.workprec(256):
                ca = flint.arb(str(c))
                gc = ((1 + ca * ca) ** 2 / 4 + ca * ca) / flint.arb("0.8")
                da = flint.arb(str(depth))
                lam = flint.arb(str(K_snr)) * flint.arb(str(L)) * gc * flint.arb(str(eta)) / (da * da)
                return ncx2_cdf(x_eff, self._dof(), lam, exact=True)
        lam = K_snr * L * g_of_c(float(c)) * eta / (float(depth) ** 2)
        return ncx2_cdf(x_eff, self._dof(), lam, exact=False)


@register
class IncohDirectTwin(_CombinerTwinBase):
    kind = "INCOH_DIRECT"

    def counts(self):
        K = self._templates()
        N_act = int(self.ctx.get("N_active", self._N()))
        return {
            "units": {"template": K, "sum_term": K * N_act},
            "fft_calls": {},
            "templates": K,
            "m_max": self._m_max(),
        }

    def memory_bytes(self):
        N = self._N()
        Nf = int(self.ctx.get("n_f", 4096))
        nthreads = int(self.ctx.get("nthreads", 1))
        var = self.spec.get("variant", "auto")
        use_row = (var == "row") or (var in ("auto", "bcc") and N >= 24)
        row_bytes = round_up(Nf, VN_ROW_PAD_FLOATS) * 4 if use_row else 0
        per_thread = row_bytes + 3 * N * 8
        return round_up(N * 4, VN_ALIGN) + nthreads * round_up(per_thread, VN_ALIGN)


@register
class IncohTreeTwin(_CombinerTwinBase):
    kind = "INCOH_TREE"

    def _tree_params(self):
        tree = self.spec.get("tree", {})
        N = self._N()
        G_inc = int(tree.get("G_inc", self.ctx.get("tree_G_inc", 1)))
        L_tree = int(tree.get("L", self.ctx.get("tree_L", 0)))
        if L_tree == 0:
            leaves = (N + G_inc - 1) // G_inc
            while (1 << L_tree) < leaves:
                L_tree += 1
        var = self.spec.get("variant", "auto")
        if var in ("fdmt", "mc_fdmt"):
            M_s = 0
        else:
            M_s = int(tree.get("Ms", self.ctx.get("tree_Ms", 0)))
            if L_tree < 2:
                M_s = 0
        TF = int(tree.get("TF", self.ctx.get("tree_TF", 512)))
        if TF < 64:
            TF = 512
        return L_tree, G_inc, M_s, TF

    def counts(self):
        L_tree, G_inc, M_s, TF = self._tree_params()
        if "c1_lo" in self.ctx and "c1_hi" in self.ctx and "n_f" in self.ctx:
            Nf = int(self.ctx["n_f"])
            c1_lo, c1_hi = int(self.ctx["c1_lo"]), int(self.ctx["c1_hi"])
            c2_lo = int(self.ctx.get("c2_lo", 0))
            c2_hi = int(self.ctx.get("c2_hi", 1))
            c3_cnt = int(self.ctx.get("c3_count", 1))
            mid_slope = float(self.ctx.get("mid_slope", 0.0))
            K, nodes = exact_tree_counts(L_tree, G_inc, M_s, Nf, c1_lo, c1_hi, c2_lo, c2_hi, c3_cnt, TF, mid_slope)
        else:
            K = self._templates()
            R_cs = 2 * M_s + 1
            nodes_per_tpl = (
                (float(G_inc - 1) / float(G_inc)) * (1.0 / R_cs)
                + (float(max(L_tree - 1, 0)) / R_cs)
                + 1.0
            )
            nodes = int(round(K * nodes_per_tpl))
        return {
            "units": {"template": K, "tree_node": nodes},
            "fft_calls": {},
            "templates": K,
            "m_max": self._m_max(),
        }

    def memory_bytes(self):
        L_tree, G_inc, M_s, TF = self._tree_params()
        M_tree = 1 << L_tree
        M_half = max(1, M_tree >> 1) if L_tree >= 1 else 1
        M_seg = M_tree * G_inc
        max_mint = M_s
        max_mid = int(self.ctx.get("max_mid_shift", M_tree))
        max_rsh = M_half + max_mint
        halo_L = round_up(M_half + max_rsh + max_mid + 16, 8)
        halo_R = round_up(max_mint + max_mid + 16, 8)
        stride = round_up(halo_L + TF + halo_R, 16)
        half_bytes = M_half * stride * 4
        if max_mint > 0 and M_half >= 2:
            mod_h = M_half - 1
            qh_lo, _ = _floor_divmod(-2 * max_mint, mod_h)
            qh_hi, _ = _floor_divmod((M_half - 1) + 2 * max_mint, mod_h)
            n_qh = qh_hi - qh_lo + 1
            bnd_rows = min(M_half, 2 * max_mint + 2)
            sl_sr_bytes = 2 * (half_bytes + (n_qh - 1) * bnd_rows * stride * 4)
        else:
            sl_sr_bytes = half_bytes
        edge_bytes = M_seg * stride * 4
        ptr_bytes = M_seg * 24
        nthreads = int(self.ctx.get("nthreads", 1))
        return nthreads * (2 * half_bytes + sl_sr_bytes + edge_bytes + ptr_bytes)


@register
class CohSegcombTwin(_CombinerTwinBase):
    kind = "COH_SEGCOMB"

    def _G(self):
        return int(self.spec.get("G", self.ctx.get("G", 1)))

    def counts(self):
        K = self._templates()
        N = self._N()
        G = self._G()
        M_act = int(self.ctx.get("M_active", N * G))
        var = self.spec.get("variant", "auto")
        if var == "xfft":
            n_blocks = int(self.ctx.get("n_blocks", K))
            N_fft = int(self.ctx.get("N_fft", 0))
            if N_fft <= 0:
                N_fft = 1
                while N_fft < G:
                    N_fft <<= 1
            cls = fft_class(N_fft)
            n_ffts = 2 * n_blocks * N
            active_terms = n_blocks * M_act
            flops = active_terms * 52 + n_blocks * 300 + K * (8 * N + 20)
            return {
                "units": {
                    "template": K,
                    "fft_call": n_ffts,
                    "child_term": active_terms,
                    "segcomb_flop": flops,
                },
                "fft_calls": {cls: n_ffts} if cls >= 0 else {},
                "templates": K,
                "m_max": self._m_max(),
            }
        return {
            "units": {
                "template": K,
                "child_term": K * M_act,
                "segcomb_flop": K * (52 * M_act + 300),
            },
            "fft_calls": {},
            "templates": K,
            "m_max": self._m_max(),
        }

    def memory_bytes(self):
        G = self._G()
        n_col = int(self.ctx.get("n_col", 1))
        nthreads = int(self.ctx.get("nthreads", 1))
        var = self.spec.get("variant", "auto")
        base = n_col * 16 + self._N() * 16
        if var == "xfft":
            N_fft = int(self.ctx.get("N_fft", 1 << max(0, (G - 1).bit_length())))
            base += nthreads * (4 * G * 8 + 3 * N_fft * 8)
        return base + 4096 * 64


@register
class CohDirectTwin(_CombinerTwinBase):
    kind = "COH_DIRECT"

    def counts(self):
        K = self._templates()
        N = self._N()
        G = int(self.spec.get("G", self.ctx.get("G", 1)))
        var = self.spec.get("variant", "auto")
        emit = self.ctx.get("emit", "power")
        units = {"template": K}
        if var == "dft" or (emit == "complex" and G > 1):
            M_act = int(self.ctx.get("M_active", N * G))
            units["child_term"] = K * M_act
        elif emit == "complex":
            units["fstat_bin"] = K * N
        return {
            "units": units,
            "fft_calls": {},
            "templates": K,
            "m_max": self._m_max(),
        }

    def memory_bytes(self):
        return 4096 * 64


@register
class MaxplusTrackTwin(_CombinerTwinBase):
    kind = "MAXPLUS_TRACK"

    def _G(self):
        return int(self.spec.get("G", self.ctx.get("G", 1)))

    def _span_L(self):
        if "L" in self.ctx:
            return float(self.ctx["L"])
        if "T" in self.ctx:
            return self._N() * float(self.ctx["T"])
        return self._N() * self._G() * float(self.ctx.get("T_seg", 1.0))

    def _wander(self):
        w = self.ctx.get("wander", {})
        delta = w.get("delta", self.ctx.get("delta", [0, 0]))
        d_minus = int(self.ctx.get("delta_minus", delta[0]))
        d_plus = int(self.ctx.get("delta_plus", delta[1]))
        J = int(self.ctx.get("J", w.get("J", 0)))
        J_cells = int(self.ctx.get("J_cells", w.get("J_cells", 0)))
        return d_minus, d_plus, J, J_cells

    def paths_per_end_cell(self):
        """Exact upper bound on the number of admissible (delta-, delta+, J) paths ending at one cell."""
        N = self._N()
        if N <= 1:
            return 1
        d_minus, d_plus, J, J_cells = self._wander()
        W = d_minus + d_plus + 1
        paths = W ** (N - 1)
        if J == 1 and J_cells > 0:
            overlap = max(0, min(J_cells, d_minus) - max(-J_cells, -d_plus) + 1)
            w_jump_extra = max(0, (2 * J_cells + 1) - overlap)
            paths += (N - 1) * w_jump_extra * (W ** (N - 2))
        return paths

    def counts(self):
        N = self._N()
        G = self._G()
        _, _, J, _ = self._wander()
        if "n_baselines" in self.ctx and "n_f" in self.ctx:
            K = int(self.ctx["n_baselines"]) * int(self.ctx["n_f"])
        else:
            K = self._templates()
        n_bnd = max(N - 1, 0)
        units = {"template": K, "maxplus_cell": (1 + J) * K * n_bnd}
        if self.ctx.get("emit") == "complex" or G > 1:
            M_act = int(self.ctx.get("M_active", N * G))
            units["child_term"] = K * M_act
            units["segcomb_flop"] = K * (52 * M_act + 300)
        return {
            "units": units,
            "fft_calls": {},
            "templates": K,
            "m_max": self._m_max(),
        }

    def null_tail(self, x, exact=False):
        """Union-bound upper bound on P0(S_end >= x (1 - VN_THRESH_GUARD)) for one (baseline, end_cell)."""
        x_eff = _guarded_x(x, exact=exact)
        n_paths = self.paths_per_end_cell()
        p1 = chi2_sf(x_eff, self._dof(), exact=exact)
        if exact:
            with flint.ctx.workprec(256):
                val = flint.arb(n_paths) * p1
                if val > 1:
                    val = flint.arb(1)
                return val
        return min(1.0, float(n_paths) * p1)

    def union_bound_threshold(self, alpha=0.01, n_templates=None):
        """Solve n_templates * paths_per_end_cell * P(chi2_{4N} >= x_eff) = alpha in log-space (no underflow)."""
        dof = self._dof()
        K = self._templates() if n_templates is None else int(n_templates)
        log_trials = math.log(K) + math.log(self.paths_per_end_cell())
        target = math.log(alpha) - log_trials

        def f(x_eff):
            return chi2_logsf(x_eff, dof) - target

        hi = float(dof) + 4.0 * max(1.0, -target) + 20.0 * math.sqrt(float(dof) * max(1.0, -target)) + 100.0
        while f(hi) > 0.0:
            hi *= 2.0
        x_eff = optimize.brentq(f, float(dof), hi, xtol=1e-9, rtol=1e-11)
        return x_eff / (1.0 - VN_THRESH_GUARD)

    def polymer_factor_mc(self, n_f=512, alpha=0.01, reps=200, seed=7):
        """Monte Carlo null maxima of the exact max-plus DP vs union-bound threshold; returns the polymer factor."""
        N = self._N()
        d_minus, d_plus, J, J_cells = self._wander()
        rng = np.random.default_rng(seed)
        maxima = np.empty(reps, dtype=np.float64)

        def _runmax(arr, a, b):
            if a == 0 and b == 0:
                return arr.copy()
            n = len(arr)
            a_c = min(a, n - 1)
            b_c = min(b, n - 1)
            out = arr.copy()
            for sh in range(1, a_c + 1):
                out[sh:] = np.maximum(out[sh:], arr[:-sh])
            for sh in range(1, b_c + 1):
                out[:-sh] = np.maximum(out[:-sh], arr[sh:])
            return out

        for r in range(reps):
            V0 = rng.chisquare(4.0, size=n_f)
            V1 = V0.copy() if J == 1 else None
            for _ in range(1, N):
                emit = rng.chisquare(4.0, size=n_f)
                if J == 0:
                    V0 = emit + _runmax(V0, d_plus, d_minus)
                else:
                    M0 = _runmax(V0, d_plus, d_minus)
                    MJ = _runmax(V0, J_cells, J_cells)
                    M1 = _runmax(V1, d_plus, d_minus)
                    V0 = emit + M0
                    V1 = emit + np.maximum(M1, MJ)
            maxima[r] = float(np.max(V1 if J == 1 else V0))

        q_mc = float(np.quantile(maxima, 1.0 - alpha))
        med = float(np.median(maxima))
        ub = self.union_bound_threshold(alpha=alpha, n_templates=n_f)
        p_emp = float(np.mean(maxima >= ub))
        dof = float(self._dof())
        excess_ratio = (ub - dof) / (q_mc - dof) if q_mc > dof else float("nan")
        return {
            "N": N,
            "n_f": n_f,
            "delta": [d_minus, d_plus],
            "J": J,
            "J_cells": J_cells,
            "reps": reps,
            "alpha": alpha,
            "median": med,
            "q_mc": q_mc,
            "ub": ub,
            "p_emp": p_emp,
            "v_med": med / N,
            "v_mc": q_mc / N,
            "v_ub": ub / N,
            "excess_ratio": excess_ratio,
        }

    def memory_bytes(self):
        d_minus, d_plus, J, J_cells = self._wander()
        Nf = int(self.ctx.get("n_f", 4096))
        nthreads = int(self.ctx.get("nthreads", 1))
        a_max = min(Nf - 1, max(d_plus, J_cells if J else 0))
        b_max = min(Nf - 1, max(d_minus, J_cells if J else 0))
        W_max = a_max + b_max + 1
        vh_len = round_up(Nf + a_max + b_max + 16, max(W_max, 16))
        row_pad = round_up(Nf, VN_ROW_PAD_FLOATS)
        use_naive = self.spec.get("variant", "auto") == "naive"
        per_thread = ((6 if J else 3) * row_pad + (0 if use_naive else 3 * vh_len)) * 4
        return nthreads * per_thread
