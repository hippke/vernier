-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# Ta package `TaQformLDL`: certified metric domination by an explicit factorisation (extra statement)

`gap_law.stage_gap_factors` computes the amplification `amp = λ_max(g_full⁻¹ g_S)` in floating point (and drops
near-null directions of `g_full`), so `m_S(δ) ≤ amp · m_full(δ)` is not certified as computed. A rigorous check:
exhibit `L`, `d ≥ 0` with `a N - M = Lᵀ diag(d) L` (exact rationals, e.g. an `LDLᵀ` decomposition); then
`qform M x ≤ a · qform N x` for every `x`. Tf can use it for `hgen` (`M` = sample phase metric pulled back by the
lattice generator, `N` = `(4μ/5) I`).

* `ta_qform_le_of_ldl`.

## Proof plan
`a qform N x - qform M x = Σ_a Σ_b x a (a N - M) a b x b = Σ_k d k (Σ_i L k i x i)²`: unfold `qform`,
`Fin.sum_univ_three` everywhere, rewrite `M a b = a N a b - Σ_k L k a d k L k b` (from `h`), `ring_nf`; or
`Finset.mul_sum`/`Finset.sum_comm` in general form. Each term `d k (..)² ≥ 0` (`mul_nonneg (hd k) (sq_nonneg _)`);
`linarith`.
-/

open Finset

namespace GwPaper.Ct

theorem ta_qform_le_of_ldl (M N L : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (a : ℝ) (hd : ∀ k, 0 ≤ d k)
    (h : ∀ i j, a * N i j - M i j = ∑ k, L k i * d k * L k j) (x : Fin 3 → ℝ) :
    qform M x ≤ a * qform N x := by
  have hM : ∀ i j, M i j = a * N i j - ∑ k, L k i * d k * L k j := fun i j => by linarith [h i j]
  have key : a * qform N x - qform M x = ∑ k, d k * (∑ i, L k i * x i) ^ 2 := by
    unfold qform
    simp only [hM, Fin.sum_univ_three]
    ring
  have hnn : 0 ≤ ∑ k, d k * (∑ i, L k i * x i) ^ 2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hd k) (sq_nonneg _))
  linarith

end GwPaper.Ct
