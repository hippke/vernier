-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IdSigDet
import GwPaper.IdRiemann
import GwPaper.IbMain

/-!
# IdSigBounds (sub-part Id, group Ik): Riemann brackets of the detection probability

The node forms match Ic's `ic_det_lo_*` (left nodes `k/K`, `GwQ1.Bnd`) and `ic_det_hi_*`
(right nodes `(k+1)/K`, `1 - cdfLo`), and `GwQ5.hpow_kernel` (left nodes, `K = 20000`, `J = 110`).
* `id_sigDet_ge_left`: `(1/K) Σ_{k<K} Bnd J t λ(D, k/K) ≤ sigDet D t`;
* `id_sigDet_le_right`: `sigDet D t ≤ (1/K) Σ_{k<K} (1 - cdfLo λ(D,(k+1)/K) t J)`.

## Proof plan
Let `f c := Qtail t (lamOf D c)`, monotone on `[0,1]` (`id_detf_monotoneOn D ht`); `rw [idg_sigDet_eq D ht]`.
* left: `(Σ Bnd …)/K ≤ (Σ f (k/K))/K` by `div_le_div_of_nonneg_right (sum_le_sum fun k _ =>
  GwQ1.Bnd_le_Qtail J ht (GwQ1.lamOf_nonneg _ _)) (Nat.cast_nonneg K)`, then `id_left_sum_le_integral hf hK`.
* right: `id_integral_le_right_sum hf hK`, then termwise `ib_Qtail_le (GwQ1.lamOf_nonneg _ _) ht J`.
-/

open MeasureTheory Real Set Finset

noncomputable section

namespace GwPaper.Ik

/-- Lower Riemann bracket of the detection probability (left nodes, truncated Abel bound). -/
theorem id_sigDet_ge_left (D : ℝ) {t : ℝ} (ht : 0 ≤ t) (J : ℕ) {K : ℕ} (hK : 0 < K) :
    (∑ k ∈ range K, GwQ1.Bnd J t (GwQ1.lamOf D ((k : ℝ) / K))) / K ≤ sigDet D t := by
  rw [idg_sigDet_eq D ht]
  have hsum : (∑ k ∈ range K, GwQ1.Bnd J t (GwQ1.lamOf D ((k : ℝ) / K)))
      ≤ ∑ k ∈ range K, GwQ1.Qtail t (GwQ1.lamOf D ((k : ℝ) / K)) :=
    sum_le_sum fun k _ => GwQ1.Bnd_le_Qtail J ht (GwQ1.lamOf_nonneg _ _)
  calc (∑ k ∈ range K, GwQ1.Bnd J t (GwQ1.lamOf D ((k : ℝ) / K))) / K
      ≤ (∑ k ∈ range K, GwQ1.Qtail t (GwQ1.lamOf D ((k : ℝ) / K))) / K :=
        div_le_div_of_nonneg_right hsum (Nat.cast_nonneg K)
    _ ≤ ∫ c in (0 : ℝ)..1, GwQ1.Qtail t (GwQ1.lamOf D c) :=
        id_left_sum_le_integral (id_detf_monotoneOn D ht) hK

/-- Upper Riemann bracket of the detection probability (right nodes, `Qtail ≤ 1 - cdfLo`). -/
theorem id_sigDet_le_right (D : ℝ) {t : ℝ} (ht : 0 ≤ t) (J : ℕ) {K : ℕ} (hK : 0 < K) :
    sigDet D t ≤ (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf D (((k : ℝ) + 1) / K)) t J)) / K := by
  rw [idg_sigDet_eq D ht]
  have hsum : (∑ k ∈ range K, GwQ1.Qtail t (GwQ1.lamOf D (((k : ℝ) + 1) / K)))
      ≤ ∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf D (((k : ℝ) + 1) / K)) t J) :=
    sum_le_sum fun k _ => ib_Qtail_le (GwQ1.lamOf_nonneg _ _) ht J
  calc (∫ c in (0 : ℝ)..1, GwQ1.Qtail t (GwQ1.lamOf D c))
      ≤ (∑ k ∈ range K, GwQ1.Qtail t (GwQ1.lamOf D (((k : ℝ) + 1) / K))) / K :=
        id_integral_le_right_sum (id_detf_monotoneOn D ht) hK
    _ ≤ (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf D (((k : ℝ) + 1) / K)) t J)) / K :=
        div_le_div_of_nonneg_right hsum (Nat.cast_nonneg K)

end GwPaper.Ik
