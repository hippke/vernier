-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvDefs

/-!
# Nv: the truncation bracket of the noncentral chi-square tail

With `T_J = Σ_{j<J} p_j S_{j+1}` (`p_j = poisW (λ/2) j`, `S_j = chiSf j t`) and `P_J = Σ_{j<J} p_j`:
`T_J ≤ Bnd J t λ ≤ Qtail t λ ≤ UBnd J t λ = T_J + (1 - P_J) ≤ 1` for `t, λ ≥ 0`.

Proof plan.
* `sum_poisW_le_one`: `Σ_{j<J} poisW μ j ≤ ∑' = 1` (`sum_le_tsum` with `poisW_nonneg`,
  `GwQ1.summable_poisW`, `GwQ1.tsum_poisW`).
* `trunc_le_Bnd`: `GwQ1.Bnd_eq` and `chiSf (J+1) t * (1 - P_J) ≥ 0` (`GwQ1.chiSf_nonneg`,
  `sum_poisW_le_one`).
* `UBnd_eq`: unfold `GwQ9.UBnd`; `Finset.sum_sub_distrib`, `mul_sub`, `mul_one`; `ring`.
* `UBnd_le_one`: unfold; each term `p_j (1 - S_{j+1}) ≥ 0` (`GwQ1.chiSf_le_one`, `poisW_nonneg`),
  `Finset.sum_nonneg`.
* `trunc_le_Qtail`, `Qtail_le_UBnd'`: `trunc_le_Bnd` with `GwQ1.Bnd_le_Qtail`; `GwQ9.Qtail_le_UBnd`.
-/

open Real Finset GwQ1

namespace GwPaper.Nv

theorem sum_poisW_le_one {μ : ℝ} (hμ : 0 ≤ μ) (J : ℕ) : ∑ j ∈ range J, poisW μ j ≤ 1 := by
  have h := (summable_poisW μ).sum_le_tsum (range J) (fun i _ => poisW_nonneg hμ i)
  rwa [tsum_poisW] at h

theorem trunc_le_Bnd (J : ℕ) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    ∑ j ∈ range J, poisW (lam / 2) j * chiSf (j + 1) t ≤ Bnd J t lam := by
  rw [Bnd_eq]
  have h1 := sum_poisW_le_one (μ := lam / 2) (by positivity) J
  have h2 : 0 ≤ chiSf (J + 1) t * (1 - ∑ j ∈ range J, poisW (lam / 2) j) :=
    mul_nonneg (chiSf_nonneg _ ht) (by linarith)
  linarith

theorem UBnd_eq (J : ℕ) (t lam : ℝ) :
    GwQ9.UBnd J t lam = ∑ j ∈ range J, poisW (lam / 2) j * chiSf (j + 1) t +
      (1 - ∑ j ∈ range J, poisW (lam / 2) j) := by
  unfold GwQ9.UBnd
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

theorem UBnd_le_one (J : ℕ) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) : GwQ9.UBnd J t lam ≤ 1 := by
  unfold GwQ9.UBnd
  have h0 : 0 ≤ ∑ j ∈ range J, poisW (lam / 2) j * (1 - chiSf (j + 1) t) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (poisW_nonneg (by positivity) j) (sub_nonneg.2 (chiSf_le_one _ ht))
  linarith

theorem trunc_le_Qtail (J : ℕ) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    ∑ j ∈ range J, poisW (lam / 2) j * chiSf (j + 1) t ≤ Qtail t lam := by
  exact le_trans (trunc_le_Bnd J ht hlam) (Bnd_le_Qtail J ht hlam)

end GwPaper.Nv
