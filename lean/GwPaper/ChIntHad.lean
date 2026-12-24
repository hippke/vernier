-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChHadamard

/-!
# Ch: interior, Hadamard in the rotated basis with the tail event (U7 Lemma T2)

For `r ≥ ȳ`: `det(negS) 1{negS ⪰ 0} ≤ Π e_i + |Π e_i| 1_E`, `e_i = r - a_i - R_i/r`, `E = ∪_i {ȳ < a_i + R_i/ȳ}`.

## Proof plan
* `ch_rot_orth`: `chRotᵀ chRot = 1` (exact rationals: `ext i j; fin_cases i <;> fin_cases j; norm_num [chRot]`).
* `ch_rot_diag`: `(chRotᵀ negS chRot)_ii = chEi i r ξ'` (`Matrix.mul_apply`; `Σ_ab p_a p_b δ_ab r = r` by orthogonality,
  `Σ_ab p_a p_b β_ab = -chAi` by definition of `chAlpha`, the rank-one parts give `chQi², chCi², chDi²`).
* `ch_int_pt`: `det(Rᵀ N R) = det N` (`det Rᵀ det R = 1`), PSD preserved; `ch_hadamard3` on `Rᵀ N R`: `det N ≤ Π e_i`
  with all `e_i ≥ 0`. U7's two elementary facts (`GwU7.hadamard_pos_part_le`: `Π (e_i)₊ ≤ Π e_i + |Π e_i| 1{∃ e_i < 0}`;
  `GwU7.neg_diag_event`: `e_i < 0`, `r ≥ ȳ > 0`, `R_i ≥ 0` ⇒ `ȳ < a_i + R_i/ȳ`) are re-proved here (a few lines each,
  case analysis + `nlinarith`). If `N` is not PSD the left side is `0` and the right side is `≥ 0` (if some `e_i < 0`
  the indicator is `1`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ch_rot_orth : chRotᵀ * chRot = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chRot, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

theorem ch_rot_diag (i : Fin 3) (r : ℝ) (ξ' : Noise' → ℝ) :
    (chRotᵀ * chNegS r ξ' * chRot) i i = chEi i r ξ' := by
  have horth : ∑ a, chRot a i * chRot a i = 1 := by
    have h := congrFun (congrFun ch_rot_orth i) i
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at horth ⊢
  simp only [chNegS, chBeta, chEi, chAi, chRi, chQi, chCi, chDi, chAlpha, Fin.sum_univ_three,
    Fin.sum_univ_six]
  simp only [Fin.reduceEq, Fin.isValue, ↓reduceIte]
  linear_combination r * horth

theorem ch_int_pt {r : ℝ} (hr : chYb ≤ r) (ξ' : Noise' → ℝ) :
    chDetPos (chNegS r ξ') ≤ (∏ i, chEi i r ξ') +
      |∏ i, chEi i r ξ'| * (if ∃ i, chYb < chAi i ξ' + chRi i ξ' / chYb then 1 else 0) := by
  have hy : (0 : ℝ) < chYb := by norm_num [chYb]
  have hr0 : 0 < r := lt_of_lt_of_le hy hr
  have hind : ∀ i, chEi i r ξ' < 0 → ∃ i, chYb < chAi i ξ' + chRi i ξ' / chYb :=
    fun i hi => ⟨i, by
      have hR : 0 ≤ chRi i ξ' := by unfold chRi; positivity
      have h1 : chRi i ξ' / r ≤ chRi i ξ' / chYb := div_le_div_of_nonneg_left hR hy hr
      unfold chEi at hi
      linarith⟩
  have hprod : (∏ i, chEi i r ξ') = chEi 0 r ξ' * chEi 1 r ξ' * chEi 2 r ξ' := by
    simp [Fin.prod_univ_three]
  by_cases hP : (chNegS r ξ').PosSemidef
  · have hdet : (chRotᵀ * chNegS r ξ' * chRot).det = (chNegS r ξ').det := by
      have h1 : (chRotᵀ).det * (chRot).det = 1 := by
        rw [← Matrix.det_mul, ch_rot_orth, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul]
      calc (chRotᵀ).det * (chNegS r ξ').det * chRot.det
          = ((chRotᵀ).det * chRot.det) * (chNegS r ξ').det := by ring
        _ = _ := by rw [h1, one_mul]
    have hM : (chRotᵀ * chNegS r ξ' * chRot).PosSemidef := by
      have := hP.conjTranspose_mul_mul_same chRot
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hh := ch_hadamard3 _ hM
    rw [hdet, ch_rot_diag, ch_rot_diag, ch_rot_diag] at hh
    have : chDetPos (chNegS r ξ') = (chNegS r ξ').det := if_pos hP
    rw [this, hprod]
    have h0 : 0 ≤ |chEi 0 r ξ' * chEi 1 r ξ' * chEi 2 r ξ'| *
        (if ∃ i, chYb < chAi i ξ' + chRi i ξ' / chYb then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    linarith
  · have : chDetPos (chNegS r ξ') = 0 := if_neg hP
    rw [this]
    by_cases hneg : (∏ i, chEi i r ξ') < 0
    · have hex : ∃ i, chEi i r ξ' < 0 := by
        by_contra hc
        push_neg at hc
        exact absurd (Finset.prod_nonneg fun i _ => hc i) (not_le.2 hneg)
      obtain ⟨i, hi⟩ := hex
      rw [if_pos (hind i hi), abs_of_neg hneg]
      linarith
    · push_neg at hneg
      split_ifs <;> positivity

end GwPaper.Cr
