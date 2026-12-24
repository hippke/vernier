-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmP16Ray
import GwPaper.CjP16

/-!
# CmRayBound: `‖G(t u)‖² ≤ cmRayP t₀ t₁ ql qh` from moment enclosures (package)

Plan. `cj_normSq_le_P16 (t • u)` and `cm_P16_smul`; termwise (`Finset.sum_le_sum`): for even `j`,
`t^{2j} D ≤ t₁^{2j} qh j` (`0 ≤ D ≤ qh j`, `0 ≤ t ≤ t₁`, `pow_le_pow_left`); for odd `j`, `-(t^{2j} D) ≤ -(t₀^{2j} ql j)`
(cases `ql j ≤ 0` / `≥ 0`; `D ≥ 0` from `CmP16Ray`'s nonnegativity remark — prove it here if not exported:
`cjDmom (2j) u = ¼∬ (φ(s)-φ(t))^{2j} ≥ 0` by `cj_Dmom_eq` and `Even.pow_nonneg`); `(-1)^j` by `Nat.even_or_odd`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cm_ray_bound (u : Θ) (t t0 t1 : ℝ) (ql qh : ℕ → ℝ) (ht0 : 0 ≤ t0) (ht : t0 ≤ t) (ht1 : t ≤ t1)
    (hq : ∀ j < 9, ql j ≤ cjDmom (2 * j) u ∧ cjDmom (2 * j) u ≤ qh j) :
    ‖cdG (t • u)‖ ^ 2 ≤ cmRayP t0 t1 ql qh := by
  have hD : ∀ j < 9, 0 ≤ cjDmom (2 * j) u := by
    intro j _
    rw [← cj_Dmom_eq (2 * j) u]
    refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun s _ => ?_)
    exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => Even.pow_nonneg (even_two_mul j) _
  have h0 : 0 ≤ t := le_trans ht0 ht
  have h1 : 0 ≤ t1 := le_trans h0 ht1
  have hsq := cj_normSq_le_P16 (t • u)
  rw [cm_P16_smul] at hsq
  refine le_trans hsq ?_
  unfold cmRayP
  refine Finset.sum_le_sum fun j hj => ?_
  have hj9 : j < 9 := Finset.mem_range.mp hj
  obtain ⟨hl, hh⟩ := hq j hj9
  have hDj := hD j hj9
  have hf : (0 : ℝ) < ((2 * j).factorial : ℝ) := by positivity
  have hpow : t ^ (2 * j) ≤ t1 ^ (2 * j) := pow_le_pow_left₀ h0 ht1 _
  have hpow0 : t0 ^ (2 * j) ≤ t ^ (2 * j) := pow_le_pow_left₀ ht0 ht _
  rw [show (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * (t ^ (2 * j) * cjDmom (2 * j) u)
      = (-1 : ℝ) ^ j * (t ^ (2 * j) * cjDmom (2 * j) u) / ((2 * j).factorial : ℝ) by ring]
  refine div_le_div_of_nonneg_right ?_ hf.le
  rcases Nat.even_or_odd j with hev | hod
  · have hmod : j % 2 = 0 := Nat.even_iff.mp hev
    rw [if_pos hmod, hev.neg_one_pow, one_mul]
    calc t ^ (2 * j) * cjDmom (2 * j) u ≤ t1 ^ (2 * j) * cjDmom (2 * j) u :=
          mul_le_mul_of_nonneg_right hpow hDj
      _ ≤ t1 ^ (2 * j) * qh j := mul_le_mul_of_nonneg_left hh (pow_nonneg h1 _)
  · have hmod : ¬ j % 2 = 0 := by
      have := Nat.odd_iff.mp hod
      omega
    rw [if_neg hmod, hod.neg_one_pow]
    have key : t0 ^ (2 * j) * ql j ≤ t ^ (2 * j) * cjDmom (2 * j) u := by
      rcases le_total (ql j) 0 with hq0 | hq0
      · have : t0 ^ (2 * j) * ql j ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht0 _) hq0
        have : 0 ≤ t ^ (2 * j) * cjDmom (2 * j) u := mul_nonneg (pow_nonneg h0 _) hDj
        linarith
      · calc t0 ^ (2 * j) * ql j ≤ t ^ (2 * j) * ql j := mul_le_mul_of_nonneg_right hpow0 hq0
          _ ≤ t ^ (2 * j) * cjDmom (2 * j) u := mul_le_mul_of_nonneg_left hl (pow_nonneg h0 _)
    linarith

end GwPaper.Cr
