-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwQ6.Garble

/-!
# Cb: the law of `|a z + b W|²` depends on `z` only through `|z|²` (it is Q6's garbling kernel)

For `b ≠ 0` and `W ~ eta4`: `|a z + b W|² = b² Σ_k (W_k + (a/b) z_k)²` and Q6's
`garb a b (|z|², W) = b² ((W₀ + (a/b)√|z|²)² + W₁² + W₂² + W₃²)` have the same law, namely the image of
`ncx2((a/b)² |z|²)` under `y ↦ b² y` (Q4 `GwQ1.law_sumsq_eq_ncx2`).

## Proof plan
* `cbGarbLaw_ncx2_left`: `fun w => twoF (a • z + b • w) = (fun y => b ^ 2 * y) ∘ (fun w => Σ_k (w k + (a/b) z k)²)`
  (`funext`, unfold `twoF`, `Pi.add_apply`, `Pi.smul_apply`, `Finset.mul_sum`, `field_simp`, `ring`);
  `← Measure.map_map` (both maps measurable: `fun_prop`/`Continuous.measurable`), then
  `GwQ1.law_sumsq_eq_ncx2 _ _ rfl`-style with `lam = ((a/b)^2 * twoF z).toNNReal`
  (`Σ_k ((a/b) z k)² = (a/b)² twoF z`, `Real.coe_toNNReal _ (by positivity)`).
* `cbGarbLaw_ncx2_right`: same for `garb` with the shift `m = ![ (a/b) √(max (twoF z) 0), 0, 0, 0 ]`
  (`Σ m_k² = (a/b)² twoF z` by `Real.sq_sqrt`, `cbTwoF_nonneg`-type fact `0 ≤ twoF z` by `positivity`).
* `cbGarbLaw`: combine. (`GwQ6.eta4` and `eta4` are the same measure; `rfl`.)
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbGarbLaw_ncx2_left (a : ℝ) {b : ℝ} (hb : b ≠ 0) (z : V4) :
    eta4.map (fun w => twoF (a • z + b • w)) =
      (GwQ1.ncx2 ((a / b) ^ 2 * twoF z).toNNReal).map (fun y => b ^ 2 * y) := by
  have hF : Measurable fun w : V4 => ∑ k, (w k + (a / b) * z k) ^ 2 := by fun_prop
  have hg : Measurable fun y : ℝ => b ^ 2 * y := by fun_prop
  have hfun : (fun w : V4 => twoF (a • z + b • w)) =
      (fun y : ℝ => b ^ 2 * y) ∘ (fun w : V4 => ∑ k, (w k + (a / b) * z k) ^ 2) := by
    funext w
    simp only [Function.comp, twoF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    ring
  have hnn : 0 ≤ (a / b) ^ 2 * twoF z := mul_nonneg (sq_nonneg _) (by unfold twoF; positivity)
  have hlam : ∑ k, ((a / b) * z k) ^ 2 = (((a / b) ^ 2 * twoF z).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ hnn]
    unfold twoF
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hL : eta4.map (fun w : V4 => ∑ k, (w k + (a / b) * z k) ^ 2) =
      GwQ1.ncx2 ((a / b) ^ 2 * twoF z).toNNReal :=
    GwQ1.law_sumsq_eq_ncx2 (fun k => (a / b) * z k) _ hlam
  rw [hfun, ← Measure.map_map hg hF, hL]

theorem cbGarbLaw_ncx2_right (a : ℝ) {b : ℝ} (hb : b ≠ 0) (z : V4) :
    eta4.map (fun w => GwQ6.garb a b (twoF z, w)) =
      (GwQ1.ncx2 ((a / b) ^ 2 * twoF z).toNNReal).map (fun y => b ^ 2 * y) := by
  have hnn : 0 ≤ (a / b) ^ 2 * twoF z := mul_nonneg (sq_nonneg _) (by unfold twoF; positivity)
  have hmax : max (twoF z) 0 = twoF z := max_eq_left (by unfold twoF; positivity)
  have hF : Measurable fun w : V4 =>
      ∑ k, (w k + (fun k : Fin 4 => if k = 0 then a / b * √(max (twoF z) 0) else 0) k) ^ 2 := by
    fun_prop
  have hg : Measurable fun y : ℝ => b ^ 2 * y := by fun_prop
  have hfun : (fun w : V4 => GwQ6.garb a b (twoF z, w)) =
      (fun y : ℝ => b ^ 2 * y) ∘ (fun w : V4 =>
        ∑ k, (w k + (fun k : Fin 4 => if k = 0 then a / b * √(max (twoF z) 0) else 0) k) ^ 2) := by
    funext w
    simp only [Function.comp, GwQ6.garb, Fin.sum_univ_four]
    simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false, add_zero, sq]
  have hlam : ∑ k, (fun k : Fin 4 => if k = 0 then a / b * √(max (twoF z) 0) else 0) k ^ 2 =
      (((a / b) ^ 2 * twoF z).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ hnn]
    simp only [Fin.sum_univ_four, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    rw [mul_pow, Real.sq_sqrt (le_max_right _ _), hmax]
    ring_nf
  have hL : eta4.map (fun w : V4 =>
        ∑ k, (w k + (fun k : Fin 4 => if k = 0 then a / b * √(max (twoF z) 0) else 0) k) ^ 2) =
      GwQ1.ncx2 ((a / b) ^ 2 * twoF z).toNNReal :=
    GwQ1.law_sumsq_eq_ncx2 _ _ hlam
  rw [hfun, ← Measure.map_map hg hF, hL]

theorem cbGarbLaw (a : ℝ) {b : ℝ} (hb : b ≠ 0) (z : V4) :
    eta4.map (fun w => twoF (a • z + b • w)) = eta4.map (fun w => GwQ6.garb a b (twoF z, w)) := by
  rw [cbGarbLaw_ncx2_left a hb z, cbGarbLaw_ncx2_right a hb z]

end GwPaper.Cr
