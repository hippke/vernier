-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScCauchy
import GwPaper.SpVander2

/-!
# SpCauchy2

Cauchy squares of `sbBesF 0` and `sbBesF 1`.
Plan: copy of `ScCauchy.sc_hasSum_serFun2_sq` (`HasSum.mul` / `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`)
with the coefficient identities of `SpVander2`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg


theorem sp_cauchy_gen (a : ℕ) (z : ℝ) (c : ℕ → ℝ)
    (hc : ∀ k, ∑ ij ∈ antidiagonal k, (1 : ℝ) / (((ij.1.factorial : ℝ) * (ij.1 + a).factorial) *
      ((ij.2.factorial : ℝ) * (ij.2 + a).factorial)) = c k) :
    HasSum (fun k : ℕ => c k * z ^ k) (sbBesF a z ^ 2) := by
  set f : ℕ → ℝ := fun j => z ^ j / ((j.factorial : ℝ) * ((j + a).factorial : ℝ)) with hf
  have hnorm : Summable (fun j => ‖f j‖) := by
    have := sc_serTerm_summable a |z|
    refine this.congr (fun j => ?_)
    simp only [hf, norm_div, norm_pow, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm
  have hsum := summable_sum_mul_antidiagonal_of_summable_norm' hnorm hnorm.of_norm hnorm hnorm.of_norm
  have hinner : ∀ k : ℕ, ∑ kl ∈ antidiagonal k, f kl.1 * f kl.2 = c k * z ^ k := by
    intro k
    rw [← hc k, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ij hij => ?_)
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    simp only [hf]
    rw [← h, pow_add]
    field_simp
  have hsum' : Summable (fun k : ℕ => c k * z ^ k) := hsum.congr hinner
  have : sbBesF a z ^ 2 = ∑' k : ℕ, c k * z ^ k := by
    rw [sq]
    unfold sbBesF
    rw [hprod]
    exact tsum_congr hinner
  rw [this]
  exact hsum'.hasSum

theorem sp_hasSum_besF0_sq (z : ℝ) :
    HasSum (fun k : ℕ => spA k / (k.factorial : ℝ) * z ^ k) (sbBesF 0 z ^ 2) := by
  exact sp_cauchy_gen 0 z _ sp_antidiag_A

theorem sp_hasSum_besF1_sq (z : ℝ) :
    HasSum (fun k : ℕ => spCE2 k / (2 * ((k + 1).factorial : ℝ)) * z ^ k) (sbBesF 1 z ^ 2) := by
  exact sp_cauchy_gen 1 z _ sp_antidiag_E

end GwPaper.Sp
