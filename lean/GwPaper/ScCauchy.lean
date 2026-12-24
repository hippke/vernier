-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScVander
import GwPaper.ScSerFun

/-!
# Sc package `ScCauchy`: the square of `scSerFun 2`

`scSerFun 2 z ^ 2 = Σ_k scCE k / (2 (k+2)!) · z^k` (every real `z`), as a `HasSum`.

Source: `ScDefs.lean` header (energy series).

## Proof plan
Let `f j = z^j/(j!(j+2)!)`. `Summable (‖f ·‖)` (`sc_serTerm_summable 2 |z|` and `|f j| = |z|^j/...`).
Cauchy product: `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm` gives
`(∑' f)(∑' f) = ∑' k, Σ_{ij ∈ antidiagonal k} f ij.1 * f ij.2`, and summability of the right side
(`summable_norm_sum_mul_antidiagonal_of_summable_norm` or `summable_sum_mul_antidiagonal_of_summable_norm`).
Each inner sum is `z^k · Σ_{i+j=k} 1/(i!(i+2)!j!(j+2)!)` (`pow_add` with `ij.1 + ij.2 = k` from
`Finset.mem_antidiagonal`), then `sc_antidiag_coef`. Conclude with `Summable.hasSum` and `sq`.
-/

open Real Finset

namespace GwPaper.Sg

theorem sc_hasSum_serFun2_sq (z : ℝ) :
    HasSum (fun k : ℕ => scCE k / (2 * ((k + 2).factorial : ℝ)) * z ^ k) (scSerFun 2 z ^ 2) := by
  set f : ℕ → ℝ := fun j => z ^ j / ((j.factorial : ℝ) * ((j + 2).factorial : ℝ)) with hf
  have hnorm : Summable (fun j => ‖f j‖) := by
    have := sc_serTerm_summable 2 |z|
    refine this.congr (fun j => ?_)
    simp only [hf, norm_div, norm_pow, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm
  have hsum := summable_sum_mul_antidiagonal_of_summable_norm' hnorm hnorm.of_norm hnorm hnorm.of_norm
  have hinner : ∀ k : ℕ, ∑ kl ∈ antidiagonal k, f kl.1 * f kl.2
      = scCE k / (2 * ((k + 2).factorial : ℝ)) * z ^ k := by
    intro k
    rw [← sc_antidiag_coef k, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ij hij => ?_)
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    simp only [hf]
    rw [← h, pow_add]
    field_simp
  have hsum' : Summable (fun k : ℕ => scCE k / (2 * ((k + 2).factorial : ℝ)) * z ^ k) :=
    hsum.congr hinner
  have : scSerFun 2 z ^ 2 = ∑' k : ℕ, scCE k / (2 * ((k + 2).factorial : ℝ)) * z ^ k := by
    rw [sq]
    unfold scSerFun
    rw [hprod]
    exact tsum_congr hinner
  rw [this]
  exact hsum'.hasSum

end GwPaper.Sg
