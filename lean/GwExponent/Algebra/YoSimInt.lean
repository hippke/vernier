-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoClipKer
import GwExponent.Algebra.YoPiDens

/-!
# The sign-side test as an integral against N(0, I) (package `YoSimInt`, part Yo)

Statements. For `L > 0`, any `g : (ι → ℝ) → ℝ` and signs `x`:
`simTest L g x = ∫ g(y) ∏ⱼ kerDens L (xⱼ) (yⱼ) dN(0, I)`; if `g` is measurable with values in `[0,1]`, then
`simTest L g x ∈ [0, 1]` (a randomised test on the sign side).

Proof plan.
* `yo_simTest_eq`: `unfold simTest simKer clipKer gNull`; `yo_integral_pi_withDensity (fun _ => gaussianReal 0 1)
  (fun j => kerDens L (x j))` with `measurable_kerDens`, `kerDens_nonneg hL`, `yo_integrable_kerDens hL`.
* `yo_simTest_mem`: `haveI := yo_simKer_isProb hL x`; `integral_nonneg` (from `g ≥ 0`) and
  `integral_mono` against the constant `1` (`integrable_const`, `g` integrable: bounded measurable, `Integrable.mono'`),
  `integral_const`, `measureReal_univ_eq_one`/`probReal_univ`, `smul_eq_mul`, `mul_one`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

theorem yo_simTest_eq {L : ℝ} (hL : 0 < L) (g : (ι → ℝ) → ℝ) (x : ι → Bool) :
    simTest L g x = ∫ y, g y * ∏ j, kerDens L (x j) (y j) ∂(gNull ι) := by
  have : ∀ _ : ι, IsProbabilityMeasure (gaussianReal 0 1) := fun _ => inferInstance
  unfold simTest simKer clipKer gNull
  exact yo_integral_pi_withDensity (fun _ => gaussianReal 0 1) (fun j => kerDens L (x j))
    (fun j => measurable_kerDens L (x j)) (fun j y => kerDens_nonneg hL (x j) y)
    (fun j => yo_integrable_kerDens hL (x j)) g

theorem yo_simTest_mem {L : ℝ} (hL : 0 < L) (g : (ι → ℝ) → ℝ) (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (x : ι → Bool) :
    0 ≤ simTest L g x ∧ simTest L g x ≤ 1 := by
  have := yo_simKer_isProb hL x
  have hint : Integrable g (simKer L x) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hg.aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg01 y).1]; exact (hg01 y).2)
  unfold simTest
  refine ⟨integral_nonneg fun y => (hg01 y).1, ?_⟩
  calc ∫ y, g y ∂(simKer L x) ≤ ∫ _y, (1 : ℝ) ∂(simKer L x) :=
        integral_mono hint (integrable_const _) fun y => (hg01 y).2
    _ = 1 := by simp

end GwExponent.Algebra
