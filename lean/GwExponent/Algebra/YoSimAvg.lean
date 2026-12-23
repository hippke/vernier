-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoSimInt
import GwExponent.Algebra.YoSignSum

/-!
# Acceptance of the sign-side test under a sign law (package `YoSimAvg`, part Yo)

Statements. For `L > 0`, measurable `g` with values in `[0,1]` and ANY sign means `a`:
`expect (prodLaw a) (simTest L g) = ∫ g(y) ∏ⱼ (1 + aⱼ clip(yⱼ)/L) dN(0, I)`;
for the fair law: `expect nullLaw (simTest L g) = ∫ g dN(0, I)` (null EXACT).

Proof plan.
* `unfold expect`; rewrite every `simTest` with `yo_simTest_eq hL`; `← integral_mul_left` inside the sum
  (`∫ c * F = c * ∫ F`), `← integral_finset_sum` (each term integrable: measurable and bounded by `2^{card ι}` on the
  probability space `gNull ι`; `g` bounded by `1`, `kerDens ≤ 2`, `Finset.prod_le_pow_card`-type bound, or
  `Integrable.bdd_mul` with `Integrable.fintype_prod`-free bound `Integrable.mono' (integrable_const _)`;
  measurability `Finset.measurable_prod`, `measurable_kerDens`, `measurable_pi_apply`).
* `integral_congr_ae (ae_of_all _ fun y => ?_)`: `∑ x, prodLaw a x * (g y * K x y) = g y * ∑ x, prodLaw a x * K x y`
  (`Finset.mul_sum`, `ring`), then `yo_prodLaw_kernel_sum hL a y`.
* Null: `yo_null_kernel_sum` (or the first statement with `a = 0` after `unfold nullLaw`), `mul_one`.
  (`IsProbabilityMeasure (gNull ι)`: `unfold gNull; infer_instance`.)
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in

/-- Each integrand `g y * ∏ⱼ kerDens` is integrable on the probability space `gNull ι`. -/
private lemma yo_integrand_integrable {L : ℝ} (hL : 0 < L) (g : (ι → ℝ) → ℝ) (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (x : ι → Bool) :
    Integrable (fun y => g y * ∏ j, kerDens L (x j) (y j)) (gNull ι) := by
  have : IsProbabilityMeasure (gNull ι) := by unfold gNull; infer_instance
  refine Integrable.mono' (integrable_const ((2 : ℝ) ^ Fintype.card ι))
    (hg.mul (Finset.measurable_prod _ fun j _ => (measurable_kerDens L (x j)).comp
      (measurable_pi_apply j))).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  have h1 : |g y| ≤ 1 := by rw [abs_of_nonneg (hg01 y).1]; exact (hg01 y).2
  have h2 : ∏ j, |kerDens L (x j) (y j)| ≤ ∏ _j : ι, (2 : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
      rw [abs_of_nonneg (kerDens_nonneg hL _ _)]; exact kerDens_le_two hL _ _
  calc |g y| * ∏ j, |kerDens L (x j) (y j)| ≤ 1 * ∏ _j : ι, (2 : ℝ) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
    _ = (2 : ℝ) ^ Fintype.card ι := by simp

theorem yo_expect_simTest {L : ℝ} (hL : 0 < L) (g : (ι → ℝ) → ℝ) (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (a : ι → ℝ) :
    expect (prodLaw a) (simTest L g) = ∫ y, g y * ∏ j, (1 + a j * clipL L (y j) / L) ∂(gNull ι) := by
  unfold expect
  simp_rw [yo_simTest_eq hL, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun x _ =>
    (yo_integrand_integrable hL g hg hg01 x).const_mul (prodLaw a x)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← yo_prodLaw_kernel_sum hL a y, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem yo_expect_null_simTest {L : ℝ} (hL : 0 < L) (g : (ι → ℝ) → ℝ) (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    expect nullLaw (simTest L g) = ∫ y, g y ∂(gNull ι) := by
  have h := yo_expect_simTest hL g hg hg01 (fun _ : ι => (0 : ℝ))
  have hn : (nullLaw : (ι → Bool) → ℝ) = prodLaw (fun _ : ι => (0 : ℝ)) := by
    funext x; rfl
  rw [hn, h]
  simp

end GwExponent.Algebra
