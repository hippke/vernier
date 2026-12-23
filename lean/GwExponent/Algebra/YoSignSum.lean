-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoClip

/-!
# Averaging the product kernel over the sign law (package `YoSignSum`, part Yo)

Statement. For `L > 0`, sign means `a : ι → ℝ` and `y : ι → ℝ`:
`∑_x prodLaw a x · ∏ⱼ kerDens L (xⱼ) (yⱼ) = ∏ⱼ (1 + aⱼ clip(yⱼ)/L)`; for the fair law the right side is `1`
(the null maps EXACTLY to `N(0, I)`: ONE_BIT.md "exactly one under the null").

Proof plan.
* `prodLaw a x * ∏ⱼ kerDens = ∏ⱼ ((1 + aⱼ sgn xⱼ)/2 · kerDens L (xⱼ) (yⱼ))`: `unfold prodLaw`, `← Finset.prod_mul_distrib`.
* `Fintype.prod_sum` (`∏ i, ∑ j, f i j = ∑ x : ∀ i, κ i, ∏ i, f i (x i)`, here `κ i = Bool`) read right to left.
* each factor by `kerDens_avg hL`.
* `yo_null_kernel_sum`: `nullLaw = prodLaw 0` (`unfold nullLaw`), first lemma with `a = 0`, `simp`.
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Pointwise factorisation: the sign law times the product of the kernels is the product of the
factors `(1 + aⱼ sgn xⱼ)/2 · kerDens L xⱼ yⱼ`. -/
private lemma prodLaw_mul_kerDens_prod (a y : ι → ℝ) (L : ℝ) (x : ι → Bool) :
    prodLaw a x * ∏ j, kerDens L (x j) (y j)
      = ∏ j, ((1 + a j * sgn (x j)) / 2 * kerDens L (x j) (y j)) := by
  unfold prodLaw
  rw [← Finset.prod_mul_distrib]

/-- Sign-averaged product kernel: the sum over the sign vectors of the product law times the product
kernel is the product over the coordinates of the one-coordinate averages `1 + aⱼ clip(yⱼ)/L`
(`kerDens_avg`), by exchanging the product and the sum (`Finset.prod_univ_sum`). -/
theorem yo_prodLaw_kernel_sum {L : ℝ} (hL : 0 < L) (a y : ι → ℝ) :
    ∑ x : ι → Bool, prodLaw a x * ∏ j, kerDens L (x j) (y j) = ∏ j, (1 + a j * clipL L (y j) / L) := by
  simp_rw [prodLaw_mul_kerDens_prod]
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun j b => (1 + a j * sgn b) / 2 * kerDens L b (y j))
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_congr rfl (fun j _ => kerDens_avg hL (a j) (y j))

/-- Null version: with `a = 0` the averaged product kernel is `1`, so the fair sign law maps exactly
to `N(0, I)`. -/
theorem yo_null_kernel_sum {L : ℝ} (hL : 0 < L) (y : ι → ℝ) :
    ∑ x : ι → Bool, nullLaw x * ∏ j, kerDens L (x j) (y j) = 1 := by
  simpa [nullLaw] using yo_prodLaw_kernel_sum (L := L) hL (fun _ : ι => (0 : ℝ)) y

end GwExponent.Algebra
