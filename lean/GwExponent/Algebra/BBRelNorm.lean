-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBCube

/-!
# From the `(1+r)`-norm to a relative bound (package `BBRelNorm`, part BB)

Statements.
* `cubeNorm_le_mean_rpow`: for `p ≥ 1` and `0 ≤ f ≤ 1`: `‖f‖_p ≤ (E₀ f)^{1/p}`;
* `rpow_inv_le_rel`: for `p ≥ 1`, `E ≥ 0`, `τ > 0`: `E^{1/p} ≤ τ^{1/p - 1} (E + τ)`
  (ROUTING: "the last inequality follows by considering p ≥ n^{-K} and p < n^{-K} separately").

Proof plan.
* `cubeNorm_le_mean_rpow`: pointwise `f x ^ p ≤ f x` (`Real.rpow_le_self_of_le_one (hf0 x) (hf1 x) hp`), hence
  `E₀ f^p ≤ E₀ f` (`expect` is a sum with weights `nullLaw x ≥ 0`: `Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left`,
  `nullLaw_eq_inv`); then `Real.rpow_le_rpow (expect_null_nonneg ..) _ (inv_nonneg.2 (by linarith))`.
* `rpow_inv_le_rel`: `p⁻¹ - 1 ≤ 0` (`inv_le_one_of_one_le₀`). Case `E ≤ τ`:
  `E^{1/p} ≤ τ^{1/p}` (`Real.rpow_le_rpow`) `= τ^{1/p-1} τ` (`← Real.rpow_add_one hτ.ne'`, `sub_add_cancel`)
  `≤ τ^{1/p-1}(E + τ)` (`mul_le_mul_of_nonneg_left`, `Real.rpow_nonneg`). Case `τ < E` (so `E > 0`):
  `E^{1/p} = E^{1/p-1} E` (`Real.rpow_add_one`), `E^{1/p-1} ≤ τ^{1/p-1}` (`Real.rpow_le_rpow_of_nonpos hτ hτE.le`),
  then `E ≤ E + τ`; `mul_le_mul` with nonnegativity.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Pointwise `f x ^ p ≤ f x` for `0 ≤ f x ≤ 1` and `p ≥ 1`, lifted to the uniform expectation. -/
private lemma expect_rpow_le_expect {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 1 ≤ p)
    (f : (ι → Bool) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    GwExponent.Streaming.expect nullLaw (fun x => f x ^ p) ≤ GwExponent.Streaming.expect nullLaw f := by
  unfold GwExponent.Streaming.expect
  refine Finset.sum_le_sum fun x _ => ?_
  have hw : 0 ≤ nullLaw x := by rw [nullLaw_eq_inv]; positivity
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one (hf0 x) (hf1 x) hp) hw

theorem cubeNorm_le_mean_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 1 ≤ p)
    (f : (ι → Bool) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    cubeNorm p f ≤ (expect nullLaw f) ^ p⁻¹ := by
  unfold cubeNorm
  have hnn : 0 ≤ expect nullLaw (fun x => f x ^ p) :=
    expect_null_nonneg fun x => Real.rpow_nonneg (hf0 x) p
  exact Real.rpow_le_rpow hnn (expect_rpow_le_expect hp f hf0 hf1)
    (inv_nonneg.2 (by linarith))

/-- The elementary inequality `E^{1/p} ≤ τ^{1/p - 1} (E + τ)` for `p ≥ 1`, `E ≥ 0`, `τ > 0`. -/
theorem rpow_inv_le_rel {p E τ : ℝ} (hp : 1 ≤ p) (hE : 0 ≤ E) (hτ : 0 < τ) :
    E ^ p⁻¹ ≤ τ ^ (p⁻¹ - 1) * (E + τ) := by
  have hq0 : 0 ≤ p⁻¹ := inv_nonneg.2 (by linarith)
  have hq : p⁻¹ - 1 ≤ 0 := by linarith [inv_le_one_of_one_le₀ hp]
  have hτpow : 0 ≤ τ ^ (p⁻¹ - 1) := Real.rpow_nonneg hτ.le _
  rcases le_or_gt E τ with hEτ | hEτ
  · -- case `E ≤ τ`: bound `E^{1/p}` by `τ^{1/p}` and use `τ^{1/p} = τ^{1/p - 1} τ`
    have h1 : E ^ p⁻¹ ≤ τ ^ p⁻¹ := Real.rpow_le_rpow hE hEτ hq0
    have h2 : τ ^ p⁻¹ = τ ^ (p⁻¹ - 1) * τ := by
      rw [← Real.rpow_add_one hτ.ne', sub_add_cancel]
    have h3 : τ ^ (p⁻¹ - 1) * τ ≤ τ ^ (p⁻¹ - 1) * (E + τ) :=
      mul_le_mul_of_nonneg_left (by linarith) hτpow
    linarith
  · -- case `τ < E`: `E^{1/p} = E^{1/p - 1} E` and `E^{1/p - 1} ≤ τ^{1/p - 1}`
    have hEpos : 0 < E := hτ.trans hEτ
    have h1 : E ^ p⁻¹ = E ^ (p⁻¹ - 1) * E := by
      rw [← Real.rpow_add_one hEpos.ne', sub_add_cancel]
    have h2 : E ^ (p⁻¹ - 1) ≤ τ ^ (p⁻¹ - 1) :=
      Real.rpow_le_rpow_of_nonpos hτ hEτ.le hq
    have h3 : E ^ (p⁻¹ - 1) * E ≤ τ ^ (p⁻¹ - 1) * (E + τ) := by
      apply mul_le_mul h2 (by linarith) hEpos.le hτpow
    rw [h1]
    exact h3

end GwExponent.Algebra
