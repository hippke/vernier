-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDegParts

/-!
# Two generic facts on the spread criterion (package `DetSpreadAux`)

* `nullVar_pos_of_gap_ne`: a cube function with nonzero mean shift has positive null variance
  (if `σ = 0` then `f` is constant on the cube, so every shift `F(μ_θ) - F(0)` vanishes).
* `isSpread_mono`: `(c, K)`-spread implies `(c', K')`-spread for `c' ≤ c`, `K ≤ K'`.
* `mlExt_zero_eq_expect_null`: `F(0) = E₀ f`.

Source: LOWER.md Def. 1.2 (`IsSpread`), brief of part Det.

Proof plan.
* `nullVar_pos_of_gap_ne`: `nullVar_nonneg f` gives `0 ≤ σ²`; if `σ² = 0` then
  `shift_eq_zero_of_nullVar μ f h θ = 0` for every `θ` (SQDegParts), so `gap μ f = eθ (fun _ => 0) = 0`
  (`gap`, `eθ`, `Finset.sum_const_zero`, `zero_div`), contradiction. Conclude with `lt_of_le_of_ne`.
* `isSpread_mono`: first part `c' √σ² ≤ c √σ² ≤ Δ` (`mul_le_mul_of_nonneg_right`, `Real.sqrt_nonneg`);
  second part `E ΔF² ≤ K Δ² ≤ K' Δ²` (`mul_le_mul_of_nonneg_right`, `sq_nonneg`).
* `mlExt_zero_eq_expect_null`: `rfl` (both are `expect (prodLaw fun _ => 0) f`; if `rfl` fails,
  `unfold mlExt nullLaw; congr 1`, `funext`, `Pi.zero_apply`).
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem nullVar_pos_of_gap_ne (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (h : gap μ f ≠ 0) :
    0 < nullVar f := by
  refine lt_of_le_of_ne (nullVar_nonneg f) ?_
  intro h0
  apply h
  unfold gap eθ
  simp [shift_eq_zero_of_nullVar μ f h0.symm]

theorem isSpread_mono {μ : Θ → ι → ℝ} {f : (ι → Bool) → ℝ} {c K c' K' : ℝ} (hs : IsSpread μ f c K)
    (hc : c' ≤ c) (hK : K ≤ K') : IsSpread μ f c' K' := by
  obtain ⟨h1, h2⟩ := hs
  refine ⟨?_, ?_⟩
  · calc c' * Real.sqrt (nullVar f) ≤ c * Real.sqrt (nullVar f) :=
          mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
      _ ≤ gap μ f := h1
  · calc eθ (fun θ => shift μ f θ ^ 2) ≤ K * gap μ f ^ 2 := h2
      _ ≤ K' * gap μ f ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)

theorem mlExt_zero_eq_expect_null (f : (ι → Bool) → ℝ) : mlExt f 0 = expect nullLaw f := by
  rfl

end GwExponent.Algebra
