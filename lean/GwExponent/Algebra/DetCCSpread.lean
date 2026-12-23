-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetCCVar

/-!
# The spread criterion for colour-coded products in closed form (package `DetCCSpread`)

For labels `μ : Θ → ι → ℝ` (finite `Θ`) and any colour-coded product `C = ccExpr l wt a addr d e`:
`shift μ (cubeFn C) θ = ccPoly l wt a addr d e (μ θ)` and

  `IsSpread μ (cubeFn C) c K ↔ c √(ccVar …) ≤ E_θ P(μ_θ) ∧ E_θ P(μ_θ)² ≤ K (E_θ P(μ_θ))²`,  `P = ccPoly …`.

So the open non-vacuity question for part Str's `cc_lower_asymp` (the design report sect. 5) is the explicit
inequality on block inner products of chirp means on the right.

Source: brief of part Det, item 3.

Proof plan.
* `cc_shift`: `shift = mlExt f (μ θ) - mlExt f 0 = ccPoly … (μ θ) - 0` (`cc_mlExt`, `cc_mlExt_zero`).
* `cc_isSpread_iff`: `unfold IsSpread gap`; rewrite `shift` by `cc_shift` (`funext`) and `nullVar` by `cc_nullVar`;
  `Iff.rfl`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

omit [Fintype Θ] in
theorem cc_shift {Λ : Type*} (μ : Θ → ι → ℝ) (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ) (addr : ι → ℕ)
    (d e : ℕ) (θ : Θ) :
    shift μ (cubeFn (ccExpr l wt a addr d e).toCirc) θ = ccPoly l wt a addr d e (μ θ) := by
  unfold shift
  rw [cc_mlExt, cc_mlExt_zero, sub_zero]

theorem cc_isSpread_iff {Λ : Type*} (μ : Θ → ι → ℝ) (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ)
    (addr : ι → ℕ) (d e : ℕ) (c K : ℝ) :
    IsSpread μ (cubeFn (ccExpr l wt a addr d e).toCirc) c K ↔
      (c * Real.sqrt (ccVar l wt a addr d e) ≤ eθ (fun θ => ccPoly l wt a addr d e (μ θ)) ∧
        eθ (fun θ => ccPoly l wt a addr d e (μ θ) ^ 2) ≤
          K * eθ (fun θ => ccPoly l wt a addr d e (μ θ)) ^ 2) := by
  have hsq : (fun θ => shift μ (cubeFn (ccExpr l wt a addr d e).toCirc) θ ^ 2) =
      fun θ => ccPoly l wt a addr d e (μ θ) ^ 2 := by
    funext θ
    rw [cc_shift]
  have hg : gap μ (cubeFn (ccExpr l wt a addr d e).toCirc) =
      eθ (fun θ => ccPoly l wt a addr d e (μ θ)) := by
    unfold gap
    congr 1
    funext θ
    rw [cc_shift]
  unfold IsSpread
  rw [cc_nullVar, hg, hsq]

end GwExponent.Algebra
