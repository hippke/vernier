-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfDefs

/-!
# CfTaylor: Taylor lower bound of `exp(-δ)` of odd order 5

For `δ ≥ 0`: `1 - δ + δ²/2 - δ³/6 + δ⁴/24 - δ⁵/120 ≤ exp(-δ)` (alternating Taylor remainder `δ⁶ e^{-ξ}/720 ≥ 0`).

## Plan
Chain of five monotonicity arguments, or one induction: let `p_n(δ) = Σ_{k ≤ n} (-δ)^k / k!`; show for all `n`
and `δ ≥ 0`: `p_{2n+1}(δ) ≤ exp(-δ) ≤ p_{2n}(δ)`. Base: `exp(-δ) ≤ 1` (`Real.exp_le_one_iff`), `1 - δ ≤ exp(-δ)`
(`Real.add_one_le_exp`). Step: `g(δ) = exp(-δ) - p_m(δ)` has `g(0) = 0` and `g' = -(exp(-δ) - p_{m-1}(δ))`;
use `monotoneOn_of_deriv_nonneg` / `antitoneOn_of_deriv_nonpos` on `Ici 0` (`convex_Ici`, derivatives by
`HasDerivAt` lemmas: `Real.hasDerivAt_exp`, `hasDerivAt_pow`). For the statement only `n = 2` is needed: a direct
five-step chain (`g₁ = e^{-δ} - 1 + δ ≥ 0`, `g₂ = 1 - δ + δ²/2 - e^{-δ} ≥ 0`, …) is acceptable and short.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private lemma cftaylor_step (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : 0 ≤ g 0) (h' : ∀ x, 0 ≤ x → 0 ≤ g' x) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ g δ := by
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun x => (hg x).continuousAt).continuousOn
    · exact fun x _ => (hg x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg x).deriv]
      exact h' x (le_of_lt (by simpa using hx))
  exact le_trans h0 (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hδ) hδ)

theorem cf_exp_neg_ge_taylor5 {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ + δ ^ 2 / 2 - δ ^ 3 / 6 + δ ^ 4 / 24 - δ ^ 5 / 120 ≤ Real.exp (-δ) := by
  have hE : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := by
    intro x
    exact ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  have hP1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 - x) (-1) x := fun x =>
    ((hasDerivAt_id' x).const_sub 1).congr_deriv (by ring)
  have hP2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + x) x := fun x =>
    ((hP1 x).fun_add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by norm_num <;> ring)
  have hP3 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
      (-1 + x - x ^ 2 / 2) x := fun x =>
    ((hP2 x).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by norm_num <;> ring)
  have hP4 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
      (-1 + x - x ^ 2 / 2 + x ^ 3 / 6) x := fun x =>
    ((hP3 x).fun_add ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by norm_num <;> ring)
  have hP5 : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)
      (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24) x := fun x =>
    ((hP4 x).fun_sub ((hasDerivAt_pow 5 x).div_const 120)).congr_deriv (by norm_num <;> ring)
  have g0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - Real.exp (-x) := by
    intro x hx
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have g1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp (-x) - (1 - x) := by
    intro x hx
    refine cftaylor_step (fun x => Real.exp (-x) - (1 - x)) (fun x => 1 - Real.exp (-x))
      (fun x => ?_) (by simp) (fun x hx => g0 x hx) hx
    exact ((hE x).fun_sub (hP1 x)).congr_deriv (by ring)
  have g2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x + x ^ 2 / 2) - Real.exp (-x) := by
    intro x hx
    refine cftaylor_step (fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x))
      (fun x => Real.exp (-x) - (1 - x)) (fun x => ?_) (by simp) (fun x hx => g1 x hx) hx
    exact ((hP2 x).fun_sub (hE x)).congr_deriv (by ring)
  have g3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) := by
    intro x hx
    refine cftaylor_step (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
      (fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x)) (fun x => ?_) (by simp)
      (fun x hx => g2 x hx) hx
    exact ((hE x).fun_sub (hP3 x)).congr_deriv (by ring)
  have g4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x) := by
    intro x hx
    refine cftaylor_step (fun x => (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x))
      (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (fun x => ?_) (by simp)
      (fun x hx => g3 x hx) hx
    exact ((hP4 x).fun_sub (hE x)).congr_deriv (by ring)
  have := cftaylor_step
    (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120))
    (fun x => (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x))
    (fun x => ((hE x).fun_sub (hP5 x)).congr_deriv (by ring))
    (by simp) (fun x hx => g4 x hx) hδ
  beta_reduce at this
  linarith

end GwPaper.Cr
