-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.Q10TheoremP

/-!
# Q10: Theorem P for non-smooth `h` (capped likelihood ratio, obstacle extension)

`theoremP_power` needs `h` to be `C¹`, bounded, with bounded gradient (`Reg`). The capped
likelihood ratio `h(x) = Λ₄(min(|x|², t))` has a kink at `|x|² = t`, and the obstacle-problem
extension of the adaptive frame analysis is unbounded (logarithmic growth) with a kink. Both are limits of admissible
`Reg` functions `h_δ` with `h_δ ≤ h` (so `g_δ ≤ g ≤ f`), `|∇h_δ| ≤ |∇h|` pointwise and
`E h_δ ≥ E h − δ` (via smooth approximation). This corollary turns such
approximations into the bound for `h` itself, with no loss.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace GWCeiling.Q10

variable {Θ P : Type*} [Fintype Θ] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
  [DecidableEq P] {d : ℕ} {w : Θ → ℝ} {U : Θ → P → Fin d → ℝ}

/-- **Theorem P (power form) for limits of admissible smooth `h`.** If for every `δ > 0` there is
an admissible `C¹` function `h_δ` (bounded, bounded gradient, `0 ≤ h_δ`, `g_δ ≤ f`) with
`E h_δ ≥ H0 − δ` and `E|∇h_δ|² ≤ E`, then every level-`α` test (`α ≤ 1`) of every adaptive
algorithm has power at most `(1 − H0) + α H0 + varCoeff α · √(c E)`. -/
theorem theoremP_power_approx {C : ℕ} (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1) {c : ℝ}
    (hc : 0 < c)
    (hF : ∀ v : P → ℝ, ∑ θ, w θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (t : (Fin C → ℝ) → Fin C → P) (ht : Adapted t) (hm : ∀ k, Measurable fun ω => t ω k)
    (hinj : ∀ ω, Function.Injective (t ω))
    (hM1 : ∀ θ ω i j, ∑ k, U θ (t ω k) i * U θ (t ω k) j = if i = j then 1 else 0)
    {f : (Fin C → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f (μn C)) (hf_int : ∫ x, f x ∂(μn C) = 1)
    {φ : (Fin C → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hlevel : ∫ x, φ x ∂(μn C) ≤ α)
    {H0 E : ℝ}
    (happrox : ∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
      (∀ x, 0 ≤ h' x) ∧ (∀ ω, gfun w U h' t 0 ω ≤ f ω) ∧
      H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) :
    ∫ x, φ x ∂((μn C).withDensity fun x => ENNReal.ofReal (f x)) ≤
      (1 - H0) + α * H0 + varCoeff α * Real.sqrt (c * E) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨h', Bh', Bd', hR, hh0, hg_le, hmean, hgrad⟩ := happrox δ hδ
  have hP := theoremP_power hw hw1 hc hF t ht hm hinj hM1 hR hh0 hf_meas hf_nonneg hf_intble
    hf_int hg_le hφ hα hlevel
  have hsq : Real.sqrt (c * ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d)) ≤ Real.sqrt (c * E) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgrad hc.le)
  have hv := mul_le_mul_of_nonneg_left hsq (varCoeff_nonneg α)
  have h1 : (1 - ∫ z, h' z ∂(μn d)) + α * ∫ z, h' z ∂(μn d) ≤ (1 - H0) + α * H0 + δ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hα1) (sub_nonneg.2 hmean), mul_nonneg hα hδ.le]
  linarith

end GWCeiling.Q10
