-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# A spread detector has `K ≥ 1` (package `SrSpreadK`)

Source: LOWER.md Def 1.2 (`(c, K)`-spread: `c σ ≤ Δ` and `E_θ ΔF² ≤ K Δ²`); used to drop the hypothesis `0 < K`
from the headline of part `Sr`. By Cauchy-Schwarz `Δ² = (E_θ ΔF)² ≤ E_θ ΔF² ≤ K Δ²` and `Δ ≥ c σ > 0`.

Statement. `0 < c`, `0 < nullVar f`, `IsSpread μ f c K` ⇒ `1 ≤ K`.

Proof plan. `Δ := gap μ f = eθ (shift μ f) ≥ c √σ² > 0` (`Real.sqrt_pos`, `mul_pos`). `|Θ| > 0`: otherwise
`eθ _ = (∑ …)/0 = 0` (`Fintype.card_eq_zero_iff`, `div_zero`), contradicting `Δ > 0`. Cauchy-Schwarz:
`(∑_θ φ θ)² ≤ |Θ| ∑_θ φ θ²` (`sq_sum_le_card_mul_sum_sq`, Mathlib `Finset.sum_mul_sq_le_sq_mul_sq` or
`inner_mul_le_norm_mul_norm`), so `(eθ φ)² ≤ eθ (φ²)` (`div_pow`, `field_simp`). Then `Δ² ≤ K Δ²` and `Δ² > 0`
give `1 ≤ K` (`le_of_mul_le_mul_right` after `one_mul`).
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The label set of a spread detector is nonempty: on an empty `Θ` every `eθ` is `0 / 0 = 0`,
so the gap would vanish, contradicting `gap ≥ c √σ² > 0`. -/
private lemma card_pos_of_gap_pos (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (hΔ : 0 < gap μ f) :
    0 < Fintype.card Θ := by
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
  · exfalso
    have hgap0 : gap μ f = 0 := by
      unfold gap eθ
      rw [h0]
      simp
    linarith
  · exact h0

/-- Cauchy-Schwarz over the labels: `(∑_θ φ θ)² ≤ |Θ| ∑_θ φ θ²`. -/
private lemma sum_sq_le_card_mul_sum_sq (φ : Θ → ℝ) :
    (∑ θ, φ θ) ^ 2 ≤ (Fintype.card Θ : ℝ) * ∑ θ, φ θ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Θ) (fun _ => (1 : ℝ)) φ
  simpa [Finset.card_univ] using h

theorem sr_spread_K_ge_one (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {c K : ℝ} (hc : 0 < c)
    (hσ : 0 < nullVar f) (hsp : IsSpread μ f c K) : 1 ≤ K := by
  obtain ⟨hgap, hsq⟩ := hsp
  have hsqrt : 0 < Real.sqrt (nullVar f) := Real.sqrt_pos.mpr hσ
  have hΔpos : 0 < gap μ f := lt_of_lt_of_le (mul_pos hc hsqrt) hgap
  have hcard : 0 < Fintype.card Θ := card_pos_of_gap_pos μ f hΔpos
  have hn : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast hcard
  have hCS := sum_sq_le_card_mul_sum_sq (fun θ => shift μ f θ)
  -- Δ² ≤ E_θ (ΔF)²: Cauchy-Schwarz after dividing by |Θ|
  have hΔsq : gap μ f ^ 2 ≤ eθ (fun θ => shift μ f θ ^ 2) := by
    have e1 : gap μ f = (∑ θ, shift μ f θ) / Fintype.card Θ := rfl
    have e2 : eθ (fun θ => shift μ f θ ^ 2) = (∑ θ, shift μ f θ ^ 2) / Fintype.card Θ := rfl
    rw [e1, e2, div_pow, div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_le_mul_of_nonneg_right hCS hn.le]
  have h1 : 1 * gap μ f ^ 2 ≤ K * gap μ f ^ 2 := by
    rw [one_mul]
    exact le_trans hΔsq hsq
  exact le_of_mul_le_mul_right h1 (pow_pos hΔpos 2)

end GwExponent.Algebra
