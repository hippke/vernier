-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WchBound

/-!
# A detector of a small window is not spread (package `WchSpread`)

Source: `TOEPLITZ.md` sect. 7 (first bullet: "dead (|rho| < c at every label)").

Statement. If `f` depends only on `W`, `0 < Var₀ f`, `0 < c`, and `∏_{i ∈ W} (1 + μ_θ(i)²) - 1 < c²` for EVERY label `θ`,
then `f` is not `(c, K)`-spread for any `K`. Only the first half of `IsSpread` (`c σ ≤ Δ`) is used, and `Δ = E_θ shift`
is an average over all labels, so the pointwise hypothesis must hold at every label (a bound on a subset of labels
would not suffice in this form). If `Θ` is empty then `Δ = 0` (Lean division by `0`) and the claim still holds.

Proof plan.
1. `wch_eθ_lt`: `eθ φ = (∑ θ, φ θ) / card Θ`. Case `card Θ = 0`: `eθ φ = 0 < a` (`Nat.cast_zero`, `div_zero`).
   Otherwise `∑ φ < ∑ a = card • a` (`Finset.sum_lt_sum_of_nonempty` with `Finset.univ_nonempty` from
   `Fintype.card_pos_iff`), then `div_lt_iff₀` (`card > 0`) and `Finset.sum_const`, `nsmul_eq_mul`.
2. `wch_not_spread`: `intro hsp`; set `σ := Real.sqrt (nullVar f)`, `0 < σ` (`Real.sqrt_pos.mpr hσ`).
   For each `θ`: `shift μ f θ ≤ |shift μ f θ| = Real.sqrt (shift ^ 2)` (`le_abs_self`, `Real.sqrt_sq_eq_abs`),
   `shift² ≤ χ² σ²` (`wch_window_chi2_shift`) `< c² σ²` (`mul_lt_mul_of_pos_right (hsmall θ) hσ`), so
   `|shift| < c σ` (`abs_lt_of_sq_lt_sq'` or `pow_lt_pow_iff_left₀` with `0 ≤ c σ`; note `(c σ)² = c² · nullVar f`
   by `mul_pow`, `Real.sq_sqrt`). Then `gap μ f = eθ (shift μ f) < c σ` by step 1 (`a = c σ > 0`), contradicting `hsp.1`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- A uniform average of values below a positive constant is below it (also for empty `Θ`). -/
theorem wch_eθ_lt {φ : Θ → ℝ} {a : ℝ} (ha : 0 < a) (h : ∀ θ, φ θ < a) : eθ φ < a := by
  unfold eθ
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    exact ha
  · have hcard : (0 : ℝ) < (Fintype.card Θ : ℝ) := by exact_mod_cast hpos
    have hne : (Finset.univ : Finset Θ).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hpos)
    have hsum : ∑ θ, φ θ < ∑ _θ : Θ, a := Finset.sum_lt_sum_of_nonempty hne (fun θ _ => h θ)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [div_lt_iff₀ hcard, mul_comm]
    exact hsum

/-- A detector of a window with chi-square below `c²` at every label is not `(c, K)`-spread. -/
theorem wch_not_spread (μ : Θ → ι → ℝ) {W : Finset ι} {f : (ι → Bool) → ℝ} (hW : DepOn W f)
    (hσ : 0 < nullVar f) {c K : ℝ} (hc : 0 < c) (hsmall : ∀ θ, ∏ i ∈ W, (1 + μ θ i ^ 2) - 1 < c ^ 2) :
    ¬ IsSpread μ f c K := by
  rintro ⟨hsp, -⟩
  have hσpos : 0 < Real.sqrt (nullVar f) := Real.sqrt_pos.mpr hσ
  have hsq : Real.sqrt (nullVar f) ^ 2 = nullVar f := Real.sq_sqrt hσ.le
  have hcσ : 0 < c * Real.sqrt (nullVar f) := mul_pos hc hσpos
  have hlt : ∀ θ, shift μ f θ < c * Real.sqrt (nullVar f) := by
    intro θ
    have h1 : shift μ f θ ^ 2 ≤ (∏ i ∈ W, (1 + μ θ i ^ 2) - 1) * nullVar f :=
      wch_window_chi2_shift μ hW θ
    have h2 : (∏ i ∈ W, (1 + μ θ i ^ 2) - 1) * nullVar f < c ^ 2 * nullVar f :=
      mul_lt_mul_of_pos_right (hsmall θ) hσ
    have h3 : shift μ f θ ^ 2 < (c * Real.sqrt (nullVar f)) ^ 2 := by
      rw [mul_pow, hsq]
      linarith
    exact lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq h3 hcσ.le)
  have hgap : gap μ f < c * Real.sqrt (nullVar f) := wch_eθ_lt hcσ hlt
  linarith [hsp]

end GwExponent.Algebra
