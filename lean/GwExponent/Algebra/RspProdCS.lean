-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspProdVar
import GwExponent.Algebra.RspShiftBound

/-!
# Prop P (iii): the junk term of a product over disjoint letters (package `RspProdCS`)

Source: `RESPFORM.md` sect. 2.1, Prop P (iii).
`φ = f · centre g`, `f` on `A`, `g` on `B`, `A ∩ B = ∅`. With `ρ := rspRatio` (`0` when the variance is `0`):
  `|u_φ(θ)| ≤ sd₀(φ) · sqrt(1 + ρ_f(θ)²) · |ρ_g(θ)|`.
Division-free core: `(m_f + u_f)² Var₀ f ≤ E₀ f² (Var₀ f + u_f²)` (Cauchy-Schwarz in `ℝ²`).

Proof plan.
* `rsp_amp_cs`: put `v = nullVar f ≥ 0` (`nullVar_nonneg`), `m = mlExt f 0`, `u = shift μ f θ`; `rspSecond f = v + m²`
  (`rsp_nullVar_eq`). The claim is `(m+u)² v ≤ (v+m²)(v+u²)`, i.e. `0 ≤ (v - m u)²`: `nlinarith [sq_nonneg (v - m*u)]`.
* `rsp_junk_bound`: rewrite `shift φ = (m_f + u_f) u_g` (`rsp_junk_shift`) and `nullVar φ = E₀f² Var₀ g` (`rsp_junk_nullVar`).
  Case `nullVar g = 0`: `u_g = 0` (`rsp_shift_zero_of_nullVar`), LHS `= 0 ≤` RHS (`positivity`-type: product of sqrt's and abs).
  Case `nullVar f = 0`: `u_f = 0`, `ρ_f = 0`, `E₀ f² = m_f²`; RHS `= |m_f| sqrt(Var g) |u_g| / sqrt(Var g)`.
  General case `v_f, v_g > 0`: unfold `rspRatio` (`if_neg`), square both sides (`abs_le_abs`/`Real.le_sqrt`,
  `Real.sq_sqrt`, `Real.sqrt_mul`), and reduce to `rsp_amp_cs` divided by `v_f` (`div_le_iff₀`). Suggested route: prove
  `|m_f + u_f| ≤ sqrt (E₀ f²) * sqrt (1 + ρ_f²)` first (`Real.le_sqrt`, `rsp_amp_cs`), then
  `|u_g| = sqrt (Var g) * |ρ_g|` (`abs_div`, `Real.sqrt_pos`, `field_simp`), and multiply.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Second moment splits as `E₀ f² = Var₀ f + (E₀ f)²` (from `rsp_nullVar_eq`). -/
private theorem rsp_second_eq_add (f : (ι → Bool) → ℝ) :
    rspSecond f = nullVar f + mlExt f 0 ^ 2 := by
  have := rsp_nullVar_eq f
  linarith

/-- Cauchy-Schwarz in `ℝ²`, division-free: `(m + u)² v ≤ (v + m²)(v + u²)` with `v = Var₀ f`. -/
theorem rsp_amp_cs (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (θ : Θ) :
    (mlExt f 0 + shift μ f θ) ^ 2 * nullVar f ≤ rspSecond f * (nullVar f + shift μ f θ ^ 2) := by
  rw [rsp_second_eq_add f]
  nlinarith [sq_nonneg (nullVar f - mlExt f 0 * shift μ f θ)]

theorem rsp_amp_le (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (θ : Θ) :
    |mlExt f 0 + shift μ f θ| ≤ Real.sqrt (rspSecond f) * Real.sqrt (1 + rspRatio μ f θ ^ 2) := by
  have hv : 0 ≤ nullVar f := nullVar_nonneg f
  have hE0 : 0 ≤ rspSecond f := rsp_second_nonneg f
  rcases hv.eq_or_lt with h0 | hpos
  · -- degenerate case `Var₀ f = 0`: the shift vanishes and `E₀ f² = (E₀ f)²`
    have hu : shift μ f θ = 0 := rsp_shift_zero_of_nullVar μ h0.symm θ
    have hE : rspSecond f = mlExt f 0 ^ 2 := by
      rw [rsp_second_eq_add f, ← h0, zero_add]
    have hr0 : rspRatio μ f θ = 0 := by
      rw [rspRatio, if_pos h0.symm]
    rw [hu, add_zero, hE, hr0, Real.sqrt_sq_eq_abs]
    simp
  · -- general case: `(m + u)² ≤ E₀ f² (1 + u²/v)` from `rsp_amp_cs`, divided by `v > 0`
    have hne : nullVar f ≠ 0 := ne_of_gt hpos
    have hr : rspRatio μ f θ = shift μ f θ / Real.sqrt (nullVar f) := by
      rw [rspRatio, if_neg hne]
    have hsq : rspRatio μ f θ ^ 2 = shift μ f θ ^ 2 / nullVar f := by
      rw [hr, div_pow, Real.sq_sqrt hv]
    rw [hsq, ← Real.sqrt_mul hE0]
    apply Real.abs_le_sqrt
    have key := rsp_amp_cs μ f θ
    rw [rsp_second_eq_add f] at key ⊢
    rw [show (nullVar f + mlExt f 0 ^ 2) * (1 + shift μ f θ ^ 2 / nullVar f)
        = (nullVar f + mlExt f 0 ^ 2) * (nullVar f + shift μ f θ ^ 2) / nullVar f by
          field_simp]
    rw [le_div_iff₀ hpos]
    linarith

theorem rsp_junk_bound {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) (μ : Θ → ι → ℝ) (θ : Θ) :
    |shift μ (fun x => f x * centre g x) θ| ≤
      Real.sqrt (nullVar (fun x => f x * centre g x)) * Real.sqrt (1 + rspRatio μ f θ ^ 2) *
        |rspRatio μ g θ| := by
  have hsh := rsp_junk_shift hAB hf hg μ θ
  have hnv := rsp_junk_nullVar hAB hf hg
  have hamp := rsp_amp_le μ f θ
  have hE0 := rsp_second_nonneg f
  have hVg := nullVar_nonneg g
  rw [hsh, hnv, abs_mul, Real.sqrt_mul hE0]
  rcases hVg.eq_or_lt with h0 | hpos
  · -- `Var₀ g = 0`: the shift of `g` vanishes, so the left side is `0`
    have hu : shift μ g θ = 0 := rsp_shift_zero_of_nullVar μ h0.symm θ
    rw [hu, abs_zero, mul_zero]
    positivity
  · -- `|u_g| = sd₀(g) |ρ_g|`, then multiply the bound of `rsp_amp_le` by `sd₀(g) |ρ_g|`
    have hne : nullVar g ≠ 0 := ne_of_gt hpos
    have hsg : 0 < Real.sqrt (nullVar g) := Real.sqrt_pos.mpr hpos
    have hu : shift μ g θ = rspRatio μ g θ * Real.sqrt (nullVar g) := by
      rw [rspRatio, if_neg hne, div_mul_cancel₀ _ hsg.ne']
    have habs : |shift μ g θ| = |rspRatio μ g θ| * Real.sqrt (nullVar g) := by
      rw [hu, abs_mul, abs_of_nonneg hsg.le]
    rw [habs]
    have h1 := mul_le_mul_of_nonneg_right hamp
      (by positivity : (0:ℝ) ≤ Real.sqrt (nullVar g) * |rspRatio μ g θ|)
    calc |mlExt f 0 + shift μ f θ| * (|rspRatio μ g θ| * Real.sqrt (nullVar g))
        = |mlExt f 0 + shift μ f θ| * (Real.sqrt (nullVar g) * |rspRatio μ g θ|) := by ring
      _ ≤ Real.sqrt (rspSecond f) * Real.sqrt (1 + rspRatio μ f θ ^ 2) *
          (Real.sqrt (nullVar g) * |rspRatio μ g θ|) := h1
      _ = Real.sqrt (rspSecond f) * Real.sqrt (nullVar g) * Real.sqrt (1 + rspRatio μ f θ ^ 2) *
          |rspRatio μ g θ| := by ring

end GwExponent.Algebra
