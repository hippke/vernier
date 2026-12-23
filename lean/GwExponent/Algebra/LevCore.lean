-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevMarkov
import GwExponent.Algebra.LevCS

/-!
# Thm A, abstract core: a spread response bounded by `√X · √Y` forces energy of `X` off every small set

Source: LEVELSET.md sect. 2, Thm A, steps (iii)-(vi).

Statement (`core_thmA`). Let `u, X, Y : Θ → ℝ` with `X, Y ≥ 0`, `|u| ≤ √X √Y` pointwise,
`E Y ≤ Γ σ²`, `0 < c`, `0 < σ`, `c σ ≤ E u` and `E u² ≤ K (E u)²`. Then `0 < Γ`, and for every label set
`E` with `P(E) ≤ 1/(4K)`: `c² / (4Γ) ≤ E[1_{E^c} X]`.
(In the application `u = u_T`, `X = ‖α_V‖²`, `Y = ∑_r u_{w'_r}²`, `σ = σ_T`.)

Plan.
1. `1 ≤ K` from `lev_spread_K_ge_one`; write `Δ := E u ≥ c σ > 0`.
2. `0 < Γ`: otherwise `E Y ≤ Γ σ² ≤ 0`, so `E Y = 0`; with `Y ≥ 0` every `Y θ = 0` (sum of nonnegatives
   is zero, `Finset.sum_eq_zero_iff_of_nonneg`; note `card Θ > 0` because `Δ > 0`), hence `u = 0` and `Δ = 0`.
3. `lev_onE_abs_le` and `P(E) ≤ 1/(4K)`: `E[1_E|u|] ≤ √(1/(4K)) √(K Δ²) = Δ/2` (`Real.sqrt_le_sqrt`,
   `Real.sqrt_mul_self`, `K > 0`).
4. `lev_offE_abs_le_of_le`: `E[1_{E^c}|u|] ≤ √(offE X) √(Γ σ²) = √(offE X · Γ) σ`.
5. `Δ ≤ E|u| = onE + offE` (`lev_eθ_le_eθ_abs`, `lev_eθ_split`) gives `Δ/2 ≤ √(offE X · Γ) σ`, so
   `c σ / 2 ≤ √(offE X Γ) σ`, divide by `σ`, square (`Real.sq_sqrt`, `pow_le_pow_left₀`):
   `c²/4 ≤ offE X · Γ`; `div_le_iff₀` with `Γ > 0`.
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq Θ] in
/-- A pointwise nonnegative `φ` with `E_θ φ ≤ 0` vanishes at every label (`card Θ > 0` assumed). -/
private lemma eq_zero_of_eθ_nonpos {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) (hcard : (0:ℝ) < Fintype.card Θ)
    (hle : eθ φ ≤ 0) (θ : Θ) : φ θ = 0 := by
  unfold eθ at hle
  have hsum : ∑ θ, φ θ ≤ 0 := by
    have := (div_le_iff₀ hcard).mp hle
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => h θ).mp
    (le_antisymm hsum (Finset.sum_nonneg fun θ _ => h θ))
  exact hz θ (Finset.mem_univ θ)

theorem core_thmA {u X Y : Θ → ℝ} (hX : ∀ θ, 0 ≤ X θ) (hY : ∀ θ, 0 ≤ Y θ)
    (huXY : ∀ θ, |u θ| ≤ Real.sqrt (X θ) * Real.sqrt (Y θ)) {Γ σ c K : ℝ} (hYΓ : eθ Y ≤ Γ * σ ^ 2)
    (hc : 0 < c) (hσ : 0 < σ) (h1 : c * σ ≤ eθ u) (h2 : eθ (fun θ => u θ ^ 2) ≤ K * eθ u ^ 2) :
    0 < Γ ∧ ∀ E : Finset Θ, lmass E ≤ 1 / (4 * K) → c ^ 2 / (4 * Γ) ≤ offE E X := by
  have hK1 : 1 ≤ K := lev_spread_K_ge_one hc hσ h1 h2
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  have hΔpos : 0 < eθ u := lt_of_lt_of_le (mul_pos hc hσ) h1
  have hcard : (0:ℝ) < Fintype.card Θ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
    · exfalso
      have : eθ u = 0 := by unfold eθ; simp [h0]
      linarith
    · exact_mod_cast hpos
  -- Step 2: `0 < Γ`
  have hΓ : 0 < Γ := by
    by_contra hΓ
    have hΓ' : Γ ≤ 0 := not_lt.mp hΓ
    have hle : Γ * σ ^ 2 ≤ 0 := by nlinarith [sq_nonneg σ]
    have hY0 : ∀ θ, Y θ = 0 := fun θ => eq_zero_of_eθ_nonpos hY hcard (hYΓ.trans hle) θ
    have hu0 : ∀ θ, u θ = 0 := by
      intro θ
      have h := huXY θ
      rw [hY0 θ, Real.sqrt_zero, mul_zero] at h
      exact abs_nonpos_iff.mp h
    have : eθ u = 0 := by unfold eθ; simp [hu0]
    linarith
  refine ⟨hΓ, fun E hE => ?_⟩
  -- Step 3: on-label bound `E_θ[1_E |u|] ≤ Δ / 2`
  have hL0 : 0 ≤ lmass E := lev_lmass_nonneg E
  have hQ0 : 0 ≤ eθ (fun θ => u θ ^ 2) := lev_eθ_nonneg fun θ => sq_nonneg _
  have hKne : K ≠ 0 := hK0.ne'
  have hsq_on : (Real.sqrt (lmass E) * Real.sqrt (eθ (fun θ => u θ ^ 2))) ^ 2 ≤ (eθ u / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL0, Real.sq_sqrt hQ0]
    have hm : lmass E * eθ (fun θ => u θ ^ 2) ≤ (1 / (4 * K)) * (K * eθ u ^ 2) :=
      mul_le_mul hE h2 hQ0 (one_div_nonneg.mpr (by linarith))
    have he : (1 / (4 * K)) * (K * eθ u ^ 2) = (eθ u / 2) ^ 2 := by
      field_simp
      ring
    linarith
  have hnn : 0 ≤ Real.sqrt (lmass E) * Real.sqrt (eθ (fun θ => u θ ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hΔ2 : 0 ≤ eθ u / 2 := by linarith
  have hon : onE E (fun θ => |u θ|) ≤ eθ u / 2 := by
    have h := lev_onE_abs_le E u
    nlinarith [hsq_on, hnn, hΔ2]
  -- Step 4 and 5: off-label bound and conclusion
  have hsplit := lev_eθ_split E (fun θ => |u θ|)
  have hΔabs := lev_eθ_le_eθ_abs u
  have hS : eθ u / 2 ≤ offE E (fun θ => |u θ|) := by linarith
  have hoff := lev_offE_abs_le_of_le E hX hY huXY
  have hO0 : 0 ≤ offE E X := lev_offE_nonneg E hX
  have hQY0 : 0 ≤ eθ Y := lev_eθ_nonneg hY
  have hS0 : 0 ≤ offE E (fun θ => |u θ|) := by linarith
  have hsqO : (offE E (fun θ => |u θ|)) ^ 2 ≤ offE E X * eθ Y := by
    have hpow := pow_le_pow_left₀ hS0 hoff 2
    rwa [mul_pow, Real.sq_sqrt hO0, Real.sq_sqrt hQY0] at hpow
  have hfin : (c * σ / 2) ^ 2 ≤ offE E X * (Γ * σ ^ 2) := by
    have h1' : (c * σ / 2) ^ 2 ≤ (eθ u / 2) ^ 2 := by
      nlinarith [mul_pos hc hσ]
    have h2' : (eθ u / 2) ^ 2 ≤ (offE E (fun θ => |u θ|)) ^ 2 := by
      nlinarith [hS, hΔ2]
    have h3' := mul_le_mul_of_nonneg_left hYΓ hO0
    linarith
  have hkey : c ^ 2 * σ ^ 2 ≤ (offE E X * (4 * Γ)) * σ ^ 2 := by nlinarith [hfin]
  have hc2 : c ^ 2 ≤ offE E X * (4 * Γ) := le_of_mul_le_mul_right hkey (pow_pos hσ 2)
  have hc4 : (0:ℝ) < 4 * Γ := by linarith
  rw [div_le_iff₀ hc4]
  exact hc2

end GwExponent.Algebra
