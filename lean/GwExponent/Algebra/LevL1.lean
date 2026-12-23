-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevMarkov

/-!
# Lemma 2.2: an L1 bound gives a level set; the frame-plus-Markov level set

Source: LEVELSET.md sect. 2, Lemma 2.2; the frame-plus-Markov step of sect. 4.1/4.2 (item 2 of the brief).

Statements (`X ≥ 0` on a finite label set):
* `l1_levelset` (Lemma 2.2): with `a := E √X > 0` and `ε > 0`, the set `E := {θ | ε/a ≤ √(X θ)}` has
  `P(E) ≤ a²/ε` and `E[1_{E^c} X] ≤ ε`.
* `mean_levelset` (frame-plus-Markov): if `E X ≤ M` and `τ > 0`, then `P(τ² ≤ X) ≤ M/τ²`.

Plan.
* `l1_levelset`: mass by `lev_lmass_filter_le` applied to `√X` at `τ = ε/a > 0`: `P(E) ≤ a/(ε/a) = a²/ε`.
  Off `E`: `√X < t := ε/a`, so `X = √X · √X ≤ t √X` (`Real.mul_self_sqrt`, `x² 1{x<t} ≤ t x`), hence
  `E[1_{E^c} X] ≤ t E[1_{E^c} √X] ≤ t E √X = t a = ε` (`lev_offE_le_eθ`, monotonicity of the average).
* `mean_levelset`: `lev_lmass_filter_le` at `τ²` (`pow_pos`) and `div_le_div_of_nonneg_right`.
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- Off the level set, `x < t` with `x = √x·√x` gives `x ≤ t √x` (for `x ≥ 0`, `t` above `√x`). -/
private theorem sq_le_mul_sqrt_of_lt {x t : ℝ} (hx : 0 ≤ x) (h : Real.sqrt x < t) :
    x ≤ t * Real.sqrt x := by
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
    _ ≤ t * Real.sqrt x := mul_le_mul_of_nonneg_right h.le hs

theorem l1_levelset {X : Θ → ℝ} (hX : ∀ θ, 0 ≤ X θ) (ha : 0 < eθ (fun θ => Real.sqrt (X θ)))
    {ε : ℝ} (hε : 0 < ε) :
    lmass (univ.filter (fun θ => ε / eθ (fun θ => Real.sqrt (X θ)) ≤ Real.sqrt (X θ))) ≤
        eθ (fun θ => Real.sqrt (X θ)) ^ 2 / ε ∧
      offE (univ.filter (fun θ => ε / eθ (fun θ => Real.sqrt (X θ)) ≤ Real.sqrt (X θ))) X ≤ ε := by
  have hsq : ∀ θ, 0 ≤ Real.sqrt (X θ) := fun θ => Real.sqrt_nonneg _
  have ht : 0 < ε / eθ (fun θ => Real.sqrt (X θ)) := div_pos hε ha
  have hmass := lev_lmass_filter_le (X := fun θ => Real.sqrt (X θ)) hsq ht
  have hdiv : eθ (fun θ => Real.sqrt (X θ)) / (ε / eθ (fun θ => Real.sqrt (X θ)))
      = eθ (fun θ => Real.sqrt (X θ)) ^ 2 / ε := by
    rw [div_div_eq_mul_div, pow_two]
  refine ⟨hmass.trans (le_of_eq hdiv), ?_⟩
  -- Off the level set, X ≤ t √X pointwise, so the off-set average of X is at most t · E√X = ε.
  set a := eθ (fun θ => Real.sqrt (X θ)) with ha_def
  set t := ε / a with ht_def
  set S := univ.filter (fun θ => t ≤ Real.sqrt (X θ)) with hS
  have hpw : ∀ θ, (if θ ∈ S then (0 : ℝ) else X θ) ≤ t * (if θ ∈ S then 0 else Real.sqrt (X θ)) := by
    intro θ
    by_cases h : t ≤ Real.sqrt (X θ)
    · have hmem : θ ∈ S := by simp [hS, h]
      simp [hmem]
    · have hnot : θ ∉ S := by simp [hS, h]
      simp only [hnot, ite_false]
      exact sq_le_mul_sqrt_of_lt (hX θ) (not_le.mp h)
  have hoff : offE S X ≤ t * offE S (fun θ => Real.sqrt (X θ)) := by
    calc offE S X = eθ (fun θ => if θ ∈ S then (0 : ℝ) else X θ) := rfl
      _ ≤ eθ (fun θ => t * (if θ ∈ S then (0 : ℝ) else Real.sqrt (X θ))) := lev_eθ_mono hpw
      _ = t * eθ (fun θ => if θ ∈ S then (0 : ℝ) else Real.sqrt (X θ)) := lev_eθ_smul t _
      _ = t * offE S (fun θ => Real.sqrt (X θ)) := rfl
  have hta : t * a = ε := by
    rw [ht_def]
    field_simp
  calc offE S X ≤ t * offE S (fun θ => Real.sqrt (X θ)) := hoff
    _ ≤ t * a := mul_le_mul_of_nonneg_left (lev_offE_le_eθ S hsq) (div_pos hε ha).le
    _ = ε := hta

theorem mean_levelset {X : Θ → ℝ} (hX : ∀ θ, 0 ≤ X θ) {M : ℝ} (hM : eθ X ≤ M) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 ≤ X θ)) ≤ M / τ ^ 2 := by
  have hτ2 : 0 < τ ^ 2 := pow_pos hτ 2
  exact (lev_lmass_filter_le hX hτ2).trans (div_le_div_of_nonneg_right hM hτ2.le)

end GwExponent.Algebra
