-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScDefs

/-!
# Sc package `ScTangent`: the tangent algebra without square roots

With `v₀ = √(p0(1-p0)) > 0`, `v₁ = (1/2 - p0)/v₀`, `σ = √(cF E)` (`cF, E ≥ 0`, so `σ² = cF E`):
* `v₁ p0 - v₀ = -p0/(2 v₀)`; hence `u ≤ (v₁ p0 - v₀) σ` follows from `u ≤ 0 ∧ p0 cF E ≤ 4(1-p0) u²`
  (`(p0 σ/(2v₀))² = p0 cF E/(4(1-p0))`);
* `sAct ≤ H0 - v₁ σ` follows from `scTanOk2`: for `p0 ≤ 1/2`: `A = H0 - sAct ≥ 0` and
  `(1/2-p0)² cF E ≤ A² p0(1-p0)` (`(v₁σ)² ≤ A²`, `v₁σ ≥ 0`); for `p0 > 1/2`: `v₁σ ≤ 0`, and either `A ≥ 0`
  or `A² p0(1-p0) ≤ (p0-1/2)² cF E` (`|A| ≤ |v₁| σ`).

Source: the S2 certificate verifier step 3 (`s_lo = H0_lo - v1 se_hi`, `u_lo = (v1 p0 - v0) se_hi`), SgDefs `EdgeValid`.

## Proof plan
`decide_eq_true_iff`, `Rat.cast_le`/`exact_mod_cast` to move the tests to `ℝ`. Facts:
`Real.sq_sqrt`, `Real.sqrt_pos`, `Real.sqrt_nonneg`, `Real.sqrt_le_sqrt`, `abs_le_of_sq_le_sq`/`pow_le_pow_left`,
`Real.le_sqrt`, `Real.sqrt_le_left`; key identity `v₁ p0 - v₀ = -p0/(2v₀)` by `field_simp` and
`Real.sq_sqrt`. For test 1: show `p0 σ/(2 v₀) ≤ -u` via `Real.sqrt_le_sqrt` on squares
(`(p0σ/(2v₀))² = p0² cF E/(4 p0 (1-p0)) ≤ u²`) and `-u ≥ 0`.
-/

open Real

namespace GwPaper.Sg

theorem sc_tanOk1_sound {p0 cF u E : ℚ} (hp0 : 0 < p0) (hp1 : p0 < 1) (hcF : 0 ≤ cF) (hE : 0 ≤ E)
    (h : scTanOk1 p0 cF u E = true) :
    (u : ℝ) ≤ ((1 / 2 - (p0 : ℝ)) / Real.sqrt ((p0 : ℝ) * (1 - p0)) * p0 -
      Real.sqrt ((p0 : ℝ) * (1 - p0))) * Real.sqrt ((cF : ℝ) * E) := by
  unfold scTanOk1 at h
  have h' := of_decide_eq_true h
  obtain ⟨hu, hq⟩ := h'
  have hu' : (u : ℝ) ≤ 0 := by exact_mod_cast hu
  have hq' : (p0 : ℝ) * cF * E ≤ 4 * (1 - p0) * (u : ℝ) ^ 2 := by exact_mod_cast hq
  have ha : (0 : ℝ) < p0 := by exact_mod_cast hp0
  have hb : (0 : ℝ) < 1 - p0 := by
    have : (p0 : ℝ) < 1 := by exact_mod_cast hp1
    linarith
  have hcE : (0 : ℝ) ≤ (cF : ℝ) * E := by
    have h1 : (0 : ℝ) ≤ cF := by exact_mod_cast hcF
    have h2 : (0 : ℝ) ≤ E := by exact_mod_cast hE
    positivity
  set v0 := Real.sqrt ((p0 : ℝ) * (1 - p0)) with hv0def
  set σ := Real.sqrt ((cF : ℝ) * E) with hσdef
  have hv0sq : v0 ^ 2 = (p0 : ℝ) * (1 - p0) := Real.sq_sqrt (by positivity)
  have hv0pos : 0 < v0 := Real.sqrt_pos.mpr (by positivity)
  have hσsq : σ ^ 2 = (cF : ℝ) * E := Real.sq_sqrt hcE
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have key : (1 / 2 - (p0 : ℝ)) / v0 * p0 - v0 = -(p0 / (2 * v0)) := by
    field_simp
    nlinarith [hv0sq]
  rw [key]
  set X := (p0 : ℝ) / (2 * v0) * σ with hX
  have hX0 : 0 ≤ X := by positivity
  have hXsq : X ^ 2 = (p0 : ℝ) * (cF * E) / (4 * (1 - p0)) := by
    rw [hX, mul_pow, div_pow, hσsq, mul_pow, hv0sq]
    field_simp
    ring
  have hXle : X ^ 2 ≤ (u : ℝ) ^ 2 := by
    rw [hXsq, div_le_iff₀ (by positivity)]
    nlinarith
  have : -(p0 / (2 * v0)) * σ = -X := by rw [hX]; ring
  rw [this]
  by_contra hcon
  push Not at hcon
  nlinarith

theorem sc_tanOk2_sound {p0 cF H0 sAct E : ℚ} (hp0 : 0 < p0) (hp1 : p0 < 1) (hcF : 0 ≤ cF) (hE : 0 ≤ E)
    (h : scTanOk2 p0 cF H0 sAct E = true) :
    (sAct : ℝ) ≤ H0 - (1 / 2 - (p0 : ℝ)) / Real.sqrt ((p0 : ℝ) * (1 - p0)) * Real.sqrt ((cF : ℝ) * E) := by
  have ha : (0 : ℝ) < p0 := by exact_mod_cast hp0
  have hb : (0 : ℝ) < 1 - p0 := by
    have : (p0 : ℝ) < 1 := by exact_mod_cast hp1
    linarith
  have hcE : (0 : ℝ) ≤ (cF : ℝ) * E := by
    have h1 : (0 : ℝ) ≤ cF := by exact_mod_cast hcF
    have h2 : (0 : ℝ) ≤ E := by exact_mod_cast hE
    positivity
  have hv0sq : (Real.sqrt ((p0 : ℝ) * (1 - p0))) ^ 2 = (p0 : ℝ) * (1 - p0) :=
    Real.sq_sqrt (by positivity)
  have hv0pos : 0 < Real.sqrt ((p0 : ℝ) * (1 - p0)) := Real.sqrt_pos.mpr (by positivity)
  have hσsq : (Real.sqrt ((cF : ℝ) * E)) ^ 2 = (cF : ℝ) * E := Real.sq_sqrt hcE
  have hσ0 : 0 ≤ Real.sqrt ((cF : ℝ) * E) := Real.sqrt_nonneg _
  set v0 := Real.sqrt ((p0 : ℝ) * (1 - p0)) with hv0def
  set σ := Real.sqrt ((cF : ℝ) * E) with hσdef
  set w := (1 / 2 - (p0 : ℝ)) / v0 * σ with hw
  have hwsq : w ^ 2 = (1 / 2 - (p0 : ℝ)) ^ 2 * (cF * E) / ((p0 : ℝ) * (1 - p0)) := by
    rw [hw, mul_pow, div_pow, hσsq, hv0sq]
    ring
  suffices hs : w ≤ (H0 : ℝ) - sAct by linarith
  unfold scTanOk2 at h
  by_cases hp : p0 ≤ 1 / 2
  · simp only [hp, ite_true] at h
    obtain ⟨hA0, hq⟩ := of_decide_eq_true h
    have hA0' : (0 : ℝ) ≤ (H0 : ℝ) - sAct := by exact_mod_cast hA0
    have hq' : (1 / 2 - (p0 : ℝ)) ^ 2 * cF * E ≤ ((H0 : ℝ) - sAct) ^ 2 * (p0 * (1 - p0)) := by
      have := (Rat.cast_le (K := ℝ)).mpr hq
      push_cast at this
      exact this
    have hp' : (p0 : ℝ) ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr hp
      push_cast at this
      exact this
    generalize (H0 : ℝ) - sAct = A at hA0' hq' ⊢
    have hw0 : 0 ≤ w := by
      rw [hw]
      have : 0 ≤ 1 / 2 - (p0 : ℝ) := by linarith
      positivity
    have hwA : w ^ 2 ≤ A ^ 2 := by
      rw [hwsq, div_le_iff₀ (by positivity)]
      nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith
  · simp only [hp, ite_false] at h
    have hp' : (1 / 2 : ℝ) < p0 := by
      have := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp hp)
      push_cast at this
      exact this
    have hw0 : w ≤ 0 := by
      rw [hw]
      have : 1 / 2 - (p0 : ℝ) < 0 := by linarith
      have h1 : (1 / 2 - (p0 : ℝ)) / v0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg this.le hv0pos.le
      exact mul_nonpos_of_nonpos_of_nonneg h1 hσ0
    rcases of_decide_eq_true h with hA0 | hq
    · have hA0' : (0 : ℝ) ≤ (H0 : ℝ) - sAct := by exact_mod_cast hA0
      linarith
    · have hq' : ((H0 : ℝ) - sAct) ^ 2 * (p0 * (1 - p0)) ≤ ((p0 : ℝ) - 1 / 2) ^ 2 * cF * E := by
        have := (Rat.cast_le (K := ℝ)).mpr hq
        push_cast at this
        exact this
      generalize (H0 : ℝ) - sAct = A at hq' ⊢
      have hAw : A ^ 2 ≤ w ^ 2 := by
        rw [hwsq, le_div_iff₀ (by positivity)]
        nlinarith
      by_contra hcon
      push Not at hcon
      nlinarith

end GwPaper.Sg
