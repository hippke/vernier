-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaRetained
import GwPaper.TaCubic
import GwPaper.TaMinkowski

/-!
# Ta package `TaHeadline`: retained power of the cubic phase (headline of Ta)

* `ta_latMis_eq`: `(√(amp μ t) + √amp σ)² = latMis amp μ σ t` for `amp, μ, t, σ ≥ 0`.
* `ta_retained_cubic_core` (= `TaMain.ta_retained_cubic`): metric form `≤ amp μ t` plus a segment error of mean
  square `≤ amp σ²` keep at least `retCos2 (latMis amp μ σ t)` of the power.

## Proof plan
* `ta_latMis_eq`: `unfold latMis`; `√(amp μ t) = √amp √(μ t)` (`Real.sqrt_mul hamp`, `mul_assoc`); then
  `(√amp √(μt) + √amp σ)² = (√amp)² (√(μt) + σ)²` (`ring`) and `(√amp)² = amp` (`Real.sq_sqrt hamp`).
* core: `Y g i := 2π cubicPhase Δ (tm g i)`, `cY g := Σ_j w g j Y g j`. `msPhase Y cY = qform (phaseMetric ..) Δ`
  (`ta_ms_cubic_core`) `≤ amp μ t = (√(amp μ t))²` (`Real.sq_sqrt`, `positivity`). `msPhase Z cZ ≤ amp σ² =
  (√amp σ)²` (`mul_pow`, `Real.sq_sqrt hamp`). `ta_ms_add_core` with `a = √(amp μ t)`, `b = √amp σ` gives
  `msPhase (Y + Z) (cY + cZ) ≤ (a + b)² = latMis amp μ σ t` (`ta_latMis_eq`). If `latMis ≤ (π/2)²`:
  `ta_retained_cos2_core` with `c = cY + cZ`, `m = latMis`. Else `retCos2 (latMis ..) = 0` (`unfold retCos2;
  rw [if_neg]`) and `ta_retPow_nonneg`. The pattern `fun g i => Y g i + Z g i` is syntactically the statement's
  `fun g i => 2 * π * cubicPhase Δ (tm g i) + Z g i` (`rfl`/`show`).
-/

open Real Finset

namespace GwPaper.Ct

variable {γ ι : Type*}

theorem ta_latMis_eq (amp μ σ t : ℝ) (hamp : 0 ≤ amp) (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) (ht : 0 ≤ t) :
    (Real.sqrt (amp * (μ * t)) + Real.sqrt amp * σ) ^ 2 = latMis amp μ σ t := by
  unfold latMis
  have h1 : Real.sqrt (amp * (μ * t)) = Real.sqrt amp * Real.sqrt (μ * t) := Real.sqrt_mul hamp (μ * t)
  have h2 : Real.sqrt amp ^ 2 = amp := Real.sq_sqrt hamp
  rw [h1]
  calc (Real.sqrt amp * Real.sqrt (μ * t) + Real.sqrt amp * σ) ^ 2
      = Real.sqrt amp ^ 2 * (Real.sqrt (μ * t) + σ) ^ 2 := by ring
    _ = amp * (Real.sqrt (μ * t) + σ) ^ 2 := by rw [h2]

theorem ta_retained_cubic_core (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (tm : γ → ι → ℝ) (hw : IsWeights G s v w) (Δ : Fin 3 → ℝ) (Z : γ → ι → ℝ) (cZ : γ → ℝ) (amp μ σ t : ℝ)
    (hamp : 0 ≤ amp) (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hmet : qform (phaseMetric G s v w tm) Δ ≤ amp * (μ * t))
    (hZ : msPhase G s v w Z cZ ≤ amp * σ ^ 2) :
    retCos2 (latMis amp μ σ t) ≤ retPow G s v w (fun g i => 2 * π * cubicPhase Δ (tm g i) + Z g i) := by
  have hY : msPhase G s v w (fun g i => 2 * π * cubicPhase Δ (tm g i))
      (fun g => ∑ j ∈ s g, w g j * (2 * π * cubicPhase Δ (tm g j)))
      ≤ (Real.sqrt (amp * (μ * t))) ^ 2 := by
    rw [ta_ms_cubic_core G s v w tm hw Δ, Real.sq_sqrt (mul_nonneg hamp (mul_nonneg hμ ht))]
    exact hmet
  have hZ' : msPhase G s v w Z cZ ≤ (Real.sqrt amp * σ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hamp]
    exact hZ
  have hsum := ta_ms_add_core G s v w hw (fun g i => 2 * π * cubicPhase Δ (tm g i)) Z
    (fun g => ∑ j ∈ s g, w g j * (2 * π * cubicPhase Δ (tm g j))) cZ
    (Real.sqrt (amp * (μ * t))) (Real.sqrt amp * σ) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) hσ) hY hZ'
  rw [ta_latMis_eq amp μ σ t hamp hμ hσ ht] at hsum
  by_cases hm : latMis amp μ σ t ≤ (π / 2) ^ 2
  · exact ta_retained_cos2_core G s v w _ _ hw _ hm hsum
  · unfold retCos2
    rw [if_neg hm]
    exact ta_retPow_nonneg G s v w _ hw

end GwPaper.Ct
