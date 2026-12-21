-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q9: Depth-to-noncentrality mapping for the per-sample model:

 λ(D, c, C) = CONST_RHO2 · (T'(C)/T_obs) · g(c) / D², CONST_RHO2 = 0.16 · 2 · 0.75 · T_obs,
 T'(C) = min(T_obs, C / 2B), 2B = 2960 samples/s, T_obs = 365 d, g(c) = ((1+c²)²/4 + c²)/0.8.

0.16 = per-detector SNR² per second at depth D = 1 (project convention), 2 detectors, duty factor 0.75;
`C` counts real samples read at 2B = 2960 s⁻¹ (per-sample model). This file only fixes the formula.
-/
import GwQ1.Certificate

noncomputable section

namespace GwQ9

open GwQ1 Set

/-- One year of observation, in seconds. -/
def Tobs : ℝ := 365 * 86400

/-- Noncentrality `λ(D, c, C)` for `C` samples read (`Cs : ℝ`), depth `D`, inclination `c`. -/
def lamU3 (Cs D c : ℝ) : ℝ := (16 / 100) * 2 * (75 / 100) * min Tobs (Cs / 2960) * gOrient c / D ^ 2

lemma lamU3_nonneg {Cs : ℝ} (hC : 0 ≤ Cs) (D c : ℝ) : 0 ≤ lamU3 Cs D c := by
  unfold lamU3 Tobs
  have : 0 ≤ min (365 * 86400 : ℝ) (Cs / 2960) := le_min (by norm_num) (by positivity)
  have := gOrient_nonneg c
  positivity

lemma lamU3_monotoneOn {Cs : ℝ} (hC : 0 ≤ Cs) (D : ℝ) : MonotoneOn (lamU3 Cs D) (Ici 0) := by
  intro a ha b hb hab
  unfold lamU3
  have h0 : 0 ≤ (16 / 100 : ℝ) * 2 * (75 / 100) * min Tobs (Cs / 2960) := by
    unfold Tobs
    have : 0 ≤ min (365 * 86400 : ℝ) (Cs / 2960) := le_min (by norm_num) (by positivity)
    positivity
  have := mul_le_mul_of_nonneg_left (gOrient_monotoneOn ha hb hab) h0
  exact div_le_div_of_nonneg_right this (sq_nonneg D)

/-- `λ` decreases with depth and increases with the number of samples read. -/
lemma lamU3_anti {Cs Cs' D D' : ℝ} (hC0 : 0 ≤ Cs') (hC : Cs' ≤ Cs) (hD0 : 0 < D) (hD : D ≤ D')
    (c : ℝ) : lamU3 Cs' D' c ≤ lamU3 Cs D c := by
  unfold lamU3
  have hg := gOrient_nonneg c
  have hm : min Tobs (Cs' / 2960) ≤ min Tobs (Cs / 2960) :=
    min_le_min_left _ (div_le_div_of_nonneg_right hC (by norm_num))
  have hm0 : 0 ≤ min Tobs (Cs' / 2960) := by
    unfold Tobs; exact le_min (by norm_num) (by positivity)
  have hnum : (16 / 100 : ℝ) * 2 * (75 / 100) * min Tobs (Cs' / 2960) * gOrient c ≤
      (16 / 100 : ℝ) * 2 * (75 / 100) * min Tobs (Cs / 2960) * gOrient c := by
    gcongr
  have hD2 : D ^ 2 ≤ D' ^ 2 := pow_le_pow_left₀ hD0.le hD 2
  calc (16 / 100 : ℝ) * 2 * (75 / 100) * min Tobs (Cs' / 2960) * gOrient c / D' ^ 2
      ≤ (16 / 100 : ℝ) * 2 * (75 / 100) * min Tobs (Cs / 2960) * gOrient c / D' ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ (16 / 100 : ℝ) * 2 * (75 / 100) * min Tobs (Cs / 2960) * gOrient c / D ^ 2 :=
        div_le_div_of_nonneg_left (by have := hm0.trans hm; positivity) (by positivity) hD2

end GwQ9
