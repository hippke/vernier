-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScFixSer
import GwPaper.ScRat

/-!
# Sc package `ScValS`: the smooth-fit test `scSOk` implies `s ≤ scSTanBound`

`scSOk = true` means `s (t+2) 4 EmU ≤ 2 t² λlo C` with `C = scSer q (lln tn) (4 lld td) 2 K`
`≤ q scSerPart 2 K (λlo t/4)` and `EmU ≥ q e^{λhi/2}`; hence
`s ≤ 2t²/(t+2) · λlo/4 · C/EmU ≤ 2t²/(t+2) · e^{-λhi/2} (λlo/4) scSerPart 2 K (λlo t/4)`.

Source: `ScDefs.lean` (`scSOk`); the S2 certificate verifier (`s_obs ≤ s_tan_lo`).

## Proof plan
`decide_eq_true_iff` on `scSOk`, cast the rational inequality to `ℝ` (`exact_mod_cast`), divide by
`4 (t+2) EmU > 0` (`le_div_iff₀`), then `C/EmU ≤ (C/q) e^{-λhi/2}` and `sc_ser_le` (with
`(lln tn : ℝ)/(4 lld td) = λlo t/4`), all factors nonneg (`λlo ≥ 0`, `t > 0`).
-/

open Real Finset

namespace GwPaper.Sg

theorem sc_sOk_sound {q K lln lld tn td EmU : ℕ} {s t lamLo : ℚ} {lamHi : ℝ}
    (hq : 0 < q) (hlld : 0 < lld) (htd : 0 < td) (hEmU0 : 0 < EmU)
    (hEmU : (q : ℝ) * Real.exp (lamHi / 2) ≤ EmU) (hlamLo : (lamLo : ℝ) = (lln : ℝ) / lld) (hlo : 0 ≤ lamLo)
    (ht : (t : ℝ) = (tn : ℝ) / td) (htpos : 0 < t) (h : scSOk q K lln lld tn td EmU s t lamLo = true) :
    (s : ℝ) ≤ scSTanBound K lamLo lamHi t := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hEr : (0 : ℝ) < EmU := by exact_mod_cast hEmU0
  have htr : (0 : ℝ) < t := by exact_mod_cast htpos
  have hloR : (0 : ℝ) ≤ lamLo := by exact_mod_cast hlo
  have hzz : ((lln * tn : ℕ) : ℝ) / ((4 * lld * td : ℕ) : ℝ) = (lamLo : ℝ) * t / 4 := by
    rw [ht, hlamLo]; push_cast
    have : (lld : ℝ) ≠ 0 := by positivity
    have : (td : ℝ) ≠ 0 := by positivity
    field_simp
  have hC := sc_ser_le q (lln * tn) (4 * lld * td) 2 K (by positivity)
  rw [hzz] at hC
  set P : ℝ := scSerPart 2 K ((lamLo : ℝ) * t / 4) with hP
  have hP0 : 0 ≤ P := by
    rw [hP]; unfold scSerPart
    exact Finset.sum_nonneg fun k _ => by positivity
  set C : ℝ := ((scSer q (lln * tn) (4 * lld * td) 2 K : ℕ) : ℝ) with hCdef
  have htest : (s : ℝ) * (t + 2) * 4 * EmU ≤ 2 * (t : ℝ) ^ 2 * lamLo * C := by
    unfold scSOk at h
    simp only [decide_eq_true_eq] at h
    rw [hCdef]
    exact_mod_cast h
  unfold scSTanBound
  have hexp : 0 < Real.exp (lamHi / 2) := Real.exp_pos _
  have hneg : Real.exp (-lamHi / 2) = (Real.exp (lamHi / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hRHS0 : 0 ≤ 2 * (t : ℝ) ^ 2 / (t + 2) *
      (Real.exp (-lamHi / 2) * ((lamLo : ℝ) / 4) * P) := by positivity
  rcases le_or_gt (s : ℝ) 0 with hs | hs
  · exact le_trans hs hRHS0
  · have h1 : (s : ℝ) * (t + 2) * 4 * (q * Real.exp (lamHi / 2)) ≤
        2 * (t : ℝ) ^ 2 * lamLo * (q * P) := by
      calc _ ≤ (s : ℝ) * (t + 2) * 4 * EmU :=
            mul_le_mul_of_nonneg_left hEmU (by positivity)
        _ ≤ _ := htest
        _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
    rw [hneg]
    rw [show 2 * (t : ℝ) ^ 2 / (t + 2) * ((Real.exp (lamHi / 2))⁻¹ * ((lamLo : ℝ) / 4) * P)
        = (2 * (t : ℝ) ^ 2 * lamLo * (q * P)) / ((t + 2) * 4 * (q * Real.exp (lamHi / 2))) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith

end GwPaper.Sg
