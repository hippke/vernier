-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScFixEn
import GwPaper.ScFixSer
import GwPaper.ScRat

/-!
# Sc package `ScValE`: `scEBound ≤ scEVal` (real bound → fixed point)

Given `ElL ≤ q e^{λlo}`, `ExL ≤ q e^{t/2} ≤ ExU` (`λhi = lhn/lhd`, `t = tn/td`):
`scEBound K λlo λhi t s ≤ scEVal ...`.

Source: `ScDefs.lean` (`scEVal`).

## Proof plan
Unfold `scEVal`, `scEBound`; `push_cast`. With `(S, c) = scEn ...` (`sc_en_sound`: `q Σ ≤ S`,
`q scCE K μ^{K+2} ≤ c`, `μ = lhn/(2 lhd) = λhi/2`, `x = tn/(2 td) = t/2`) and `xu = scPowFacHi ...`
(`sc_le_powFacHi`: `q x^{K+3}/(K+3)! ≤ xu`):
* `2 m_K ≤ 2 (c/q)(xu/q) ≤ 2 ((c*xu/q : ℕ) + 1)/q` (`Nat.lt_div_mul_add`-type);
* `e^{-λlo} (Σ + 2 m_K) ≤ (S + tail)/q · q/ElL ≤ (((S+tail)*q/ElL : ℕ) + 1)/q` (`e^{-λlo} ≤ q/ElL`);
* `s² e^{-t/2} scIobsHiR t ≤ s² scIobsHiQ t (q/ExL)` (`sc_iobsHiQ_cast`, `sc_iobsHiR_nonneg`, `sq_nonneg`).
-/

open Real Finset GwQ1

namespace GwPaper.Sg

private lemma scve_div (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h : a < b * (a / b + 1) := by
    have := Nat.lt_mul_div_succ a hb
    simpa [mul_comm] using this
  have h' : (a : ℝ) ≤ (b : ℝ) * (((a / b : ℕ) : ℝ) + 1) := by
    exact_mod_cast h.le
  linarith

theorem sc_eBound_le_eVal {q K lhn lhd tn td ElL ExL ExU : ℕ} {s t : ℚ} {lamLo : ℝ}
    (hq : 0 < q) (hlhd : 0 < lhd) (htd : 0 < td) (hElL0 : 0 < ElL) (hExL0 : 0 < ExL)
    (hElL : (ElL : ℝ) ≤ q * Real.exp lamLo)
    (hExL : (ExL : ℝ) ≤ q * Real.exp ((t : ℝ) / 2)) (hExU : (q : ℝ) * Real.exp ((t : ℝ) / 2) ≤ ExU)
    (ht : (t : ℝ) = (tn : ℝ) / td) (htpos : 0 < t) :
    scEBound K lamLo ((lhn : ℝ) / lhd) t s ≤ ((scEVal q K lhn lhd tn td ElL ExL ExU s t : ℚ) : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hElLR : (0 : ℝ) < ElL := by exact_mod_cast hElL0
  have hExLR : (0 : ℝ) < ExL := by exact_mod_cast hExL0
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
  have htdR : (0 : ℝ) < td := by exact_mod_cast htd
  have hlhdR : (0 : ℝ) < lhd := by exact_mod_cast hlhd
  have hx : (tn : ℝ) / ((2 * td : ℕ) : ℝ) = (t : ℝ) / 2 := by
    rw [ht]; push_cast; field_simp
  have hmu : ((lhn : ℝ) / lhd) / 2 = (lhn : ℝ) / ((2 * lhd : ℕ) : ℝ) := by
    push_cast; field_simp
  obtain ⟨hS, hc⟩ := sc_en_sound (q := q) (an := lhn) (ad := 2 * lhd) (xn := tn) (xd := 2 * td)
    (EL := ExL) (EU := ExU) (K := K) (t := (t : ℝ)) hq (by omega) (by omega) hExL0 htR.le hx hExL hExU
  have hxu := sc_le_powFacHi q tn (2 * td) (K + 3) (by omega)
  rw [hx] at hxu
  set S := (scEn q lhn (2 * lhd) tn (2 * td) ExL ExU K).1 with hSdef
  set c := (scEn q lhn (2 * lhd) tn (2 * td) ExL ExU K).2 with hcdef
  set xu := scPowFacHi q tn (2 * td) (K + 3) with hxudef
  rw [← hmu] at hS hc
  have hexp1 : Real.exp (-lamLo) ≤ (q : ℝ) / ElL := by
    rw [Real.exp_neg, le_div_iff₀ hElLR, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  have hexp2 : Real.exp (-(t : ℝ) / 2) ≤ (q : ℝ) / ExL := by
    have : Real.exp (-(t : ℝ) / 2) = (Real.exp ((t : ℝ) / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [this, le_div_iff₀ hExLR, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  -- tail
  set m : ℝ := scCE K * ((lhn : ℝ) / lhd / 2) ^ (K + 2) * (((t : ℝ) / 2) ^ (K + 3) / ((K + 3).factorial : ℝ))
    with hm
  have hcE : 0 < scCE K := sc_cE_pos K
  have hnn : 0 ≤ scCE K * ((lhn : ℝ) / lhd / 2) ^ (K + 2) := by positivity
  have hxupos : 0 ≤ ((t : ℝ) / 2) ^ (K + 3) / ((K + 3).factorial : ℝ) := by positivity
  have hc' : scCE K * ((lhn : ℝ) / lhd / 2) ^ (K + 2) ≤ c / q := by
    rw [le_div_iff₀ hqR]; linarith
  have hxu' : ((t : ℝ) / 2) ^ (K + 3) / ((K + 3).factorial : ℝ) ≤ xu / q := by
    rw [le_div_iff₀ hqR]; linarith
  have hm1 : m ≤ (c / q) * (xu / q) := by
    rw [hm]
    exact mul_le_mul hc' hxu' hxupos (by positivity)
  have hcxu : (c : ℝ) * xu / q ≤ ((c * xu / q : ℕ) : ℝ) + 1 := by
    have := scve_div (c * xu) q hq
    push_cast at this
    exact this
  have hm2 : m ≤ (((c * xu / q : ℕ) : ℝ) + 1) / q := by
    calc m ≤ (c / q) * (xu / q) := hm1
      _ = ((c : ℝ) * xu / q) / q := by field_simp
      _ ≤ _ := by gcongr
  set N : ℕ := S + 2 * (c * xu / q + 1) with hN
  have hNR : (N : ℝ) = S + 2 * (((c * xu / q : ℕ) : ℝ) + 1) := by rw [hN]; push_cast; ring
  have hsum : (∑ k ∈ range K, scCE k * ((lhn : ℝ) / lhd / 2) ^ (k + 2) * (1 - chiSf (k + 2) (t : ℝ)))
      + 2 * m ≤ (N : ℝ) / q := by
    have h1 : (∑ k ∈ range K, scCE k * ((lhn : ℝ) / lhd / 2) ^ (k + 2) * (1 - chiSf (k + 2) (t : ℝ)))
        ≤ S / q := by rw [le_div_iff₀ hqR]; linarith
    have h2 : 2 * m ≤ 2 * ((((c * xu / q : ℕ) : ℝ) + 1) / q) := by linarith
    have h3 : (N : ℝ) / q = S / q + 2 * ((((c * xu / q : ℕ) : ℝ) + 1) / q) := by
      rw [hNR]; field_simp
    rw [h3]; linarith
  have hsumnn : 0 ≤ (∑ k ∈ range K, scCE k * ((lhn : ℝ) / lhd / 2) ^ (k + 2) * (1 - chiSf (k + 2) (t : ℝ)))
      + 2 * m := by
    have h1 : 0 ≤ (∑ k ∈ range K, scCE k * ((lhn : ℝ) / lhd / 2) ^ (k + 2) * (1 - chiSf (k + 2) (t : ℝ))) :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (sc_cE_pos k).le (by positivity)) (sc_one_sub_chiSf_nonneg _ htR.le)
    have h2 : 0 ≤ m := by rw [hm]; exact mul_nonneg hnn hxupos
    linarith
  have hE1 : Real.exp (-lamLo) * ((∑ k ∈ range K, scCE k * ((lhn : ℝ) / lhd / 2) ^ (k + 2) *
      (1 - chiSf (k + 2) (t : ℝ))) + 2 * m) ≤ ((((N * q / ElL : ℕ) : ℝ) + 1) / q) := by
    calc _ ≤ (q / ElL : ℝ) * ((N : ℝ) / q) := by
          apply mul_le_mul hexp1 hsum hsumnn (by positivity)
      _ = ((N : ℝ) * q / ElL) / q := by field_simp
      _ ≤ _ := by
          have := scve_div (N * q) ElL hElL0
          push_cast at this
          gcongr
  have hI := sc_iobsHiR_nonneg (t := (t : ℝ)) htR
  have hE2 : (s : ℝ) ^ 2 * (Real.exp (-(t : ℝ) / 2) * scIobsHiR t) ≤
      (s : ℝ) ^ 2 * scIobsHiR t * ((q : ℝ) / ExL) := by
    have : Real.exp (-(t : ℝ) / 2) * scIobsHiR t ≤ scIobsHiR t * ((q : ℝ) / ExL) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hexp2 hI
    calc _ ≤ (s : ℝ) ^ 2 * (scIobsHiR t * ((q : ℝ) / ExL)) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring
  unfold scEBound
  have hrhs : ((scEVal q K lhn lhd tn td ElL ExL ExU s t : ℚ) : ℝ) =
      (((N * q / ElL : ℕ) : ℝ) + 1) / q + (s : ℝ) ^ 2 * scIobsHiR t * ((q : ℝ) / ExL) := by
    unfold scEVal
    rw [← sc_iobsHiQ_cast]
    push_cast
    rfl
  rw [hrhs]
  have : (2 : ℝ) * (scCE K * ((lhn : ℝ) / lhd / 2) ^ (K + 2) * (((t : ℝ) / 2) ^ (K + 3) / ((K + 3).factorial : ℝ))) = 2 * m := by rw [hm]
  rw [show ((lhn : ℝ) / lhd) = (lhn : ℝ) / lhd from rfl]
  linarith [hE1, hE2]

end GwPaper.Sg
