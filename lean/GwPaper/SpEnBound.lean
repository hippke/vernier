-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScEnTail
import GwPaper.ScChiTail
import GwPaper.SpEnSeries
import GwPaper.SpTail
import GwPaper.SpVander2

/-!
# SpEnBound

Energy bound over a λ box: `spEnIdeal λ t ≤ spEnBound K λlo λhi t`.
Plan: `sp_enIdeal_eq`; `e^{-λ} ≤ e^{-λlo}`, every term increasing in `μ` (nonnegative coefficients); split the series at
`K`; tail terms `≤ cE2_k μhi^{k+2} x^{k+2}/(k+2)!` (`ScChiTail.sc_one_sub_chiSf_le`), consecutive ratio
`spEnRatio k μhi x`, antitone in `k` (polynomial inequality), `≤ 1/2` from `k = K`; `sp_geom_tail`.
(Copy of `ScEnTail.sc_capE0_le`.)
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

private theorem spen_ratio_eq (k : ℕ) (mu x : ℝ) :
    spEnRatio k mu x = mu * x * (((2 * (k:ℝ) + 4) * (2 * k + 3)) / ((k + 2) * (k + 1) * (k + 3) * (k + 3))) := by
  unfold spEnRatio
  have h1 : (0:ℝ) < k + 3 := by positivity
  have h2 : (0:ℝ) < k + 1 := by positivity
  have h3 : (0:ℝ) < k + 2 := by positivity
  field_simp

private theorem spen_g_succ (k : ℕ) :
    (((2 * ((k+1:ℕ):ℝ) + 4) * (2 * ((k+1:ℕ):ℝ) + 3)) /
      ((((k+1:ℕ):ℝ) + 2) * (((k+1:ℕ):ℝ) + 1) * (((k+1:ℕ):ℝ) + 3) * (((k+1:ℕ):ℝ) + 3))) ≤
    (((2 * (k:ℝ) + 4) * (2 * k + 3)) / ((k + 2) * (k + 1) * (k + 3) * (k + 3))) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk, mul_nonneg (mul_nonneg hk hk) (mul_nonneg hk hk),
    mul_nonneg (mul_nonneg (mul_nonneg hk hk) hk) (mul_nonneg hk hk)]

theorem sp_enRatio_anti {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) {k k' : ℕ} (hk : k ≤ k') :
    spEnRatio k' mu x ≤ spEnRatio k mu x := by
  have hmx : 0 ≤ mu * x := mul_nonneg hmu hx
  induction k', hk using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    rw [spen_ratio_eq, spen_ratio_eq]
    exact mul_le_mul_of_nonneg_left (spen_g_succ n) hmx

private theorem spen_ce_pos (k : ℕ) : 0 < spCE2 k := by
  unfold spCE2; positivity

private theorem spen_major_succ (mu x : ℝ) (k : ℕ) :
    spCE2 (k + 1) * mu ^ (k + 1 + 2) * (x ^ (k + 1 + 2) / ((k + 1 + 2).factorial : ℝ)) =
      spCE2 k * mu ^ (k + 2) * (x ^ (k + 2) / ((k + 2).factorial : ℝ)) * spEnRatio k mu x := by
  unfold spCE2 spEnRatio
  have e : k + 1 + 2 = k + 3 := by ring
  have e2 : 2 * (k + 1) + 2 = 2 * k + 4 := by ring
  have F1 : ((2 * k + 4).factorial : ℝ) = (2 * k + 4) * (2 * k + 3) * ((2 * k + 2).factorial : ℝ) := by
    rw [show 2 * k + 4 = (2 * k + 3) + 1 by ring, Nat.factorial_succ, show 2 * k + 3 = (2 * k + 2) + 1 by ring,
      Nat.factorial_succ]
    push_cast; ring
  have F2 : ((k + 3).factorial : ℝ) = (k + 3) * (k + 2) * ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, show k + 2 = (k + 1) + 1 by ring, Nat.factorial_succ]
    push_cast; ring
  have F3 : ((k + 2).factorial : ℝ) = (k + 2) * ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have F4 : ((k + 1).factorial : ℝ) = (k + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [e, e2, F1, F2, F3]
  rw [F4] at *
  have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
  have hg : (k.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (0:ℝ) < k + 3 := by positivity
  have h2 : (0:ℝ) < k + 1 := by positivity
  have h3 : (0:ℝ) < k + 2 := by positivity
  have hh : ((2 * k + 2).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem spen_nonneg {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ spCE2 k * mu ^ (k + 2) * (x ^ (k + 2) / ((k + 2).factorial : ℝ)) := by
  have := spen_ce_pos k
  positivity

private theorem spen_ratio_nonneg {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ spEnRatio k mu x := by
  unfold spEnRatio; positivity

theorem sp_enIdeal_le {lam lamLo lamHi t : ℝ} (hlo : 0 ≤ lamLo) (hlam : lam ∈ Icc lamLo lamHi) (ht : 0 < t) (K : ℕ)
    (hr : spEnRatio K (lamHi / 2) (t / 2) ≤ 1 / 2) : spEnIdeal lam t ≤ spEnBound K lamLo lamHi t := by
  obtain ⟨hl1, hl2⟩ := hlam
  have hl0 : 0 ≤ lam := le_trans hlo hl1
  have hh0 : 0 ≤ lamHi := le_trans hl0 hl2
  have hmuh : 0 ≤ lamHi / 2 := by positivity
  have htx : 0 ≤ t / 2 := by positivity
  have ht0 : 0 ≤ t := ht.le
  rw [sp_enIdeal_eq hl0 ht]
  unfold spEnBound
  -- major series
  set M : ℕ → ℝ := fun k => spCE2 k * (lamHi / 2) ^ (k + 2) * ((t / 2) ^ (k + 2) / ((k + 2).factorial : ℝ)) with hM
  have hMnn : ∀ k, 0 ≤ M k := fun k => spen_nonneg hmuh htx k
  have hMr : ∀ k, K ≤ k → M (k + 1) ≤ M k / 2 := by
    intro k hk
    have h1 : M (k + 1) = M k * spEnRatio k (lamHi / 2) (t / 2) := spen_major_succ _ _ k
    have hr' : spEnRatio k (lamHi / 2) (t / 2) ≤ 1 / 2 :=
      le_trans (sp_enRatio_anti hmuh htx hk) hr
    rw [h1]
    have := hMnn k
    nlinarith
  obtain ⟨hMs, hMt⟩ := sp_geom_tail hMnn hMr
  have hle : ∀ k : ℕ, spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) ≤
      spCE2 k * (lamHi / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) := by
    intro k
    have hc := spen_ce_pos k
    have hn := sc_one_sub_chiSf_nonneg (k + 1) ht0
    have hp : (lam / 2) ^ (k + 2) ≤ (lamHi / 2) ^ (k + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le) hn
  have hle2 : ∀ k : ℕ, spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) ≤ M k := by
    intro k
    refine le_trans (hle k) ?_
    have h := sc_one_sub_chiSf_le (k + 1) ht0
    have hc := spen_ce_pos k
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hnn : ∀ k : ℕ, 0 ≤ spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) := fun k => by
    have := spen_ce_pos k
    have := sc_one_sub_chiSf_nonneg (k + 1) ht0
    positivity
  have hS : Summable (fun k : ℕ => spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t)) :=
    Summable.of_nonneg_of_le hnn hle2 hMs
  have hsplit := hS.sum_add_tsum_nat_add K
  have htail : ∑' j : ℕ, spCE2 (j + K) * (lam / 2) ^ (j + K + 2) * (1 - chiSf (j + K + 1) t) ≤
      2 * M K := by
    refine le_trans ?_ hMt
    exact Summable.tsum_le_tsum (fun j => hle2 (j + K)) ((summable_nat_add_iff K).mpr hS)
      ((summable_nat_add_iff K).mpr hMs)
  have hhead : ∑ k ∈ range K, spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) ≤
      ∑ k ∈ range K, spCE2 k * (lamHi / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) :=
    Finset.sum_le_sum (fun k _ => hle k)
  have hfin : ∑' k : ℕ, spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) ≤
      ∑ k ∈ range K, spCE2 k * (lamHi / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) + 2 * M K := by
    rw [← hsplit]; linarith
  have htn : 0 ≤ ∑' k : ℕ, spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) := tsum_nonneg hnn
  have hexp : Real.exp (-lam) ≤ Real.exp (-lamLo) := Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ Real.exp (-lamLo) * ∑' k : ℕ, spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) :=
        mul_le_mul_of_nonneg_right hexp htn
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin (Real.exp_pos _).le

end GwPaper.Sp
