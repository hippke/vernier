-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScChiTail
import GwPaper.SpSqSeries
import GwPaper.SpTail
import GwPaper.SpVander2

/-!
# SpSqBound

Second-moment bound over a λ box: `spSqIdeal λ t ≤ spSqBound K λlo λhi t`.
Plan: as `SpEnBound`; the `k = 0` term is `1` (`spG 0 = 1`, `spA 0 = 1`), the others are reindexed `k = j + 1`
(`spG (j+1) = 1 - chiSf j t`); tail terms `≤ a_{j+1} μhi^{j+1} x^{j+1}/(j+1)!`, ratio `spSqRatio j μhi x`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

private def sqM (mu x : ℝ) (j : ℕ) : ℝ :=
  spA (j + 1) * mu ^ (j + 1) * (x ^ (j + 1) / ((j + 1).factorial : ℝ))

private theorem sq_ratio_eq (j : ℕ) (mu x : ℝ) :
    spSqRatio j mu x = mu * x * (2 * (2 * (j:ℝ) + 3) / ((j + 2) * (j + 2) * (j + 2))) := by
  unfold spSqRatio
  have h : (0:ℝ) < j + 2 := by positivity
  field_simp

private theorem sq_g_succ (j : ℕ) :
    2 * (2 * ((j+1:ℕ):ℝ) + 3) / ((((j+1:ℕ):ℝ) + 2) * (((j+1:ℕ):ℝ) + 2) * (((j+1:ℕ):ℝ) + 2)) ≤
    2 * (2 * (j:ℝ) + 3) / ((j + 2) * (j + 2) * (j + 2)) := by
  have hk : (0:ℝ) ≤ j := Nat.cast_nonneg j
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk, mul_nonneg (mul_nonneg hk hk) (mul_nonneg hk hk),
    mul_nonneg (mul_nonneg (mul_nonneg hk hk) hk) (mul_nonneg hk hk)]

theorem sp_sqRatio_anti {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) {k k' : ℕ} (hk : k ≤ k') :
    spSqRatio k' mu x ≤ spSqRatio k mu x := by
  have hmx : 0 ≤ mu * x := mul_nonneg hmu hx
  induction k', hk using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    rw [sq_ratio_eq, sq_ratio_eq]
    exact mul_le_mul_of_nonneg_left (sq_g_succ n) hmx

private theorem sqM_succ (mu x : ℝ) (j : ℕ) : sqM mu x (j + 1) = sqM mu x j * spSqRatio j mu x := by
  unfold sqM spSqRatio
  rw [sp_A_succ (j + 1), Nat.factorial_succ (j + 1)]
  have hf : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  have h : (0:ℝ) < j + 2 := by positivity
  have h1 : (0:ℝ) < j + 1 := by positivity
  field_simp
  ring

private theorem sqM_nonneg {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) (j : ℕ) : 0 ≤ sqM mu x j := by
  have := sp_A_pos (j + 1)
  unfold sqM; positivity

private theorem sq_ratio_nonneg {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) (j : ℕ) : 0 ≤ spSqRatio j mu x := by
  unfold spSqRatio; positivity

theorem sp_sqIdeal_le {lam lamLo lamHi t : ℝ} (hlo : 0 ≤ lamLo) (hlam : lam ∈ Icc lamLo lamHi) (ht : 0 < t) (K : ℕ)
    (hr : spSqRatio K (lamHi / 2) (t / 2) ≤ 1 / 2) : spSqIdeal lam t ≤ spSqBound K lamLo lamHi t := by
  obtain ⟨hl1, hl2⟩ := hlam
  have hl0 : 0 ≤ lam := le_trans hlo hl1
  have hh0 : 0 ≤ lamHi := le_trans hl0 hl2
  have hmuh : 0 ≤ lamHi / 2 := by positivity
  have htx : 0 ≤ t / 2 := by positivity
  rw [sp_sqIdeal_eq hl0 ht]
  unfold spSqBound
  have hgeom := sp_geom_tail (f := sqM (lamHi / 2) (t / 2)) (fun j => sqM_nonneg hmuh htx j) (K := K)
    (fun k hk => by
      rw [sqM_succ]
      have hr' : spSqRatio k (lamHi / 2) (t / 2) ≤ 1 / 2 :=
        le_trans (sp_sqRatio_anti hmuh htx hk) hr
      have := sqM_nonneg hmuh htx k
      nlinarith)
  obtain ⟨hsumM, htailM⟩ := hgeom
  have hG : ∀ j : ℕ, 0 ≤ spG (j + 1) t := fun j => by
    show 0 ≤ 1 - chiSf j t
    exact sc_one_sub_chiSf_nonneg j ht.le
  have hterm : ∀ k : ℕ, spA (k + 1) * (lam / 2) ^ (k + 1) * spG (k + 1) t ≤
      spA (k + 1) * (lamHi / 2) ^ (k + 1) * spG (k + 1) t := by
    intro k
    have hc := sp_A_pos (k + 1)
    have hp : (lam / 2) ^ (k + 1) ≤ (lamHi / 2) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le) (hG k)
  have hmaj : ∀ k : ℕ, spA (k + 1) * (lam / 2) ^ (k + 1) * spG (k + 1) t ≤ sqM (lamHi / 2) (t / 2) k := by
    intro k
    refine le_trans (hterm k) ?_
    have h := sc_one_sub_chiSf_le k ht.le
    have hc := sp_A_pos (k + 1)
    unfold sqM
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hnn : ∀ k : ℕ, 0 ≤ spA (k + 1) * (lam / 2) ^ (k + 1) * spG (k + 1) t := fun k => by
    have := sp_A_pos (k + 1)
    have := hG k
    positivity
  have hS1 : Summable (fun k : ℕ => spA (k + 1) * (lam / 2) ^ (k + 1) * spG (k + 1) t) :=
    Summable.of_nonneg_of_le hnn hmaj hsumM
  have hS : Summable (fun k : ℕ => spA k * (lam / 2) ^ k * spG k t) :=
    (summable_nat_add_iff 1).mp hS1
  have hsplit := hS1.sum_add_tsum_nat_add K
  have htail : ∑' j : ℕ, spA (j + K + 1) * (lam / 2) ^ (j + K + 1) * spG (j + K + 1) t ≤
      2 * sqM (lamHi / 2) (t / 2) K := by
    refine le_trans ?_ htailM
    refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff K).mpr hS1)
      ((summable_nat_add_iff K).mpr hsumM)
    exact hmaj (j + K)
  have hhead : ∑ k ∈ range K, spA (k + 1) * (lam / 2) ^ (k + 1) * spG (k + 1) t ≤
      ∑ k ∈ range K, spA (k + 1) * (lamHi / 2) ^ (k + 1) * (1 - chiSf k t) :=
    Finset.sum_le_sum (fun k _ => hterm k)
  have hfull : ∑' k : ℕ, spA k * (lam / 2) ^ k * spG k t =
      1 + ∑ k ∈ range K, spA (k + 1) * (lam / 2) ^ (k + 1) * spG (k + 1) t +
        ∑' j : ℕ, spA (j + K + 1) * (lam / 2) ^ (j + K + 1) * spG (j + K + 1) t := by
    rw [← hS.sum_add_tsum_nat_add (K + 1)]
    rw [Finset.sum_range_succ']
    have e : ∀ j : ℕ, j + (K + 1) = j + K + 1 := fun j => by omega
    simp only [e]
    simp [sp_A_zero, spG]
    ring
  have hfin : ∑' k : ℕ, spA k * (lam / 2) ^ k * spG k t ≤
      1 + ∑ k ∈ range K, spA (k + 1) * (lamHi / 2) ^ (k + 1) * (1 - chiSf k t)
        + 2 * (spA (K + 1) * (lamHi / 2) ^ (K + 1) * ((t / 2) ^ (K + 1) / ((K + 1).factorial : ℝ))) := by
    rw [hfull]
    have : sqM (lamHi / 2) (t / 2) K = spA (K + 1) * (lamHi / 2) ^ (K + 1) * ((t / 2) ^ (K + 1) / ((K + 1).factorial : ℝ)) := rfl
    rw [this] at htail
    linarith
  have hnn0 : 0 ≤ ∑' k : ℕ, spA k * (lam / 2) ^ k * spG k t :=
    tsum_nonneg (fun k => by
      have := sp_A_pos k
      have : 0 ≤ spG k t := by
        cases k with
        | zero => simp [spG]
        | succ j => exact hG j
      positivity)
  have hexp : Real.exp (-lam) ≤ Real.exp (-lamLo) := Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ Real.exp (-lamLo) * ∑' k : ℕ, spA k * (lam / 2) ^ k * spG k t :=
        mul_le_mul_of_nonneg_right hexp hnn0
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin (Real.exp_pos _).le

end GwPaper.Sp
