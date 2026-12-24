-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfDotSound

/-!
# CfUSound: the scaled moments `U_k = A_k / k!`

`cfUTab cfWList K = cfUList (cfAList cfWList K) 0 1`: entry `k` is `(⌊A_k.1 / k!⌋, ⌈A_k.2 / k!⌉)`, so it brackets
`P'_k / k! · 2^320`.

## Plan
Induction on the list for `cfUList` (generalizing `k f`, invariant `f = k!`): entry `i` is
`(⌊a_i.1/(k+i)!⌋, ⌈a_i.2/(k+i)!⌉)` (`Nat.factorial_succ`); then `cfAList_sound`, `Nat.cast_div_le`, `cfCdiv_ge`,
`div_le_div_of_nonneg_right`. Length lemma by the same induction.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private theorem cfu_cdiv_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((cfCdiv a b : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h3 : a ≤ (cfCdiv a b) * b := by
    have h1 := Nat.div_add_mod (a + (b - 1)) b
    have h2 := Nat.mod_lt (a + (b - 1)) hb
    show a ≤ ((a + (b - 1)) / b) * b
    generalize (a + (b - 1)) / b = q at *
    generalize (a + (b - 1)) % b = r at *
    rw [Nat.mul_comm] at h1
    omega
  exact_mod_cast h3

private theorem cfu_list_len (A : List (ℕ × ℕ)) : ∀ (k f : ℕ), (cfUList A k f).length = A.length := by
  induction A with
  | nil => intro k f; simp [cfUList]
  | cons a as ih => intro k f; simp only [cfUList, List.length_cons]; rw [ih]

private theorem cfu_gen (A : List (ℕ × ℕ)) : ∀ (k f : ℕ) (x : ℕ → ℝ), f = k.factorial →
    (∀ i, i < A.length → ((((A.getD i (0, 0)).1 : ℕ) : ℝ) ≤ x i ∧ x i ≤ (((A.getD i (0, 0)).2 : ℕ) : ℝ))) →
    ∀ i, i < A.length →
      ((((cfUList A k f).getD i (0, 0)).1 : ℕ) : ℝ) ≤ x i / ((k + i).factorial : ℝ) ∧
        x i / ((k + i).factorial : ℝ) ≤ ((((cfUList A k f).getD i (0, 0)).2 : ℕ) : ℝ) := by
  induction A with
  | nil => intro k f x _ _ i hi; simp at hi
  | cons a as ih =>
    intro k f x hf hb i hi
    have hfpos : (0 : ℝ) < f := by rw [hf]; exact_mod_cast Nat.factorial_pos _
    have hfn : 0 < f := by exact_mod_cast hfpos
    have e : cfUList (a :: as) k f
        = (Nat.div a.1 f, cfCdiv a.2 f) :: cfUList as (Nat.succ k) (Nat.mul f (k + 1)) := rfl
    cases i with
    | zero =>
      have hx := hb 0 (by simp)
      simp only [List.getD_cons_zero] at hx
      have hden : ((k + 0).factorial : ℝ) = (f : ℝ) := by rw [hf, Nat.add_zero]
      rw [e, List.getD_cons_zero, hden]
      constructor
      · refine le_trans Nat.cast_div_le ?_
        exact div_le_div_of_nonneg_right hx.1 hfpos.le
      · exact le_trans (div_le_div_of_nonneg_right hx.2 hfpos.le) (cfu_cdiv_ge _ _ hfn)
    | succ i =>
      have hi' : i < as.length := by simpa using hi
      have hb' : ∀ j, j < as.length →
          ((((as.getD j (0, 0)).1 : ℕ) : ℝ) ≤ x (j + 1) ∧ x (j + 1) ≤ (((as.getD j (0, 0)).2 : ℕ) : ℝ)) := by
        intro j hj
        have := hb (j + 1) (by simp; omega)
        exact this
      have hf' : f * (k + 1) = (k + 1).factorial := by
        rw [hf, Nat.factorial_succ]
        ring
      have ih' := ih (k + 1) (f * (k + 1)) (fun j => x (j + 1)) hf' hb' i hi'
      rw [e, List.getD_cons_succ]
      have hidx : k + (i + 1) = (k + 1) + i := by omega
      rw [hidx]
      exact ih'

theorem cfUTab_length (K : ℕ) : (cfUTab cfWList K).length = K := by
  unfold cfUTab
  rw [cfu_list_len, cfAList_length]

theorem cfUTab_sound (K k : ℕ) (hK : K ≤ 201) (hk : k < K) :
    ((((cfUTab cfWList K).getD k (0, 0)).1 : ℕ) : ℝ) ≤ cfPp k / (k.factorial : ℝ) * 2 ^ 64 * cfsS ∧
      cfPp k / (k.factorial : ℝ) * 2 ^ 64 * cfsS ≤ ((((cfUTab cfWList K).getD k (0, 0)).2 : ℕ) : ℝ) := by
  have hlen : (cfAList cfWList K).length = K := cfAList_length K
  have hb : ∀ i, i < (cfAList cfWList K).length →
      ((((cfAList cfWList K).getD i (0, 0)).1 : ℕ) : ℝ) ≤ (fun i => cfPp i * 2 ^ 64 * cfsS) i ∧
        (fun i => cfPp i * 2 ^ 64 * cfsS) i ≤ ((((cfAList cfWList K).getD i (0, 0)).2 : ℕ) : ℝ) := by
    intro i hi
    rw [hlen] at hi
    exact cfAList_sound K i hK hi
  have key := cfu_gen (cfAList cfWList K) 0 1 (fun i => cfPp i * 2 ^ 64 * cfsS) (by simp) hb k
    (by rw [hlen]; exact hk)
  rw [Nat.zero_add] at key
  have e : cfPp k * 2 ^ 64 * cfsS / (k.factorial : ℝ) = cfPp k / (k.factorial : ℝ) * 2 ^ 64 * cfsS := by
    ring
  rw [e] at key
  unfold cfUTab
  exact key

end GwPaper.Cr
