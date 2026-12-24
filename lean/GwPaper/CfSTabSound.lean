-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfGamma

/-!
# CfSTabSound: soundness of the `S` table

`cfSTab` (indices `0..600`): `lo_n ≤ S_n · 2^256 ≤ hi_n`.

## Plan
Invariant for `cfSDown` (induction on the fuel `k`, generalizing `m l`): if `1 ≤ m`… precisely: if `k ≤ m`, `l ≠ []`
and every entry `i < l.length` of `l` bounds `S_{m+i}` (`lo ≤ S_{m+i} 2^256 ≤ hi`), then every entry of
`cfSDown k m l` bounds `S_{m-k+i}` and its length is `l.length + k`. Step: `cfSDown (k+1) m l = cfSDown k (m-1)
((⌊(65^m 2^256 + lo)/m⌋, ⌈(65^m 2^256 + hi)/m⌉) :: l)` by `rfl`; the new head bounds `S_{m-1}` by `cfSx_rec (m-1)`
(`(m-1)+1 = m`, needs `1 ≤ m`), `Nat.cast_div_le` for the floor and `cfCdiv_ge : a / b ≤ cfCdiv a b` (as reals,
`b > 0`; prove from `Nat.lt_div_mul_add` / `Nat.div_add_mod`). Top entry: `cfSx_top 600` and the same floor / ceil
lemmas (`3^65` as `Nat.pow 3 65`). Length: `cfSTab.length = 601`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private theorem cfst_cdiv_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((cfCdiv a b : ℕ) : ℝ) := by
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

private def cfstB (n : ℕ) (p : ℕ × ℕ) : Prop :=
  ((p.1 : ℕ) : ℝ) ≤ cfSx n * cfsS ∧ cfSx n * cfsS ≤ ((p.2 : ℕ) : ℝ)

private def cfstNew (m : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (((65 ^ m * cfsS) + p.1) / m, cfCdiv ((65 ^ m * cfsS) + p.2) m)

private theorem cfstSDown_succ (k m : ℕ) (l : List (ℕ × ℕ)) :
    cfSDown (k + 1) m l = cfSDown k (m - 1) (cfstNew m (l.headD (0, 0)) :: l) := rfl

private theorem cfstSDown_length (k : ℕ) : ∀ (m : ℕ) (l : List (ℕ × ℕ)),
    (cfSDown k m l).length = l.length + k := by
  induction k with
  | zero => intro m l; rfl
  | succ k ih =>
    intro m l
    rw [cfstSDown_succ, ih]
    simp only [List.length_cons]
    omega

private theorem cfst_new (m : ℕ) (hm : 1 ≤ m) (p : ℕ × ℕ) (hp : cfstB m p) :
    cfstB (m - 1) (cfstNew m p) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hrec := cfSx_rec (m - 1)
  have hc : (((m - 1 : ℕ) : ℝ)) + 1 = m := by
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by push_cast [Nat.cast_sub hm]; ring
    rw [this]; ring
  rw [hc, Nat.sub_add_cancel hm] at hrec
  have e : cfSx (m - 1) * (cfsS : ℝ) = ((65 : ℝ) ^ m * cfsS + cfSx m * cfsS) / m := by
    rw [hrec]; ring
  obtain ⟨h1, h2⟩ := hp
  unfold cfstB cfstNew
  constructor
  · refine le_trans (Nat.cast_div_le) ?_
    rw [e]
    apply div_le_div_of_nonneg_right _ hm'.le
    push_cast
    linarith
  · refine le_trans ?_ (cfst_cdiv_ge _ _ hm)
    rw [e]
    apply div_le_div_of_nonneg_right _ hm'.le
    push_cast
    linarith

private theorem cfstSDown_sound (k : ℕ) : ∀ (m : ℕ) (l : List (ℕ × ℕ)), k ≤ m → 0 < l.length →
    (∀ i, i < l.length → cfstB (m + i) (l.getD i (0, 0))) →
    ∀ i, i < l.length + k → cfstB (m - k + i) ((cfSDown k m l).getD i (0, 0)) := by
  induction k with
  | zero =>
    intro m l _ _ h i hi
    have := h i (by simpa using hi)
    show cfstB (m - 0 + i) (l.getD i (0, 0))
    simpa using this
  | succ k ih =>
    intro m l hk hl h i hi
    have hm : 1 ≤ m := by omega
    have h0 := h 0 hl
    have hhead : l.headD (0, 0) = l.getD 0 (0, 0) := by
      cases l with
      | nil => simp at hl
      | cons a t => rfl
    have hnew := cfst_new m hm _ (by simpa using h0)
    rw [cfstSDown_succ, hhead]
    have key := ih (m - 1) (cfstNew m (l.getD 0 (0, 0)) :: l) (by omega) (Nat.succ_pos _)
      (by
        intro j hj
        rcases j with _ | j
        · simpa using hnew
        · have hj' : j < l.length := by simp only [List.length_cons] at hj; omega
          have := h j hj'
          have e : m - 1 + (j + 1) = m + j := by omega
          simpa [e] using this) i (by simp only [List.length_cons]; omega)
    have e2 : m - 1 - k = m - (k + 1) := by omega
    rwa [e2] at key

private theorem cfst_top (N : ℕ) :
    cfstB N (Nat.div (Nat.mul (Nat.pow 65 (N + 1)) cfsS) (N + 1),
      cfCdiv (Nat.mul (Nat.mul (Nat.pow 3 65) (Nat.pow 65 (N + 1))) cfsS) (N + 1)) := by
  obtain ⟨h1, h2⟩ := cfSx_top N
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs : (0 : ℝ) ≤ (cfsS : ℝ) := Nat.cast_nonneg _
  unfold cfstB
  constructor
  · refine le_trans (Nat.cast_div_le) ?_
    have := mul_le_mul_of_nonneg_right h1 hs
    refine le_trans (le_of_eq ?_) this
    have e : Nat.mul (Nat.pow 65 (N + 1)) cfsS = 65 ^ (N + 1) * cfsS := rfl
    rw [e]
    push_cast
    ring
  · have hc := cfst_cdiv_ge (Nat.mul (Nat.mul (Nat.pow 3 65) (Nat.pow 65 (N + 1))) cfsS) (N + 1) (Nat.succ_pos _)
    refine le_trans ?_ hc
    have := mul_le_mul_of_nonneg_right h2 hs
    refine le_trans this (le_of_eq ?_)
    have e : Nat.mul (Nat.mul (Nat.pow 3 65) (Nat.pow 65 (N + 1))) cfsS = 3 ^ 65 * 65 ^ (N + 1) * cfsS := rfl
    rw [e]
    push_cast
    ring

theorem cfSTab_length : cfSTab.length = cfTop + 1 := by
  unfold cfSTab
  rw [cfstSDown_length]
  simp only [List.length_cons, List.length_nil]
  omega

theorem cfSTab_sound (n : ℕ) (hn : n ≤ cfTop) :
    (((cfSTab.getD n (0, 0)).1 : ℕ) : ℝ) ≤ cfSx n * cfsS ∧ cfSx n * cfsS ≤ (((cfSTab.getD n (0, 0)).2 : ℕ) : ℝ) := by
  have key := cfstSDown_sound cfTop cfTop
    [(Nat.div (Nat.mul (Nat.pow 65 (cfTop + 1)) cfsS) (cfTop + 1),
      cfCdiv (Nat.mul (Nat.mul (Nat.pow 3 65) (Nat.pow 65 (cfTop + 1))) cfsS) (cfTop + 1))]
    le_rfl (Nat.succ_pos _) (by
      intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      simpa using cfst_top cfTop) n (by simp only [List.length_cons, List.length_nil]; omega)
  have e : cfTop - cfTop = 0 := Nat.sub_self _
  rw [e, Nat.zero_add] at key
  exact key

end GwPaper.Cr
