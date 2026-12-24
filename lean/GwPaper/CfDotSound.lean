-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfSTabSound
import GwPaper.CfData

/-!
# CfDotSound: soundness of `A_k = cfDot` (the moments `P'_k`)

`A_k = (Σ_j ⌊W_j lo_{j+k+1}/(j+1)!⌋, Σ_j ⌈W_j hi_{j+k+1}/(j+1)!⌉)` with `W_j = cfWn j`, so
`A_k.1 ≤ P'_k 2^64 2^256 ≤ A_k.2` where `P'_k = cfPp k = Σ_{j<100} ŵ_j/(j+1)! S_{j+k+1}`, `ŵ_j = W_j/2^64`.

## Plan
* generic lemma for `cfDot`: induction on the list `W` generalizing `S j f`, with hypothesis `f = (j+1)!` and
  entry bounds of `S`; result: `cfDot W S j f` brackets `Σ_{i < min(|W|,|S|)} W_i/(j+i+1)! · s_i` (`s_i` the real
  value bracketed by `S_i`). Floor/ceil: `Nat.cast_div_le`, `cfCdiv_ge` (state and prove locally or in a shared
  private lemma: `(a : ℝ) / b ≤ cfCdiv a b` for `b > 0`).
* `cfWList = (List.range 100).map cfWn`: `List.getD_map`, `List.length_range`; `cfSTab.drop (k+1)` entries are
  `cfSTab` entries `k+1+i` (`List.getD_drop`), lengths `601 - (k+1) ≥ 100` for `k ≤ 200` (so the min is 100).
* `cfAList W K = (List.range K).map …`: `List.getD_map`, `List.getD_range` style lemmas (`List.getElem_range`).
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private theorem cfdt_cdiv_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((cfCdiv a b : ℕ) : ℝ) := by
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

private theorem cfdt_dot (W : List ℕ) : ∀ (S : List (ℕ × ℕ)) (s : ℕ → ℝ) (j f : ℕ),
    (f : ℝ) = ((j + 1).factorial : ℝ) → W.length ≤ S.length →
    (∀ i, i < W.length → (((S.getD i (0, 0)).1 : ℕ) : ℝ) ≤ s i ∧ s i ≤ (((S.getD i (0, 0)).2 : ℕ) : ℝ)) →
    ((cfDot W S j f).1 : ℝ) ≤ ∑ i ∈ Finset.range W.length,
        (W.getD i 0 : ℝ) / (((j + i + 1).factorial : ℕ) : ℝ) * s i ∧
      ∑ i ∈ Finset.range W.length, (W.getD i 0 : ℝ) / (((j + i + 1).factorial : ℕ) : ℝ) * s i
        ≤ ((cfDot W S j f).2 : ℝ) := by
  induction W with
  | nil =>
    intro S s j f _ _ _
    simp [cfDot]
  | cons w ws ih =>
    intro S s j f hf hl hb
    cases S with
    | nil => simp at hl
    | cons t ts =>
      have hl' : ws.length ≤ ts.length := by simpa using hl
      have hf' : ((f * (j + 2) : ℕ) : ℝ) = (((j + 1) + 1).factorial : ℝ) := by
        have h2 : ((j + 1) + 1).factorial = (j + 1 + 1) * (j + 1).factorial := Nat.factorial_succ (j + 1)
        rw [h2, Nat.cast_mul, Nat.cast_mul, hf]
        push_cast
        ring
      have key := ih ts (fun i => s (i + 1)) (j + 1) (f * (j + 2)) hf' hl'
        (by
          intro i hi
          have := hb (i + 1) (by simpa using Nat.succ_lt_succ hi)
          simpa using this)
      have h0 := hb 0 (by simp)
      have hfpos : (0 : ℝ) < f := by rw [hf]; exact_mod_cast Nat.factorial_pos _
      have hfn : 0 < f := by exact_mod_cast hfpos
      have hsum : ∑ i ∈ Finset.range (ws.length + 1),
            ((w :: ws).getD i 0 : ℝ) / (((j + i + 1).factorial : ℕ) : ℝ) * s i
          = (w : ℝ) / (f : ℝ) * s 0 + ∑ i ∈ Finset.range ws.length,
            (ws.getD i 0 : ℝ) / ((((j + 1) + i + 1).factorial : ℕ) : ℝ) * s (i + 1) := by
        rw [Finset.sum_range_succ']
        have e : ∑ i ∈ Finset.range ws.length,
            (((w :: ws).getD (i + 1) 0 : ℕ) : ℝ) / (((j + (i + 1) + 1).factorial : ℕ) : ℝ) * s (i + 1)
            = ∑ i ∈ Finset.range ws.length,
            (ws.getD i 0 : ℝ) / ((((j + 1) + i + 1).factorial : ℕ) : ℝ) * s (i + 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [show j + (i + 1) + 1 = j + 1 + i + 1 by omega, List.getD_cons_succ]
        have e0 : (((w :: ws).getD 0 0 : ℕ) : ℝ) / (((j + 0 + 1).factorial : ℕ) : ℝ) * s 0
            = (w : ℝ) / (f : ℝ) * s 0 := by
          rw [List.getD_cons_zero, Nat.add_zero, hf]
        rw [e, e0, add_comm]
      have hcd : (cfDot (w :: ws) (t :: ts) j f) =
          (Nat.add (Nat.div (Nat.mul w t.1) f) (cfDot ws ts (Nat.succ j) (Nat.mul f (j + 2))).1,
           Nat.add (cfCdiv (Nat.mul w t.2) f) (cfDot ws ts (Nat.succ j) (Nat.mul f (j + 2))).2) := rfl
      rw [List.length_cons, hsum, hcd]
      obtain ⟨k1, k2⟩ := key
      obtain ⟨h1, h2⟩ : (((t :: ts).getD 0 (0, 0)).1 : ℝ) ≤ s 0 ∧ s 0 ≤ (((t :: ts).getD 0 (0, 0)).2 : ℝ) := h0
      simp only [List.getD_cons_zero] at h1 h2
      have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
      constructor
      · show ((Nat.add (Nat.div (Nat.mul w t.1) f) _ : ℕ) : ℝ) ≤ _
        simp only [Nat.add_eq, Nat.mul_eq]
        push_cast
        apply add_le_add
        · refine le_trans Nat.cast_div_le ?_
          push_cast
          have : (w : ℝ) / f * s 0 = (w : ℝ) * s 0 / f := by ring
          rw [this]
          apply div_le_div_of_nonneg_right _ hfpos.le
          exact mul_le_mul_of_nonneg_left h1 hw
        · exact k1
      · show _ ≤ ((Nat.add (cfCdiv (Nat.mul w t.2) f) _ : ℕ) : ℝ)
        simp only [Nat.add_eq, Nat.mul_eq]
        push_cast
        apply add_le_add
        · refine le_trans ?_ (cfdt_cdiv_ge _ _ hfn)
          push_cast
          have : (w : ℝ) / f * s 0 = (w : ℝ) * s 0 / f := by ring
          rw [this]
          apply div_le_div_of_nonneg_right _ hfpos.le
          exact mul_le_mul_of_nonneg_left h2 hw
        · exact k2

theorem cfAList_length (K : ℕ) : (cfAList cfWList K).length = K := by
  simp [cfAList]

private theorem cfdt_wlen : cfWList.length = 100 := by
  simp [cfWList, cfJ]

theorem cfAList_sound (K k : ℕ) (hK : K ≤ 201) (hk : k < K) :
    ((((cfAList cfWList K).getD k (0, 0)).1 : ℕ) : ℝ) ≤ cfPp k * 2 ^ 64 * cfsS ∧
      cfPp k * 2 ^ 64 * cfsS ≤ ((((cfAList cfWList K).getD k (0, 0)).2 : ℕ) : ℝ) := by
  have hget : (cfAList cfWList K).getD k (0, 0) = cfDot cfWList (cfSTab.drop (k + 1)) 0 1 := by
    unfold cfAList
    rw [List.getD_eq_getElem?_getD]
    simp [hk]
  rw [hget]
  have hlen : cfWList.length ≤ (cfSTab.drop (k + 1)).length := by
    rw [List.length_drop, cfSTab_length, cfdt_wlen]
    unfold cfTop
    omega
  have key := cfdt_dot cfWList (cfSTab.drop (k + 1)) (fun i => cfSx (k + 1 + i) * cfsS) 0 1
    (by simp) hlen (by
      intro i hi
      rw [cfdt_wlen] at hi
      have := cfSTab_sound (k + 1 + i) (by unfold cfTop; omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [List.getD_eq_getElem?_getD] at this
      exact this)
  have hsum : ∑ i ∈ Finset.range cfWList.length,
        (cfWList.getD i 0 : ℝ) / (((0 + i + 1).factorial : ℕ) : ℝ) * (cfSx (k + 1 + i) * cfsS)
      = cfPp k * 2 ^ 64 * cfsS := by
    rw [cfdt_wlen]
    unfold cfPp
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < 100 := Finset.mem_range.mp hi
    have hw : (cfWList.getD i 0) = cfWn i := by
      unfold cfWList
      rw [List.getD_eq_getElem?_getD]
      simp [cfJ, hi']
    rw [hw]
    unfold cfWhat
    have e1 : k + 1 + i = i + k + 1 := by omega
    have e2 : 0 + i + 1 = i + 1 := by omega
    rw [e1, e2]
    have : (2 : ℝ) ^ 64 ≠ 0 := by positivity
    field_simp
  rw [hsum] at key
  exact key

end GwPaper.Cr
