-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfSTabSound
import GwPaper.CfData

/-!
# CfE2Sound: soundness of the second-moment sum `cfE2`

`cfE2 W W 0 1 = Σ_j Σ_k ⌈W_j W_k hi_{j+k+1} / ((j+1)! (k+1)!)⌉ ≥ cfE2R · 2^128 · 2^256`.

## Plan
Two nested generic induction lemmas: `cfDotHi c g W S k f` with `f = (k+1)!` is `≥ Σ_{i} c W_i s_i / (g (k+i+1)!)`
for real `s_i ≤ hi_i` (ceil: `cfCdiv_ge`); `cfE2 W Wrest j g` (outer list `Wrest = W.drop j`, `g = (j+1)!`) is the
sum over `j' ≥ j`; with `cfSTab.drop (j+1)` entries `(List.getD_drop)` and `cfSTab_sound` (indices `j+k+1 ≤ 199 ≤ 600`).
`cfWhat j = cfWn j / 2^64` and `cfWList.getD j 0 = cfWn j`. Finally `Finset.sum_range` reindexing
(`Finset.sum_range_succ'`) to match `cfE2R`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private theorem cfe2_cdiv_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((cfCdiv a b : ℕ) : ℝ) := by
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

private theorem cfe2_dotHi (c g : ℕ) (hg : 0 < g) (W : List ℕ) :
    ∀ (S : List (ℕ × ℕ)) (s : ℕ → ℝ) (k f : ℕ),
    (f : ℝ) = ((k + 1).factorial : ℝ) → W.length ≤ S.length →
    (∀ i, i < W.length → s i ≤ (((S.getD i (0, 0)).2 : ℕ) : ℝ)) →
    ∑ i ∈ Finset.range W.length,
        (c : ℝ) * (W.getD i 0 : ℝ) / ((g : ℝ) * (((k + i + 1).factorial : ℕ) : ℝ)) * s i
      ≤ ((cfDotHi c g W S k f : ℕ) : ℝ) := by
  induction W with
  | nil =>
    intro S s k f _ _ _
    simp [cfDotHi]
  | cons w ws ih =>
    intro S s k f hf hl hb
    cases S with
    | nil => simp at hl
    | cons t ts =>
      have hl' : ws.length ≤ ts.length := by simpa using hl
      have hf' : ((f * (k + 2) : ℕ) : ℝ) = (((k + 1) + 1).factorial : ℝ) := by
        have h2 : ((k + 1) + 1).factorial = (k + 1 + 1) * (k + 1).factorial := Nat.factorial_succ (k + 1)
        rw [h2, Nat.cast_mul, Nat.cast_mul, hf]
        push_cast
        ring
      have key := ih ts (fun i => s (i + 1)) (k + 1) (f * (k + 2)) hf' hl'
        (by
          intro i hi
          have := hb (i + 1) (by simpa using Nat.succ_lt_succ hi)
          simpa using this)
      have h0 := hb 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      have hfpos : (0 : ℝ) < f := by rw [hf]; exact_mod_cast Nat.factorial_pos _
      have hfn : 0 < f := by exact_mod_cast hfpos
      have hgf : 0 < g * f := Nat.mul_pos hg hfn
      have hgfpos : (0 : ℝ) < (g : ℝ) * f := by exact_mod_cast hgf
      have hsum : ∑ i ∈ Finset.range (ws.length + 1),
            (c : ℝ) * ((w :: ws).getD i 0 : ℝ) / ((g : ℝ) * (((k + i + 1).factorial : ℕ) : ℝ)) * s i
          = (c : ℝ) * (w : ℝ) / ((g : ℝ) * (f : ℝ)) * s 0 + ∑ i ∈ Finset.range ws.length,
            (c : ℝ) * (ws.getD i 0 : ℝ) / ((g : ℝ) * ((((k + 1) + i + 1).factorial : ℕ) : ℝ)) * s (i + 1) := by
        rw [Finset.sum_range_succ']
        have e : ∑ i ∈ Finset.range ws.length,
            (c : ℝ) * (((w :: ws).getD (i + 1) 0 : ℕ) : ℝ) / ((g : ℝ) * (((k + (i + 1) + 1).factorial : ℕ) : ℝ)) * s (i + 1)
            = ∑ i ∈ Finset.range ws.length,
            (c : ℝ) * (ws.getD i 0 : ℝ) / ((g : ℝ) * ((((k + 1) + i + 1).factorial : ℕ) : ℝ)) * s (i + 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [show k + (i + 1) + 1 = k + 1 + i + 1 by omega, List.getD_cons_succ]
        have e0 : (c : ℝ) * (((w :: ws).getD 0 0 : ℕ) : ℝ) / ((g : ℝ) * (((k + 0 + 1).factorial : ℕ) : ℝ)) * s 0
            = (c : ℝ) * (w : ℝ) / ((g : ℝ) * (f : ℝ)) * s 0 := by
          rw [List.getD_cons_zero, Nat.add_zero, hf]
        rw [e, e0, add_comm]
      have hcd : cfDotHi c g (w :: ws) (t :: ts) k f =
          Nat.add (cfCdiv (Nat.mul (Nat.mul c w) t.2) (Nat.mul g f))
            (cfDotHi c g ws ts (Nat.succ k) (Nat.mul f (k + 2))) := rfl
      rw [List.length_cons, hsum, hcd]
      simp only [Nat.add_eq, Nat.mul_eq]
      push_cast
      apply add_le_add
      · refine le_trans ?_ (cfe2_cdiv_ge _ _ hgf)
        push_cast
        have hcw : (0 : ℝ) ≤ (c : ℝ) * w := by positivity
        have : (c : ℝ) * w / (g * f) * s 0 = (c : ℝ) * w * s 0 / (g * f) := by ring
        rw [this]
        apply div_le_div_of_nonneg_right _ hgfpos.le
        exact mul_le_mul_of_nonneg_left h0 hcw
      · exact key

private theorem cfe2_outer (W : List ℕ) (hW : W.length ≤ 100) :
    ∀ (Wr : List ℕ) (j g : ℕ), (g : ℝ) = ((j + 1).factorial : ℝ) → j + Wr.length ≤ 100 →
    ∑ i ∈ Finset.range Wr.length, ∑ k ∈ Finset.range W.length,
        (Wr.getD i 0 : ℝ) * (W.getD k 0 : ℝ) /
          ((((j + i + 1).factorial : ℕ) : ℝ) * (((k + 1).factorial : ℕ) : ℝ)) * (cfSx (j + i + 1 + k) * cfsS)
      ≤ ((cfE2 W Wr j g : ℕ) : ℝ) := by
  intro Wr
  induction Wr with
  | nil =>
    intro j g _ _
    simp [cfE2]
  | cons w ws ih =>
    intro j g hg hj
    have hgpos : 0 < g := by
      have : (0 : ℝ) < g := by rw [hg]; exact_mod_cast Nat.factorial_pos _
      exact_mod_cast this
    have hj' : j + 1 + ws.length ≤ 100 := by simp at hj; omega
    have key := ih (j + 1) (g * (j + 2)) (by
        have h2 : ((j + 1) + 1).factorial = (j + 1 + 1) * (j + 1).factorial := Nat.factorial_succ (j + 1)
        rw [h2, Nat.cast_mul, Nat.cast_mul, hg]
        push_cast
        ring) hj'
    have hlen : W.length ≤ (cfSTab.drop (j + 1)).length := by
      rw [List.length_drop, cfSTab_length]
      unfold cfTop
      simp at hj
      omega
    have hd := cfe2_dotHi w g hgpos W (cfSTab.drop (j + 1)) (fun i => cfSx (j + 1 + i) * cfsS) 0 1
      (by simp) hlen (by
        intro i hi
        have hi' : i < 100 := lt_of_lt_of_le hi hW
        have := (cfSTab_sound (j + 1 + i) (by unfold cfTop; simp at hj; omega)).2
        rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [List.getD_eq_getElem?_getD] at this
        rw [show j + 1 + i = j + 1 + i from rfl] at this
        exact this)
    have hsum : ∑ i ∈ Finset.range (ws.length + 1), ∑ k ∈ Finset.range W.length,
        (((w :: ws).getD i 0 : ℕ) : ℝ) * (W.getD k 0 : ℝ) /
          ((((j + i + 1).factorial : ℕ) : ℝ) * (((k + 1).factorial : ℕ) : ℝ)) * (cfSx (j + i + 1 + k) * cfsS)
        = ∑ k ∈ Finset.range W.length,
        (w : ℝ) * (W.getD k 0 : ℝ) / ((g : ℝ) * (((0 + k + 1).factorial : ℕ) : ℝ)) * (cfSx (j + 1 + k) * cfsS)
        + ∑ i ∈ Finset.range ws.length, ∑ k ∈ Finset.range W.length,
        (ws.getD i 0 : ℝ) * (W.getD k 0 : ℝ) /
          ((((j + 1 + i + 1).factorial : ℕ) : ℝ) * (((k + 1).factorial : ℕ) : ℝ)) * (cfSx (j + 1 + i + 1 + k) * cfsS) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        simp only [List.getD_cons_zero, Nat.add_zero, Nat.zero_add, hg]
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [List.getD_cons_succ, show j + (i + 1) + 1 = j + 1 + i + 1 by omega]
    have hcd : cfE2 W (w :: ws) j g =
        Nat.add (cfDotHi w g W (cfSTab.drop (j + 1)) 0 1) (cfE2 W ws (Nat.succ j) (Nat.mul g (j + 2))) := rfl
    rw [List.length_cons, hsum, hcd]
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    exact add_le_add hd key

private theorem cfe2_wlen : cfWList.length = 100 := by
  simp [cfWList, cfJ]

private theorem cfe2_getD (i : ℕ) (hi : i < 100) : (cfWList.getD i 0 : ℕ) = cfWn i := by
  simp [cfWList, cfJ, hi]

theorem cfE2_sound : cfE2R * 2 ^ 128 * cfsS ≤ (cfE2 cfWList cfWList 0 1 : ℝ) := by
  have key := cfe2_outer cfWList (by rw [cfe2_wlen]) cfWList 0 1 (by simp) (by rw [cfe2_wlen])
  refine le_trans (le_of_eq ?_) key
  rw [cfe2_wlen]
  unfold cfE2R
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_range.mp hk
  have e1 : cfWhat j = (cfWn j : ℝ) / 2 ^ 64 := rfl
  rw [cfe2_getD j hj', cfe2_getD k hk', cfWhat, cfWhat]
  rw [show 0 + j + 1 + k = j + k + 1 by omega, show 0 + j + 1 = j + 1 by omega]
  field_simp

end GwPaper.Cr
