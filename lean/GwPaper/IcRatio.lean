-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: soundness of the ratio series `icSerDn`, `icSerUp`

Package `IcRatio`. For a real sequence `T` with `T (i+1) = T i · num i / den i`
(`den i > 0`), a scale `s > 0` and a start `x/s ≤ T j` (resp. `T j ≤ x/s`), after `n` steps of
`icSerDn` (resp. `icSerUp`) the accumulated value is `≤ acc/s + Σ_{i<n} T (j+i)` (resp. `≥`) and the
current term `≤ T (j+n)` (resp. `≥`). The corollaries `ic_serDn_sum`, `ic_serUp_sum` are the case
`j = 0`, `acc = 0`.

## Proof plan
Induction on `n` generalizing `j x acc` (pattern: `GwQ5.loop_sound`, GwQ5/Sound.lean).
* `n = 0`: `icSerDn num den 0 j x acc = (acc, x)` by `rfl`; `Finset.sum_range_zero`, `add_zero`.
* step: `icSerDn num den (n+1) j x acc = icSerDn num den n (j+1) (x * num j / den j) (acc + x)` by `rfl`
  (state this as a lemma `ic_serDn_succ`, proved by `rfl`). New term: `⌊x num/den⌋/s ≤ (x/s) num/den ≤
  T j · num/den = T (j+1)` (`GwQ5.div_le_div'`, `div_le_div_of_nonneg_right`, `mul_le_mul_of_nonneg_right`);
  apply the induction hypothesis at `j+1`; re-index with `Finset.sum_range_succ'` and `add_assoc`,
  `(acc + x)/s = acc/s + x/s` (`Nat.cast_add`, `add_div`), then `linarith` with `x/s ≤ T j`.
* `icSerUp`: the same with `T j ≤ x/s` and `(x num/den)/s ≤ (⌊x num/den⌋ + 1)/s` (`GwQ5.le_div_succ`).
-/

open Real Finset

namespace GwPaper.Ik

/-- One step of `icSerDn`, unfolded (definitional). -/
theorem ic_serDn_succ (num den : ℕ → ℕ) (n j x acc : ℕ) :
    icSerDn num den (n + 1) j x acc = icSerDn num den n (j + 1) (x * num j / den j) (acc + x) :=
  rfl

/-- One step of `icSerUp`, unfolded (definitional). -/
theorem ic_serUp_succ (num den : ℕ → ℕ) (n j x acc : ℕ) :
    icSerUp num den (n + 1) j x acc = icSerUp num den n (j + 1) (x * num j / den j + 1) (acc + x) :=
  rfl

/-- Real inequality behind the lower step: `⌊x n / d⌋ / s ≤ t n / d` when `x / s ≤ t`. -/
theorem ic_floor_step_le (s x n d : ℕ) (hs : 0 < s) (hd : 0 < d) (t : ℝ) (h : (x : ℝ) / s ≤ t) :
    ((x * n / d : ℕ) : ℝ) / s ≤ t * (n : ℝ) / (d : ℝ) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : ((x * n / d : ℕ) : ℝ) ≤ ((x * n : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
  rw [Nat.cast_mul] at h1
  have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc ((x * n / d : ℕ) : ℝ) / s ≤ ((x : ℝ) * (n : ℝ) / (d : ℝ)) / s := by
        apply div_le_div_of_nonneg_right h1 hs'.le
    _ = ((x : ℝ) / s) * (n : ℝ) / (d : ℝ) := by ring
    _ ≤ t * (n : ℝ) / (d : ℝ) := by
        apply div_le_div_of_nonneg_right _ hd'.le
        exact mul_le_mul_of_nonneg_right h hn

/-- Real inequality behind the upper step: `x n / d ≤ ⌊x n / d⌋ + 1` (in ℝ). -/
theorem ic_ceil_step_le (x n d : ℕ) (hd : 0 < d) :
    (x : ℝ) * (n : ℝ) / (d : ℝ) ≤ ((x * n / d : ℕ) : ℝ) + 1 := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnat : x * n < d * (x * n / d) + d := by
    have h := Nat.div_add_mod (x * n) d
    have h2 := Nat.mod_lt (x * n) hd
    linarith
  have hr : ((x * n : ℕ) : ℝ) < (d : ℝ) * ((x * n / d : ℕ) : ℝ) + (d : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul] at hr
  rw [div_le_iff₀ hd']
  nlinarith [hr]

/-- Shift of the range sum: `Σ_{i<n+1} T (j+i) = Σ_{i<n} T (j+1+i) + T j`. -/
theorem ic_sum_shift (T : ℕ → ℝ) (j n : ℕ) :
    ∑ i ∈ range (n + 1), T (j + i) = ∑ i ∈ range n, T (j + 1 + i) + T j := by
  rw [Finset.sum_range_succ']
  simp only [add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

theorem ic_serDn_sound {s : ℕ} (hs : 0 < s) (num den : ℕ → ℕ) (hden : ∀ i, 0 < den i) (T : ℕ → ℝ)
    (hT : ∀ i, T (i + 1) = T i * (num i : ℝ) / (den i : ℝ)) :
    ∀ n j x acc : ℕ, (x : ℝ) / s ≤ T j →
      ((icSerDn num den n j x acc).1 : ℝ) / s ≤ (acc : ℝ) / s + ∑ i ∈ range n, T (j + i) ∧
        ((icSerDn num den n j x acc).2 : ℝ) / s ≤ T (j + n) := by
  intro n
  induction n with
  | zero =>
    intro j x acc hx
    show ((acc : ℕ) : ℝ) / s ≤ (acc : ℝ) / s + ∑ i ∈ range 0, T (j + i) ∧
      ((x : ℕ) : ℝ) / s ≤ T (j + 0)
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact ⟨le_rfl, hx⟩
  | succ n ih =>
    intro j x acc hx
    rw [ic_serDn_succ]
    have hl : ((x * num j / den j : ℕ) : ℝ) / s ≤ T (j + 1) := by
      rw [hT j]
      exact ic_floor_step_le s x (num j) (den j) hs (hden j) (T j) hx
    obtain ⟨h1, h2⟩ := ih (j + 1) (x * num j / den j) (acc + x) hl
    have hA : ((acc + x : ℕ) : ℝ) / s = (acc : ℝ) / s + (x : ℝ) / s := by
      push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [ic_sum_shift T j n]
      linarith [h1, hA, hx]
    · rw [show j + (n + 1) = j + 1 + n by omega]
      exact h2

theorem ic_serUp_sound {s : ℕ} (hs : 0 < s) (num den : ℕ → ℕ) (hden : ∀ i, 0 < den i) (T : ℕ → ℝ)
    (hT : ∀ i, T (i + 1) = T i * (num i : ℝ) / (den i : ℝ)) :
    ∀ n j x acc : ℕ, T j ≤ (x : ℝ) / s →
      (acc : ℝ) / s + ∑ i ∈ range n, T (j + i) ≤ ((icSerUp num den n j x acc).1 : ℝ) / s ∧
        T (j + n) ≤ ((icSerUp num den n j x acc).2 : ℝ) / s := by
  intro n
  induction n with
  | zero =>
    intro j x acc hx
    show (acc : ℝ) / s + ∑ i ∈ range 0, T (j + i) ≤ ((acc : ℕ) : ℝ) / s ∧
      T (j + 0) ≤ ((x : ℕ) : ℝ) / s
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact ⟨le_rfl, hx⟩
  | succ n ih =>
    intro j x acc hx
    rw [ic_serUp_succ]
    have hl : T (j + 1) ≤ ((x * num j / den j + 1 : ℕ) : ℝ) / s := by
      rw [hT j]
      have hs' : (0 : ℝ) < s := by exact_mod_cast hs
      have hnum : (0 : ℝ) ≤ (num j : ℝ) := by positivity
      have hd' : (0 : ℝ) < (den j : ℝ) := by exact_mod_cast hden j
      have hc := ic_ceil_step_le x (num j) (den j) (hden j)
      push_cast
      calc (T j) * (num j : ℝ) / (den j : ℝ)
          ≤ ((x : ℝ) / s) * (num j : ℝ) / (den j : ℝ) := by
            apply div_le_div_of_nonneg_right _ hd'.le
            exact mul_le_mul_of_nonneg_right hx hnum
        _ = ((x : ℝ) * (num j : ℝ) / (den j : ℝ)) / s := by ring
        _ ≤ (((x * num j / den j : ℕ) : ℝ) + 1) / s := by
            apply div_le_div_of_nonneg_right hc hs'.le
    obtain ⟨h1, h2⟩ := ih (j + 1) (x * num j / den j + 1) (acc + x) hl
    have hA : ((acc + x : ℕ) : ℝ) / s = (acc : ℝ) / s + (x : ℝ) / s := by
      push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [ic_sum_shift T j n]
      linarith [h1, hA, hx]
    · rw [show j + (n + 1) = j + 1 + n by omega]
      exact h2

theorem ic_serDn_sum {s : ℕ} (hs : 0 < s) (num den : ℕ → ℕ) (hden : ∀ i, 0 < den i) (T : ℕ → ℝ)
    (hT : ∀ i, T (i + 1) = T i * (num i : ℝ) / (den i : ℝ)) (n x : ℕ) (hx : (x : ℝ) / s ≤ T 0) :
    ((icSerDn num den n 0 x 0).1 : ℝ) / s ≤ ∑ i ∈ range n, T i ∧
      ((icSerDn num den n 0 x 0).2 : ℝ) / s ≤ T n := by
  obtain ⟨h1, h2⟩ := ic_serDn_sound hs num den hden T hT n 0 x 0 hx
  simp only [Nat.cast_zero, zero_div, zero_add] at h1 h2
  exact ⟨h1, h2⟩

theorem ic_serUp_sum {s : ℕ} (hs : 0 < s) (num den : ℕ → ℕ) (hden : ∀ i, 0 < den i) (T : ℕ → ℝ)
    (hT : ∀ i, T (i + 1) = T i * (num i : ℝ) / (den i : ℝ)) (n x : ℕ) (hx : T 0 ≤ (x : ℝ) / s) :
    ∑ i ∈ range n, T i ≤ ((icSerUp num den n 0 x 0).1 : ℝ) / s ∧
      T n ≤ ((icSerUp num den n 0 x 0).2 : ℝ) / s := by
  obtain ⟨h1, h2⟩ := ic_serUp_sound hs num den hden T hT n 0 x 0 hx
  simp only [Nat.cast_zero, zero_div, zero_add] at h1 h2
  exact ⟨h1, h2⟩

end GwPaper.Ik
