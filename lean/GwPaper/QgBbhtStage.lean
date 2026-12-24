-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgLemma2

/-!
# Stages of the BBHT schedule (package `QgBbhtStage`)

Statements (`N ≥ 1`, `θ = groverAngle t N`, `p j = sin²((2j+1)θ)`):
* `bbhtM N s ≥ 1` and `bbhtM N s ≤ (6/5)^s + 1`;
* every stage success probability lies in `[0, 1]` (any schedule with `M s ≥ 1`, any `p` with values in `[0,1]`);
* once `(6/5)^s ≥ √(N/t)` (and `1 ≤ t`, `4t ≤ 3N`), stage `s` succeeds with probability at least `1/4`.

Source: BBHT (1998), proof of Theorem 3 ("critical stage": `m ≥ m₀ = 1/sin 2θ`, then Lemma 2 gives `≥ 1/4`).

Proof plan.
1. `bbhtM` is `max 1 ⌈·⌉₊` (`le_max_left`); upper bound: `⌈x⌉₊ < x + 1` (`Nat.ceil_lt_add_one`, `x ≥ 0`),
   `min ≤ (6/5)^s`, and `1 ≤ (6/5)^s + 1`.
2. `stageP` bounds: average of numbers in `[0,1]` (`Finset.sum_nonneg`, `Finset.sum_le_card_nsmul`-style bound,
   `Finset.card_range`).
3. Critical stage: `M = bbhtM N s ≥ min((6/5)^s, √N) ≥ min(√(N/t), √N)` (`Nat.le_ceil`, `le_max_right`), and
   `m0_bound` gives `M sin(2θ) ≥ 1` in both cases; conclude by `lemma2_quarter`.
-/

namespace GwPaper.Qg

theorem bbhtM_pos (N s : ℕ) : 0 < bbhtM N s := by
  unfold bbhtM
  exact lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

theorem bbhtM_le (N s : ℕ) : (bbhtM N s : ℝ) ≤ (6 / 5 : ℝ) ^ s + 1 := by
  unfold bbhtM
  rw [Nat.cast_max]
  have h1 : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ s + 1 := by
    have : (0 : ℝ) ≤ (6 / 5 : ℝ) ^ s := by positivity
    linarith
  refine max_le (by simpa using h1) ?_
  have hx : (0 : ℝ) ≤ min ((6 / 5 : ℝ) ^ s) (Real.sqrt N) :=
    le_min (by positivity) (Real.sqrt_nonneg _)
  have := Nat.ceil_lt_add_one hx
  have h2 : min ((6 / 5 : ℝ) ^ s) (Real.sqrt N) ≤ (6 / 5 : ℝ) ^ s := min_le_left _ _
  linarith

theorem stageP_mem (M : ℕ → ℕ) (p : ℕ → ℝ) (hM : ∀ s, 0 < M s) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (s : ℕ) :
    0 ≤ stageP M p s ∧ stageP M p s ≤ 1 := by
  have hMpos : (0 : ℝ) < M s := by exact_mod_cast hM s
  unfold stageP
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hMpos.le) (Finset.sum_nonneg fun j _ => (hp j).1)
  · have hsum : ∑ j ∈ Finset.range (M s), p j ≤ M s := by
      calc ∑ j ∈ Finset.range (M s), p j ≤ ∑ _j ∈ Finset.range (M s), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => (hp j).2
        _ = M s := by simp
    calc (M s : ℝ)⁻¹ * ∑ j ∈ Finset.range (M s), p j ≤ (M s : ℝ)⁻¹ * M s :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
      _ = 1 := inv_mul_cancel₀ hMpos.ne'

theorem bbht_stage_good (N t s : ℕ) (ht : 1 ≤ t) (htN : 4 * t ≤ 3 * N)
    (hs : Real.sqrt ((N : ℝ) / t) ≤ (6 / 5 : ℝ) ^ s) :
    1 / 4 ≤ stageP (bbhtM N) (fun j => Real.sin ((2 * j + 1) * groverAngle t N) ^ 2) s := by
  obtain ⟨hpos, h1, h2⟩ := m0_bound t N ht htN
  have hM1 : (1 : ℝ) ≤ (bbhtM N s : ℝ) := by exact_mod_cast bbhtM_pos N s
  have hMc : min ((6 / 5 : ℝ) ^ s) (Real.sqrt N) ≤ (bbhtM N s : ℝ) := by
    have h := Nat.le_ceil (min ((6 / 5 : ℝ) ^ s) (Real.sqrt N))
    have h' : ⌈min ((6 / 5 : ℝ) ^ s) (Real.sqrt N)⌉₊ ≤ bbhtM N s := le_max_right _ _
    have h'' : ((⌈min ((6 / 5 : ℝ) ^ s) (Real.sqrt N)⌉₊ : ℕ) : ℝ) ≤ (bbhtM N s : ℝ) := by
      exact_mod_cast h'
    linarith
  have hmain : 1 ≤ (bbhtM N s : ℝ) * Real.sin (2 * groverAngle t N) := by
    rcases min_choice ((6 / 5 : ℝ) ^ s) (Real.sqrt N) with hc | hc
    · rw [hc] at hMc
      have : Real.sqrt ((N : ℝ) / t) ≤ (bbhtM N s : ℝ) := hs.trans hMc
      nlinarith
    · rw [hc] at hMc
      nlinarith
  have := lemma2_quarter (groverAngle t N) hpos (bbhtM N s) hmain
  unfold stageP
  simpa using this

end GwPaper.Qg
