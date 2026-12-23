-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuGrid`: covering property and size of the parameter grid

Source: THEOREM.md sect. 8 ("O(T³) tiles ... O(T²) fine pairs per tile"; here one flat grid of `O(T⁶)` points).

Statements.
* `yu_grid_near`: every `lam` in the box `[lo, hi]` has a grid point within `yuStep T k` in coordinate `k`.
* `yu_kbox_ge_one`: `1 ≤ yuKbox lo hi` for `lo ≤ hi`.
* `yu_grid_card`: the grid has at most `yuKbox lo hi * T^6` points for `lo ≤ hi`, `T ≥ 1`.

Proof plan.
* `yu_grid_near`: coordinates `kₘ = ⌊(lamₘ - loₘ)/hₘ⌋₊` with `hₘ = yuStep T m > 0` (`div_pos`, `pow_pos`). Bound
  `kₘ < yuCount (hiₘ - loₘ) hₘ = ⌊(hiₘ - loₘ)/hₘ⌋₊ + 1` from `Nat.floor_le_floor` (`div_le_div_of_nonneg_right`,
  `lamₘ ≤ hiₘ` from `hlam.2` via `Prod.le_def`) and `Nat.lt_succ_of_le`. Difference
  `lamₘ - (loₘ + kₘ hₘ) ∈ [0, hₘ)`: `Nat.floor_le` (`0 ≤ (lamₘ - loₘ)/hₘ` from `hlam.1`) and `Nat.lt_floor_add_one`,
  multiplied by `hₘ` (`le_div_iff₀`, `div_lt_iff₀`); then `abs_of_nonneg`, `le_of_lt`. Unfold `yuPoint`,
  `Prod.fst_sub`, `Prod.snd_sub`. Build `k` as `(⟨k₁, _⟩, ⟨k₂, _⟩, ⟨k₃, _⟩)`.
* `yu_kbox_ge_one`: each factor `≥ 1` (`Prod.le_def`: `loₘ ≤ hiₘ`); `one_le_mul_of_one_le_of_one_le`.
* `yu_grid_card`: `Fintype.card_prod`, `Fintype.card_fin`, `Nat.cast_mul`; per axis
  `(yuCount w (1/(6T^m)) : ℝ) = ⌊6 T^m w⌋₊ + 1 ≤ 6 T^m w + 1 ≤ (6w + 1) T^m` (`Nat.floor_le`, `one_le_pow₀`,
  `w ≥ 0`, `nlinarith`); multiply the three bounds (`mul_le_mul`, nonnegativity) and `T¹ T² T³ = T⁶` (`ring`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The grid spacing `yuStep T k` is positive for `T > 0`. -/
private lemma yu_step_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < yuStep T k :=
  div_pos one_pos (mul_pos (by norm_num) (pow_pos hT k))

/-- One axis of the grid: every point `lam` of `[lo, hi]` has a grid point of the axis
`lo + k h` (`k < yuCount (hi - lo) h`) within distance `h`. -/
private lemma yu_axis_near {lo hi lam h : ℝ} (hh : 0 < h) (hl : lo ≤ lam) (hu : lam ≤ hi) :
    ∃ k : Fin (yuCount (hi - lo) h), |lam - (lo + ((k : ℕ) : ℝ) * h)| ≤ h := by
  have hq0 : 0 ≤ (lam - lo) / h := div_nonneg (sub_nonneg.2 hl) hh.le
  have hqu : (lam - lo) / h ≤ (hi - lo) / h := div_le_div_of_nonneg_right (by linarith) hh.le
  have hqh : (lam - lo) / h * h = lam - lo := div_mul_cancel₀ _ hh.ne'
  have hk : ⌊(lam - lo) / h⌋₊ < yuCount (hi - lo) h := by
    unfold yuCount
    have := Nat.floor_le_floor hqu
    omega
  refine ⟨⟨⌊(lam - lo) / h⌋₊, hk⟩, ?_⟩
  show |lam - (lo + ((⌊(lam - lo) / h⌋₊ : ℕ) : ℝ) * h)| ≤ h
  have hfl1 : ((⌊(lam - lo) / h⌋₊ : ℕ) : ℝ) ≤ (lam - lo) / h := Nat.floor_le hq0
  have hfl2 : (lam - lo) / h < ((⌊(lam - lo) / h⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hfl1) hh.le]
  · nlinarith [mul_le_mul_of_nonneg_right (show (lam - lo) / h - ((⌊(lam - lo) / h⌋₊ : ℕ) : ℝ) ≤ 1 by linarith) hh.le]

/-- Upper bound on the number of points of one axis: `yuCount w (yuStep T k) ≤ (6 w + 1) T^k` for `w ≥ 0`, `T ≥ 1`. -/
private lemma yu_count_le {w T : ℝ} (hw : 0 ≤ w) (hT : 1 ≤ T) (k : ℕ) :
    ((yuCount w (yuStep T k) : ℕ) : ℝ) ≤ (6 * w + 1) * T ^ k := by
  have hT0 : 0 < T := by linarith
  have hTk : 1 ≤ T ^ k := one_le_pow₀ hT
  have hne : T ^ k ≠ 0 := (pow_pos hT0 k).ne'
  have key : w / yuStep T k = 6 * T ^ k * w := by
    unfold yuStep
    field_simp
  have hfl : ((⌊w / yuStep T k⌋₊ : ℕ) : ℝ) ≤ w / yuStep T k :=
    Nat.floor_le (div_nonneg hw (yu_step_pos hT0 k).le)
  unfold yuCount
  push_cast
  rw [key] at hfl ⊢
  nlinarith

theorem yu_grid_near (lo hi : ℝ × ℝ × ℝ) {T : ℝ} (hT : 0 < T) (lam : ℝ × ℝ × ℝ)
    (hlam : lam ∈ Set.Icc lo hi) :
    ∃ k : yuIdx lo hi T, |(lam - yuPoint lo hi T k).1| ≤ yuStep T 1 ∧
      |(lam - yuPoint lo hi T k).2.1| ≤ yuStep T 2 ∧ |(lam - yuPoint lo hi T k).2.2| ≤ yuStep T 3 := by
  obtain ⟨hl1, hl23⟩ := Prod.le_def.1 hlam.1
  obtain ⟨hl2, hl3⟩ := Prod.le_def.1 hl23
  obtain ⟨hu1, hu23⟩ := Prod.le_def.1 hlam.2
  obtain ⟨hu2, hu3⟩ := Prod.le_def.1 hu23
  obtain ⟨k1, hk1⟩ := yu_axis_near (yu_step_pos hT 1) hl1 hu1
  obtain ⟨k2, hk2⟩ := yu_axis_near (yu_step_pos hT 2) hl2 hu2
  obtain ⟨k3, hk3⟩ := yu_axis_near (yu_step_pos hT 3) hl3 hu3
  refine ⟨(k1, k2, k3), ?_, ?_, ?_⟩
  · simp only [yuPoint, Prod.fst_sub]
    exact hk1
  · simp only [yuPoint, Prod.fst_sub, Prod.snd_sub]
    exact hk2
  · simp only [yuPoint, Prod.snd_sub]
    exact hk3

theorem yu_kbox_ge_one (lo hi : ℝ × ℝ × ℝ) (hlh : lo ≤ hi) : 1 ≤ yuKbox lo hi := by
  obtain ⟨ha, hb23⟩ := Prod.le_def.1 hlh
  obtain ⟨hb, hc⟩ := Prod.le_def.1 hb23
  unfold yuKbox
  have h1 : (1 : ℝ) ≤ 6 * (hi.1 - lo.1) + 1 := by linarith
  have h2 : (1 : ℝ) ≤ 6 * (hi.2.1 - lo.2.1) + 1 := by linarith
  have h3 : (1 : ℝ) ≤ 6 * (hi.2.2 - lo.2.2) + 1 := by linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

theorem yu_grid_card (lo hi : ℝ × ℝ × ℝ) (hlh : lo ≤ hi) {T : ℝ} (hT : 1 ≤ T) :
    (Fintype.card (yuIdx lo hi T) : ℝ) ≤ yuKbox lo hi * T ^ 6 := by
  obtain ⟨ha, hb23⟩ := Prod.le_def.1 hlh
  obtain ⟨hb, hc⟩ := Prod.le_def.1 hb23
  have hT0 : 0 < T := by linarith
  have hA := yu_count_le (sub_nonneg.2 ha) hT 1
  have hB := yu_count_le (sub_nonneg.2 hb) hT 2
  have hC := yu_count_le (sub_nonneg.2 hc) hT 3
  rw [pow_one] at hA
  simp only [yuIdx, Fintype.card_prod, Fintype.card_fin]
  push_cast
  have key : yuKbox lo hi * T ^ 6 = ((6 * (hi.1 - lo.1) + 1) * T) *
      (((6 * (hi.2.1 - lo.2.1) + 1) * T ^ 2) * ((6 * (hi.2.2 - lo.2.2) + 1) * T ^ 3)) := by
    unfold yuKbox
    ring
  have p1 : 0 ≤ (6 * (hi.1 - lo.1) + 1) * T := mul_nonneg (by linarith) hT0.le
  have p2 : 0 ≤ (6 * (hi.2.1 - lo.2.1) + 1) * T ^ 2 := mul_nonneg (by linarith) (pow_nonneg hT0.le 2)
  rw [key]
  exact mul_le_mul hA (mul_le_mul hB hC (Nat.cast_nonneg _) p2) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) p1

end GwExponent.Algebra
