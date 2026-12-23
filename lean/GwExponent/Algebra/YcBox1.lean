-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcCoord

/-!
# Yc package `YcBox1`: single-piece output boxes and their bounded overlap

Statements (`s = yeNet ε`, `X = y₁/R`):
* `yc_box1_mem`: for `k ≤ 5`, `R > 0` and `x ∈ yePiece a b m R (jR) δ`: `yeF ε x ∈ ycBox1 ε R j`, i.e.
  `|X - s j| ≤ 15`.
* `yc_box1_card`: for `s ≠ 0` and every `y`, at most `61` indices `j` of any finite set have `y ∈ ycBox1 ε R j`.
* `yc_box1_sum`: the same as `∑_{j∈S} 1_{ycBox1 ε R j}(y) ≤ ycN1 = 61` in `ℝ≥0∞`.

Source: EXTENSION.md B2 ("the support of `G_j` lies in `|X - sj| ≤ C` ... These boxes have bounded overlap");
architect plan step 2 (`|y₁ - s jR| ≤ 3kR`, `|s| ≥ 1`).

Proof plan:
* `yc_box1_mem`: `simp only [ycBox1, Set.mem_ofPred_eq]`; by `yc_piece_scaled` (first and third conjuncts)
  `X - s j = U₁` and `|U₁| ≤ 3k ≤ 15` (`k ≤ 5`, `Nat.cast_le`, `linarith`).
* `yc_box1_card`: if the filter is empty, done. Otherwise pick `j₀` in it (`Finset.Nonempty`, `obtain`).
  For `j` in the filter, `|s| |j - j₀| = |s j - s j₀| ≤ |X - s j| + |X - s j₀| ≤ 30` (`abs_sub_le`, `abs_mul`), and
  `1 ≤ |s|` (`yc_net_abs`) gives `|(j : ℝ) - j₀| ≤ 30`, hence `j ∈ Finset.Icc (j₀ - 30) (j₀ + 30)` (`abs_le`,
  `Int.cast_le`, `exact_mod_cast`). So the filter is a subset of this `Icc` (`Finset.card_le_card`) whose card is
  `61` (`Int.card_Icc`, `norm_num`).
* `yc_box1_sum`: `Finset.sum_indicator_eq_sum_filter` (or `Finset.sum_boole`-style rewriting:
  `∑ j ∈ S, indicator = ∑ j ∈ S.filter _, 1 = card`), `Nat.cast_le` and `yc_box1_card`; `ycN1 = 61`,
  `ENNReal.ofReal_natCast`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_box1_mem {k : ℕ} (hk5 : k ≤ 5) (ε : Fin k → Bool) {a b m : Fin k} {R δ : ℝ} (hR : 0 < R)
    (j : ℤ) {x : Fin k → ℝ} (hx : x ∈ yePiece a b m R ((j : ℝ) * R) δ) : yeF ε x ∈ ycBox1 ε R j := by
  obtain ⟨h1, -, h3, -⟩ := yc_piece_scaled ε hR j hx
  have hk : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
  have hU := abs_le.mp h3
  simp only [ycBox1, Set.mem_ofPred_eq]
  rw [h1, abs_le]
  constructor <;> linarith [hU.1, hU.2]

/-- Anchoring at one index `j₀` of the filter: any two indices `j, j₀` whose boxes contain `y` satisfy
`|s| |j - j₀| ≤ 30`, hence `|j - j₀| ≤ 30` since `|s| ≥ 1`. -/
private theorem yc_box1_dist {k : ℕ} (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) (R : ℝ) (y : ℝ × ℝ × ℝ)
    (j j₀ : ℤ) (hj : y ∈ ycBox1 ε R j) (hj₀ : y ∈ ycBox1 ε R j₀) : |(j : ℝ) - j₀| ≤ 30 := by
  simp only [ycBox1, Set.mem_ofPred_eq] at hj hj₀
  have h30 : |(yeNet ε : ℝ) * ((j : ℝ) - j₀)| ≤ 30 := by
    rw [abs_le] at hj hj₀ ⊢
    constructor <;> linarith [hj.1, hj.2, hj₀.1, hj₀.2]
  have hs : 1 ≤ |(yeNet ε : ℝ)| := yc_net_abs ε hε
  have h1 : |(yeNet ε : ℝ)| * |(j : ℝ) - j₀| ≤ 30 := by
    rw [← abs_mul]
    exact h30
  nlinarith [abs_nonneg ((j : ℝ) - j₀), mul_nonneg (sub_nonneg.mpr hs) (abs_nonneg ((j : ℝ) - j₀))]

open scoped Classical in
theorem yc_box1_card {k : ℕ} (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) (R : ℝ) (y : ℝ × ℝ × ℝ)
    (S : Finset ℤ) : (S.filter (fun j => y ∈ ycBox1 ε R j)).card ≤ 61 := by
  rcases (S.filter (fun j => y ∈ ycBox1 ε R j)).eq_empty_or_nonempty with h | ⟨j₀, hj₀⟩
  · rw [h, Finset.card_empty]
    norm_num
  · have hj₀' : y ∈ ycBox1 ε R j₀ := (Finset.mem_filter.mp hj₀).2
    have hsub : S.filter (fun j => y ∈ ycBox1 ε R j) ⊆ Finset.Icc (j₀ - 30) (j₀ + 30) := by
      intro j hj
      have hjm : y ∈ ycBox1 ε R j := (Finset.mem_filter.mp hj).2
      obtain ⟨hl, hu⟩ := abs_le.mp (yc_box1_dist ε hε R y j j₀ hjm hj₀')
      rw [Finset.mem_Icc]
      constructor
      · have h : ((j₀ - 30 : ℤ) : ℝ) ≤ (j : ℝ) := by push_cast; linarith
        exact_mod_cast h
      · have h : (j : ℝ) ≤ ((j₀ + 30 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast h
    calc (S.filter (fun j => y ∈ ycBox1 ε R j)).card
        ≤ (Finset.Icc (j₀ - 30) (j₀ + 30)).card := Finset.card_le_card hsub
      _ = 61 := by
        rw [Int.card_Icc]
        have h : j₀ + 30 + 1 - (j₀ - 30) = 61 := by ring
        rw [h]
        rfl

theorem yc_box1_sum {k : ℕ} (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) (R : ℝ) (y : ℝ × ℝ × ℝ)
    (S : Finset ℤ) :
    ∑ j ∈ S, (ycBox1 ε R j).indicator (fun _ => (1 : ℝ≥0∞)) y ≤ ENNReal.ofReal ycN1 := by
  classical
  have hc : ((S.filter (fun j => y ∈ ycBox1 ε R j)).card : ℝ≥0∞) ≤ 61 := by
    exact_mod_cast yc_box1_card ε hε R y S
  calc ∑ j ∈ S, (ycBox1 ε R j).indicator (fun _ => (1 : ℝ≥0∞)) y
      = ((S.filter (fun j => y ∈ ycBox1 ε R j)).card : ℝ≥0∞) := by
        simp only [Set.indicator_apply, Finset.sum_boole]
    _ ≤ 61 := hc
    _ = ENNReal.ofReal ycN1 := by
        rw [ycN1, ENNReal.ofReal_ofNat]

end GwExponent.Algebra
