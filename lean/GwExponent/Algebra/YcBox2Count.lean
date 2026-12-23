-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcCoord

/-!
# Yc package `YcBox2Count`: bounded overlap of the pair-sum boxes

Statements (`s = yeNet ε ≠ 0`):
* `yc_abs_gap`: integers `d, d₀` with `|d² - d₀²| ≤ 60(|d| + |d₀|) + 2160` satisfy `||d| - |d₀|| ≤ 2220`.
* `yc_box2_card`: for every `y`, at most `1100000` pairs `(j, l)` of any finite set have `y ∈ ycBox2 ε R j l`
  (proof gives `121 · 8882 = 1074722`).
* `yc_box2_sum`: the same as `∑_{(j,l)∈S} 1_{ycBox2 ε R j l}(y) ≤ ycN2` in `ℝ≥0∞`.

Source: EXTENSION.md B2 ("This fixes the sum and the absolute difference to O(1) choices"). Numerics
(`box_check.py`): at most 4860 pairs found for random `y`.

Proof plan:
* `yc_abs_gap`: work in `ℝ` with `e = |d|`, `e₀ = |d₀|` (`sq_abs`: `d² = e²`). If `e = e₀` trivial. Otherwise
  `e + e₀ ≥ 1` (integers, not both zero; `Int.cast_abs`, `Int.one_le_abs`, or case analysis), and
  `|e - e₀| (e + e₀) = |e² - e₀²| ≤ 60 (e + e₀) + 2160 ≤ (60 + 2160)(e + e₀)` (`abs_mul`, `mul_self_abs`,
  `sq_sub_sq`), divide by `e + e₀ > 0` (`le_of_mul_le_mul_right`). Then cast back (`exact_mod_cast`).
* `yc_box2_card`: if the filter `Φ` is empty done; else pick `(j₀, l₀) ∈ Φ`. Put `σ = j + l`, `d = j - l`,
  `Z = Y - X²/(4s)`. For `(j, l) ∈ Φ`:
  (i) `|s| |σ - σ₀| ≤ |X - sσ| + |X - sσ₀| ≤ 60`, `1 ≤ |s|` (`yc_net_abs`), so `σ ∈ Icc (σ₀ - 60) (σ₀ + 60)`;
  (ii) `|s| |d² - d₀²| / 4 ≤ |Z - s d²/4| + |Z - s d₀²/4| ≤ 15(|d| + |d₀|) + 540`, so
  `|d² - d₀²| ≤ 60(|d| + |d₀|) + 2160` and by `yc_abs_gap` `||d| - |d₀|| ≤ 2220`, so
  `d ∈ Icc (|d₀| - 2220) (|d₀| + 2220) ∪ Icc (-|d₀| - 2220) (-|d₀| + 2220)` (case on the sign of `d`, `abs_of_nonneg`,
  `abs_of_neg`).
  The map `(j, l) ↦ (j + l, j - l)` is injective (`omega`), maps `Φ` into the product of these two sets
  (`Finset.mem_product`), so `Finset.card_le_card_of_injOn`, `Finset.card_product`, `Finset.card_union_le`,
  `Int.card_Icc`: `card ≤ 121 · (4441 + 4441) = 1074722 ≤ 1100000` (`norm_num`).
* `yc_box2_sum`: as `yc_box1_sum`: `Finset.sum_indicator_eq_sum_filter`, `Finset.sum_const`, `nsmul_one`,
  `Nat.cast_le` and `yc_box2_card`; `ycN2 = 1100000`, `ENNReal.ofReal_natCast`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_abs_gap (d d₀ : ℤ)
    (h : |((d : ℝ) ^ 2 - (d₀ : ℝ) ^ 2)| ≤ 60 * (|(d : ℝ)| + |(d₀ : ℝ)|) + 2160) :
    |(|d| - |d₀|)| ≤ 2220 := by
  set e : ℤ := |d| with he
  set e₀ : ℤ := |d₀| with he₀
  have he0 : 0 ≤ e := abs_nonneg d
  have he₀0 : 0 ≤ e₀ := abs_nonneg d₀
  have hcast : |(d : ℝ)| = (e : ℝ) := by rw [he]; push_cast; rfl
  have hcast₀ : |(d₀ : ℝ)| = (e₀ : ℝ) := by rw [he₀]; push_cast; rfl
  have hsq : (d : ℝ) ^ 2 = (e : ℝ) ^ 2 := by rw [← hcast, sq_abs]
  have hsq₀ : (d₀ : ℝ) ^ 2 = (e₀ : ℝ) ^ 2 := by rw [← hcast₀, sq_abs]
  rw [hsq, hsq₀, hcast, hcast₀] at h
  by_cases hs : e + e₀ = 0
  · have h1 : e = 0 := by omega
    have h2 : e₀ = 0 := by omega
    rw [h1, h2]; norm_num
  · have hs1 : 1 ≤ e + e₀ := by omega
    have hsR : (1 : ℝ) ≤ (e : ℝ) + e₀ := by exact_mod_cast hs1
    have hfac : (e : ℝ) ^ 2 - (e₀ : ℝ) ^ 2 = ((e : ℝ) - e₀) * ((e : ℝ) + e₀) := by ring
    rw [hfac, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (e : ℝ) + e₀)] at h
    have h2 : |(e : ℝ) - e₀| ≤ 2220 := by
      by_contra hc
      push Not at hc
      nlinarith
    have : |((e - e₀ : ℤ) : ℝ)| ≤ 2220 := by push_cast; exact h2
    exact_mod_cast this

/-- Membership in two pair-sum boxes: the sum `j + l` is determined up to `60`. -/
private theorem yc_box2_sum_dist {k : ℕ} (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) (R : ℝ)
    (y : ℝ × ℝ × ℝ) (p q : ℤ × ℤ) (hp : y ∈ ycBox2 ε R p.1 p.2) (hq : y ∈ ycBox2 ε R q.1 q.2) :
    |((p.1 + p.2 : ℤ) : ℝ) - ((q.1 + q.2 : ℤ) : ℝ)| ≤ 60 := by
  simp only [ycBox2, Set.mem_ofPred_eq] at hp hq
  have hs := yc_net_abs ε hε
  have h60 : |(yeNet ε : ℝ) * (((p.1 + p.2 : ℤ) : ℝ) - ((q.1 + q.2 : ℤ) : ℝ))| ≤ 60 := by
    have h1 := abs_le.mp hp.1
    have h2 := abs_le.mp hq.1
    rw [abs_le]; push_cast
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  rw [abs_mul] at h60
  nlinarith [abs_nonneg (((p.1 + p.2 : ℤ) : ℝ) - ((q.1 + q.2 : ℤ) : ℝ)),
    mul_nonneg (sub_nonneg.mpr hs) (abs_nonneg (((p.1 + p.2 : ℤ) : ℝ) - ((q.1 + q.2 : ℤ) : ℝ)))]

/-- Membership in two pair-sum boxes: `d² = (j - l)²` is determined up to `60(|d| + |d₀|) + 2160`. -/
private theorem yc_box2_sq_dist {k : ℕ} (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) (R : ℝ)
    (y : ℝ × ℝ × ℝ) (p q : ℤ × ℤ) (hp : y ∈ ycBox2 ε R p.1 p.2) (hq : y ∈ ycBox2 ε R q.1 q.2) :
    |(((p.1 - p.2 : ℤ) : ℝ) ^ 2 - ((q.1 - q.2 : ℤ) : ℝ) ^ 2)| ≤
      60 * (|((p.1 - p.2 : ℤ) : ℝ)| + |((q.1 - q.2 : ℤ) : ℝ)|) + 2160 := by
  simp only [ycBox2, Set.mem_ofPred_eq] at hp hq
  have hs := yc_net_abs ε hε
  set Z : ℝ := y.2.1 / R ^ 2 - (y.1 / R) ^ 2 / (4 * (yeNet ε : ℝ)) with hZ
  set d : ℝ := ((p.1 - p.2 : ℤ) : ℝ) with hd
  set d₀ : ℝ := ((q.1 - q.2 : ℤ) : ℝ) with hd₀
  have hdp : (p.1 : ℝ) - p.2 = d := by rw [hd]; push_cast; rfl
  have hdq : (q.1 : ℝ) - q.2 = d₀ := by rw [hd₀]; push_cast; rfl
  rw [hdp] at hp
  rw [hdq] at hq
  have h1 := abs_le.mp hp.2
  have h2 := abs_le.mp hq.2
  have hA : |(yeNet ε : ℝ) * (d ^ 2 - d₀ ^ 2) / 4| ≤ 15 * (|d| + |d₀|) + 540 := by
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hB : |(yeNet ε : ℝ)| * |d ^ 2 - d₀ ^ 2| ≤ 4 * (15 * (|d| + |d₀|) + 540) := by
    rw [← abs_mul]
    have := abs_le.mp hA
    rw [abs_le]
    constructor <;> nlinarith [this.1, this.2]
  have hnn : 0 ≤ |d ^ 2 - d₀ ^ 2| := abs_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hnn]

open scoped Classical in
theorem yc_box2_card {k : ℕ} (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) (R : ℝ) (y : ℝ × ℝ × ℝ)
    (S : Finset (ℤ × ℤ)) : (S.filter (fun p => y ∈ ycBox2 ε R p.1 p.2)).card ≤ 1100000 := by
  rcases (S.filter (fun p => y ∈ ycBox2 ε R p.1 p.2)).eq_empty_or_nonempty with h | ⟨q, hq⟩
  · rw [h, Finset.card_empty]
    norm_num
  · have hq' : y ∈ ycBox2 ε R q.1 q.2 := (Finset.mem_filter.mp hq).2
    set σ₀ : ℤ := q.1 + q.2 with hσ₀
    set d₀ : ℤ := |q.1 - q.2| with hd₀
    let T : Finset (ℤ × ℤ) := Finset.Icc (σ₀ - 60) (σ₀ + 60) ×ˢ
      (Finset.Icc (d₀ - 2220) (d₀ + 2220) ∪ Finset.Icc (-d₀ - 2220) (-d₀ + 2220))
    have hmaps : ∀ p ∈ S.filter (fun p => y ∈ ycBox2 ε R p.1 p.2),
        (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) p ∈ T := by
      intro p hp
      have hpm : y ∈ ycBox2 ε R p.1 p.2 := (Finset.mem_filter.mp hp).2
      have h1 := abs_le.mp (yc_box2_sum_dist ε hε R y p q hpm hq')
      have h2 := yc_abs_gap (p.1 - p.2) (q.1 - q.2) (by
        have := yc_box2_sq_dist ε hε R y p q hpm hq'
        push_cast at this ⊢
        exact this)
      have h2' := abs_le.mp h2
      simp only [T, Finset.mem_product, Finset.mem_Icc, Finset.mem_union]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have : ((σ₀ - 60 : ℤ) : ℝ) ≤ ((p.1 + p.2 : ℤ) : ℝ) := by
          rw [hσ₀]; push_cast at h1 ⊢; linarith [h1.1, h1.2]
        exact_mod_cast this
      · have : ((p.1 + p.2 : ℤ) : ℝ) ≤ ((σ₀ + 60 : ℤ) : ℝ) := by
          rw [hσ₀]; push_cast at h1 ⊢; linarith [h1.1, h1.2]
        exact_mod_cast this
      · rcases le_or_gt 0 (p.1 - p.2) with hnn | hneg
        · left
          rw [abs_of_nonneg hnn] at h2'
          constructor <;> omega
        · right
          rw [abs_of_neg hneg] at h2'
          constructor <;> omega
    have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2))
        ↑(S.filter (fun p => y ∈ ycBox2 ε R p.1 p.2)) := by
      intro p _ p' _ hpp
      simp only [Prod.mk.injEq] at hpp
      ext <;> omega
    calc (S.filter (fun p => y ∈ ycBox2 ε R p.1 p.2)).card ≤ T.card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ 1100000 := by
        simp only [T, Finset.card_product, Int.card_Icc]
        have hu := Finset.card_union_le (Finset.Icc (d₀ - 2220) (d₀ + 2220))
          (Finset.Icc (-d₀ - 2220) (-d₀ + 2220))
        simp only [Int.card_Icc] at hu
        have e1 : (σ₀ + 60 + 1 - (σ₀ - 60)).toNat = 121 := by omega
        have e2 : (d₀ + 2220 + 1 - (d₀ - 2220)).toNat = 4441 := by omega
        have e3 : (-d₀ + 2220 + 1 - (-d₀ - 2220)).toNat = 4441 := by omega
        rw [e1]
        rw [e2, e3] at hu
        have := Nat.mul_le_mul_left 121 hu
        omega

theorem yc_box2_sum {k : ℕ} (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) (R : ℝ) (y : ℝ × ℝ × ℝ)
    (S : Finset (ℤ × ℤ)) :
    ∑ p ∈ S, (ycBox2 ε R p.1 p.2).indicator (fun _ => (1 : ℝ≥0∞)) y ≤ ENNReal.ofReal ycN2 := by
  classical
  have hc : ((S.filter (fun p => y ∈ ycBox2 ε R p.1 p.2)).card : ℝ≥0∞) ≤ 1100000 := by
    exact_mod_cast yc_box2_card ε hε R y S
  calc ∑ p ∈ S, (ycBox2 ε R p.1 p.2).indicator (fun _ => (1 : ℝ≥0∞)) y
      = ((S.filter (fun p => y ∈ ycBox2 ε R p.1 p.2)).card : ℝ≥0∞) := by
        simp only [Set.indicator_apply, Finset.sum_boole]
    _ ≤ 1100000 := hc
    _ = ENNReal.ofReal ycN2 := by
        rw [ycN2, ENNReal.ofReal_ofNat]

end GwExponent.Algebra
