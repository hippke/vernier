-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwPit

/-!
# Yw: the table approximates the magnitude pointwise (package)

For `L > 0`, `t ≤ B`, the table value of the record of `y` satisfies
`0 ≤ |y| - L g ≤ max(|y| - L, 0) + 2^{-t}/(2φ(L)) + 2L/2^r` (`g = tabG L t r (top_t k(y))`), and `τ ≤ 2^r`, `|g| ≤ 1`.

Proof plan. Let `i = top_t (pitIdx B y) = pitIdx t y` (`yw_topBits_pit`), `q = pitLeft t i`. From `yw_pitIdx_spec`
(resolution `t`): `i/2^t ≤ F|y| < (i+1)/2^t`, so `q ≤ |y|` (`yw_pitLeft_le`) and `F|y| - F q < 2^{-t}`
(`yw_pitLeft_spec`). Rounding: `min(q,L)/L - 2/2^r ≤ g ≤ min(q,L)/L` (`Nat.floor_le`, `Nat.lt_floor_add_one`;
`0 ≤ min(q,L) ≤ L`). Lower bound: `L g ≤ min(q, L) ≤ q ≤ |y|`. Upper bound: if `|y| ≤ L`:
`|y| - q ≤ (F|y| - F q)/(2φ(L)) < 2^{-t}/(2φ(L))` by `yw_F_lower` (`0 ≤ q ≤ |y| ≤ L`); if `|y| > L` and `q < L`:
`|y| - q = (|y| - L) + (L - q)` and `L - q ≤ (F L - F q)/(2φ(L)) ≤ (F|y| - F q)/(2φ(L))` (`yw_F_mono`); if `q ≥ L`:
`|y| - min(q,L) = |y| - L`. `tabTau ≤ 2^r`: the argument of the floor is `≤ 2^r`. `|g| ≤ 1`: `0 ≤ τ ≤ 2^r`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private lemma ywtp_pitLeft_nonneg (t i : ℕ) : 0 ≤ pitLeft t i :=
  Real.sInf_nonneg fun _ hw => hw.1

private lemma ywtp_s_bounds {L : ℝ} (hL : 0 < L) (t i : ℕ) :
    0 ≤ min (pitLeft t i) L / L ∧ min (pitLeft t i) L / L ≤ 1 := by
  refine ⟨div_nonneg (le_min (ywtp_pitLeft_nonneg t i) hL.le) hL.le, ?_⟩
  rw [div_le_one hL]; exact min_le_right _ _

private lemma ywtp_g_bounds {L : ℝ} (hL : 0 < L) (t r i : ℕ) :
    tabG L t r i ≤ min (pitLeft t i) L / L ∧
      min (pitLeft t i) L / L - 2 / 2 ^ r ≤ tabG L t r i := by
  obtain ⟨h0, h1⟩ := ywtp_s_bounds hL t i
  have hN : (0 : ℝ) < 2 ^ r := by positivity
  set s := min (pitLeft t i) L / L
  have hx : 0 ≤ (2 : ℝ) ^ r * (1 + s) / 2 := by positivity
  have hf := Nat.floor_le hx
  have hl := Nat.lt_floor_add_one ((2 : ℝ) ^ r * (1 + s) / 2)
  unfold tabG tabTau
  set τ : ℝ := (⌊(2 : ℝ) ^ r * (1 + s) / 2⌋₊ : ℝ)
  constructor
  · have : 2 * τ / 2 ^ r ≤ 2 * ((2 : ℝ) ^ r * (1 + s) / 2) / 2 ^ r :=
      div_le_div_of_nonneg_right (by linarith) hN.le
    have e : 2 * ((2 : ℝ) ^ r * (1 + s) / 2) / 2 ^ r = 1 + s := by field_simp
    linarith
  · have : 2 * ((2 : ℝ) ^ r * (1 + s) / 2 - 1) / 2 ^ r ≤ 2 * τ / 2 ^ r :=
      div_le_div_of_nonneg_right (by linarith) hN.le
    have e : 2 * ((2 : ℝ) ^ r * (1 + s) / 2 - 1) / 2 ^ r = 1 + s - 2 / 2 ^ r := by field_simp
    linarith

theorem yw_tabTau_le {L : ℝ} (hL : 0 < L) (t r i : ℕ) : tabTau L t r i ≤ 2 ^ r := by
  obtain ⟨h0, h1⟩ := ywtp_s_bounds hL t i
  have hx : (2 : ℝ) ^ r * (1 + min (pitLeft t i) L / L) / 2 ≤ 2 ^ r := by
    have : (0 : ℝ) < 2 ^ r := by positivity
    nlinarith
  unfold tabTau
  exact Nat.floor_le_of_le (by exact_mod_cast hx)

theorem yw_tabG_abs {L : ℝ} (hL : 0 < L) (t r i : ℕ) : |tabG L t r i| ≤ 1 := by
  have h := yw_tabTau_le hL t r i
  have hN : (0 : ℝ) < 2 ^ r := by positivity
  have h' : (tabTau L t r i : ℝ) ≤ 2 ^ r := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ tabTau L t r i := Nat.cast_nonneg _
  unfold tabG
  rw [abs_le]
  constructor
  · have : 0 ≤ 2 * (tabTau L t r i : ℝ) / 2 ^ r := by positivity
    linarith
  · have : 2 * (tabTau L t r i : ℝ) / 2 ^ r ≤ 2 := by
      rw [div_le_iff₀ hN]; linarith
    linarith

theorem yw_tab_pt {L : ℝ} (hL : 0 < L) (B t r : ℕ) (ht : t ≤ B) (y : ℝ) :
    0 ≤ |y| - L * tabG L t r (topBits B t (pitIdx B y).val) ∧
      |y| - L * tabG L t r (topBits B t (pitIdx B y).val) ≤
        max (|y| - L) 0 + 1 / (2 ^ t * (2 * (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi)))) +
          L * 2 / 2 ^ r := by
  rw [yw_topBits_pit B t ht y]
  set i := (pitIdx t y).val with hi
  have hilt : i < 2 ^ t := (pitIdx t y).isLt
  obtain ⟨hq0, hFq⟩ := yw_pitLeft_spec t i hilt
  obtain ⟨hs1, hs2⟩ := yw_pitIdx_spec t y
  rw [← hi] at hs1 hs2
  set a := |y| with ha
  have ha0 : 0 ≤ a := abs_nonneg y
  set q := pitLeft t i with hq
  have hqa : q ≤ a := yw_pitLeft_le ha0 hs1
  have hN : (0 : ℝ) < 2 ^ t := by positivity
  have hdiff : gSignMean a - gSignMean q < 1 / 2 ^ t := by
    rw [hFq]
    have : ((i : ℝ) + 1) / 2 ^ t = (i : ℝ) / 2 ^ t + 1 / 2 ^ t := by ring
    linarith
  set c : ℝ := 2 * (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi)) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨hg1, hg2⟩ := ywtp_g_bounds hL t r i
  rw [← hq] at hg1 hg2
  set g := tabG L t r i
  have hLg1 : L * g ≤ min q L := by
    have := mul_le_mul_of_nonneg_left hg1 hL.le
    rwa [mul_div_cancel₀ _ hL.ne'] at this
  have hLg2 : min q L - L * (2 / 2 ^ r) ≤ L * g := by
    have := mul_le_mul_of_nonneg_left hg2 hL.le
    rw [mul_sub, mul_div_cancel₀ _ hL.ne'] at this
    exact this
  have hm : min q L ≤ q := min_le_left _ _
  have e2 : L * (2 / 2 ^ r) = L * 2 / 2 ^ r := by ring
  refine ⟨by linarith, ?_⟩
  have key : a - min q L ≤ max (a - L) 0 + 1 / (2 ^ t * c) := by
    have hk : 1 / (2 ^ t * c) = (1 / 2 ^ t) / c := by field_simp
    have hpos : 0 ≤ 1 / (2 ^ t * c) := by positivity
    rcases le_or_gt a L with haL | haL
    · have hlow := yw_F_lower hq0 hqa haL
      have : c * (a - q) < 1 / 2 ^ t := by rw [← hc] at hlow; linarith
      have h2 : a - q < 1 / (2 ^ t * c) := by
        rw [hk, lt_div_iff₀ hcpos]; linarith
      rw [min_eq_left (hqa.trans haL)]
      have := le_max_right (a - L) 0
      linarith
    · rcases le_or_gt L q with hLq | hLq
      · rw [min_eq_right hLq]
        have := le_max_left (a - L) 0
        linarith
      · rw [min_eq_left hLq.le]
        have hlow := yw_F_lower hq0 hLq.le le_rfl
        have hmono := yw_F_mono haL.le
        have : c * (L - q) < 1 / 2 ^ t := by rw [← hc] at hlow; linarith
        have h2 : L - q < 1 / (2 ^ t * c) := by
          rw [hk, lt_div_iff₀ hcpos]; linarith
        have := le_max_left (a - L) 0
        linarith
  linarith

end GwPaper.Yw
