-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# Chirp means at real labels: grid embedding and Lipschitz bound (package `YoLabelR`, part Yo)

Statements (`n = m³`, real labels `θ ∈ ℝ × ℝ × ℝ` with the sup norm of the product).
* `chirpMean m h θ = chirpMeanR m h (labelR θ)` on the integer grid;
* `|t_l| ≤ 1/2` for the sample times; `|chirpMeanR m h θ j| ≤ |h|/√n`;
* phase Lipschitz bound: `‖θ - θ'‖ ≤ r → |φ_l(θ) - φ_l(θ')| ≤ (7π/64) r`;
* `‖θ - θ'‖ ≤ r → ∑ⱼ (chirpMeanR m h θ j - chirpMeanR m h θ' j)² ≤ h² ((7π/64) r)²`.
Source: BOOLEAN.md "Boolean test to continuous": "each phase difference is `O(r)`; the sum of squared mean differences
is `O(r² (log n)^{2a})`" — here with the explicit constant.

Proof plan.
* Grid: `funext j`; `unfold chirpMean chirpMeanR cphase cphaseR labelR`; `rfl`/`simp`.
* Times: `unfold ctime`; `0 ≤ l < n` (`Fin.is_lt`, `Nat.cast_lt`), `n ≥ 1`; `div_le_iff₀`, `abs_le`, `linarith`.
* Phase: `cphaseR m θ l - cphaseR m θ' l = (2π/16)((θ₁-θ₁')t + (θ₂-θ₂')t² + (θ₃-θ₃')t³)` (`ring`); each
  `|θᵢ - θᵢ'| ≤ r` (`norm_fst_le`, `norm_snd_le`, `Real.norm_eq_abs`, `Prod.fst_sub`, `Prod.snd_sub`), `|t|^k ≤ 2^{-k}`
  (`pow_le_pow_left₀`, `abs_pow`), `abs_add_three`-pattern (`abs_add` twice), `(2π/16)(1/2 + 1/4 + 1/8) = 7π/64`.
* Sum: `Fintype.sum_prod_type`, `Fin.sum_univ_two`; per time `(h²/n)((cos φ - cos φ')² + (sin φ - sin φ')²) =
  (h²/n)(2 - 2cos(φ - φ')) ≤ (h²/n)(φ - φ')²` (`Real.cos_sub`, `Real.cos_sq_add_sin_sq`, `Real.one_sub_sq_div_two_le_cos`);
  `(φ - φ')² ≤ ((7π/64) r)²` (`sq_le_sq'`/`pow_le_pow_left₀` with `abs`); `Finset.sum_le_sum`, `Finset.sum_const`,
  `Fintype.card_fin`, `n (h²/n) = h²` (case `m = 0`: empty sum, RHS `≥ 0`).
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

theorem yo_chirpMean_eq_R (m : ℕ) (h : ℝ) (θ : Label m) : chirpMean m h θ = chirpMeanR m h (labelR θ) := by
  unfold chirpMean chirpMeanR cphase cphaseR labelR
  rfl

theorem yo_ctime_abs_le (m : ℕ) (l : Fin (m ^ 3)) : |ctime m l| ≤ 1 / 2 := by
  have hl : ((l : ℕ) : ℝ) + 1 ≤ (m : ℝ) ^ 3 := by
    have : (l : ℕ) + 1 ≤ m ^ 3 := l.isLt
    exact_mod_cast this
  have hl0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by linarith
  have h1 : 0 ≤ (((l : ℕ) : ℝ) + 1 / 2) / (m : ℝ) ^ 3 := by positivity
  have h2 : (((l : ℕ) : ℝ) + 1 / 2) / (m : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_iff₀ hn]
    linarith
  unfold ctime
  rw [abs_le]
  constructor <;> linarith

theorem yo_chirpR_abs_le (m : ℕ) (h : ℝ) (θ : ℝ × ℝ × ℝ) (j : CIdx m) :
    |chirpMeanR m h θ j| ≤ |h| / Real.sqrt ((m : ℝ) ^ 3) := by
  unfold chirpMeanR
  rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_of_le_one_right (by positivity)
  split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

theorem yo_chirpR_abs_le_half (m : ℕ) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (θ : ℝ × ℝ × ℝ) (j : CIdx m) : |chirpMeanR m h θ j| ≤ 1 / 2 := by
  refine le_trans (yo_chirpR_abs_le m h θ j) ?_
  rw [abs_of_nonneg h0]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg ((m : ℝ) ^ 3)) with hs | hs
  · rw [← hs, div_zero]
    norm_num
  · rw [div_le_iff₀ hs]
    linarith

/-- Coordinatewise bound: if `‖x‖ ≤ r` then each of the three coordinates of `x` is at most `r` in absolute value. -/
private lemma yo_comp_le (x : ℝ × ℝ × ℝ) {r : ℝ} (hx : ‖x‖ ≤ r) :
    |x.1| ≤ r ∧ |x.2.1| ≤ r ∧ |x.2.2| ≤ r := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_fst_le x).trans hx
  · rw [← Real.norm_eq_abs]
    exact ((norm_fst_le x.2).trans (norm_snd_le x)).trans hx
  · rw [← Real.norm_eq_abs]
    exact ((norm_snd_le x.2).trans (norm_snd_le x)).trans hx

/-- Phase-difference bound: `|(2π/16)(a t + b t² + c t³)| ≤ (7π/64) r` when `|t| ≤ 1/2` and `|a|, |b|, |c| ≤ r`. -/
private lemma yo_phase_bound (t : ℝ) (ht : |t| ≤ 1 / 2) {a b c r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r)
    (hc : |c| ≤ r) : |2 * Real.pi / 16 * (a * t + b * t ^ 2 + c * t ^ 3)| ≤ 7 * Real.pi / 64 * r := by
  have hr0 : 0 ≤ r := (abs_nonneg a).trans ha
  have b1 : |a * t| ≤ r * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul ha ht (abs_nonneg _) hr0
  have b2 : |b * t ^ 2| ≤ r * (1 / 4) := by
    rw [abs_mul, abs_pow]
    calc |b| * |t| ^ 2 ≤ r * (1 / 2) ^ 2 :=
          mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) ht 2) (by positivity) hr0
      _ = r * (1 / 4) := by norm_num
  have b3 : |c * t ^ 3| ≤ r * (1 / 8) := by
    rw [abs_mul, abs_pow]
    calc |c| * |t| ^ 3 ≤ r * (1 / 2) ^ 3 :=
          mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) ht 3) (by positivity) hr0
      _ = r * (1 / 8) := by norm_num
  have hsum : |a * t + b * t ^ 2 + c * t ^ 3| ≤ 7 / 8 * r := by
    have h1 := abs_add_le (a * t + b * t ^ 2) (c * t ^ 3)
    have h2 := abs_add_le (a * t) (b * t ^ 2)
    linarith
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi / 16)]
  calc 2 * Real.pi / 16 * |a * t + b * t ^ 2 + c * t ^ 3|
      ≤ 2 * Real.pi / 16 * (7 / 8 * r) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 7 * Real.pi / 64 * r := by ring

theorem yo_cphaseR_lip (m : ℕ) (θ θ' : ℝ × ℝ × ℝ) {r : ℝ} (hr : ‖θ - θ'‖ ≤ r) (l : Fin (m ^ 3)) :
    |cphaseR m θ l - cphaseR m θ' l| ≤ 7 * Real.pi / 64 * r := by
  have hc := yo_comp_le (θ - θ') hr
  have key : cphaseR m θ l - cphaseR m θ' l
      = 2 * Real.pi / 16 * ((θ - θ').1 * ctime m l + (θ - θ').2.1 * ctime m l ^ 2
          + (θ - θ').2.2 * ctime m l ^ 3) := by
    unfold cphaseR
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  rw [key]
  exact yo_phase_bound (ctime m l) (yo_ctime_abs_le m l) hc.1 hc.2.1 hc.2.2

/-- One sample time: the two quadrature differences of the chirp means have squared sum at most
`(h/√n)² ((7π/64) r)²`, since `(cos φ - cos ψ)² + (sin φ - sin ψ)² = 2 - 2 cos(φ - ψ) ≤ (φ - ψ)²`. -/
private lemma yo_pair_sq (m : ℕ) (h : ℝ) (θ θ' : ℝ × ℝ × ℝ) {r : ℝ} (hr : ‖θ - θ'‖ ≤ r) (l : Fin (m ^ 3)) :
    ∑ j : Fin 2, (chirpMeanR m h θ (l, j) - chirpMeanR m h θ' (l, j)) ^ 2
      ≤ (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * (7 * Real.pi / 64 * r) ^ 2 := by
  have hlip := yo_cphaseR_lip m θ θ' hr l
  have hsq : (cphaseR m θ l - cphaseR m θ' l) ^ 2 ≤ (7 * Real.pi / 64 * r) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rwa [sq_abs] at this
  have htrig : (Real.cos (cphaseR m θ l) - Real.cos (cphaseR m θ' l)) ^ 2
      + (Real.sin (cphaseR m θ l) - Real.sin (cphaseR m θ' l)) ^ 2
      ≤ (cphaseR m θ l - cphaseR m θ' l) ^ 2 := by
    have hid : (Real.cos (cphaseR m θ l) - Real.cos (cphaseR m θ' l)) ^ 2
        + (Real.sin (cphaseR m θ l) - Real.sin (cphaseR m θ' l)) ^ 2
        = 2 - 2 * Real.cos (cphaseR m θ l - cphaseR m θ' l) := by
      rw [Real.cos_sub]
      linear_combination Real.sin_sq_add_cos_sq (cphaseR m θ l) + Real.sin_sq_add_cos_sq (cphaseR m θ' l)
    have hc := Real.one_sub_sq_div_two_le_cos (x := cphaseR m θ l - cphaseR m θ' l)
    rw [hid]
    linarith
  have e0 : chirpMeanR m h θ (l, 0) = h / Real.sqrt ((m : ℝ) ^ 3) * Real.cos (cphaseR m θ l) := by
    simp [chirpMeanR]
  have e1 : chirpMeanR m h θ (l, 1) = h / Real.sqrt ((m : ℝ) ^ 3) * Real.sin (cphaseR m θ l) := by
    simp [chirpMeanR]
  have f0 : chirpMeanR m h θ' (l, 0) = h / Real.sqrt ((m : ℝ) ^ 3) * Real.cos (cphaseR m θ' l) := by
    simp [chirpMeanR]
  have f1 : chirpMeanR m h θ' (l, 1) = h / Real.sqrt ((m : ℝ) ^ 3) * Real.sin (cphaseR m θ' l) := by
    simp [chirpMeanR]
  rw [Fin.sum_univ_two, e0, e1, f0, f1]
  calc (h / Real.sqrt ((m : ℝ) ^ 3) * Real.cos (cphaseR m θ l) - h / Real.sqrt ((m : ℝ) ^ 3) * Real.cos (cphaseR m θ' l)) ^ 2
        + (h / Real.sqrt ((m : ℝ) ^ 3) * Real.sin (cphaseR m θ l) - h / Real.sqrt ((m : ℝ) ^ 3) * Real.sin (cphaseR m θ' l)) ^ 2
      = (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * ((Real.cos (cphaseR m θ l) - Real.cos (cphaseR m θ' l)) ^ 2
          + (Real.sin (cphaseR m θ l) - Real.sin (cphaseR m θ' l)) ^ 2) := by ring
    _ ≤ (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * (cphaseR m θ l - cphaseR m θ' l) ^ 2 :=
        mul_le_mul_of_nonneg_left htrig (sq_nonneg _)
    _ ≤ (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * (7 * Real.pi / 64 * r) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

theorem yo_chirpR_diff_sq (m : ℕ) (h : ℝ) (θ θ' : ℝ × ℝ × ℝ) {r : ℝ} (hr : ‖θ - θ'‖ ≤ r) :
    ∑ j, (chirpMeanR m h θ j - chirpMeanR m h θ' j) ^ 2 ≤ h ^ 2 * (7 * Real.pi / 64 * r) ^ 2 := by
  rw [Fintype.sum_prod_type]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
    positivity
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by exact_mod_cast hm) 3
  calc ∑ l : Fin (m ^ 3), ∑ j : Fin 2, (chirpMeanR m h θ (l, j) - chirpMeanR m h θ' (l, j)) ^ 2
      ≤ ∑ _l : Fin (m ^ 3), (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * (7 * Real.pi / 64 * r) ^ 2 :=
        Finset.sum_le_sum fun l _ => yo_pair_sq m h θ θ' hr l
    _ = (m : ℝ) ^ 3 * ((h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * (7 * Real.pi / 64 * r) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ = h ^ 2 * (7 * Real.pi / 64 * r) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn.le]
        field_simp

end GwExponent.Algebra
