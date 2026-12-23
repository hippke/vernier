-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtMain
import GwExponent.Algebra.YeDefs

/-!
# Part Za: definitions and glue lemmas (joined headlines on centred uniform sample times)

* `za_law_nonneg`: a probability law `μ ≤ M · Leb|[-L, L]³` forces `0 ≤ M` and `0 ≤ L` (so these need not be
  assumed).
* `za_transfer_uniform`: the transfer `htransfer` for `ytUniform n B` under the Yt guard `1 ≤ B`,
  `4 L (1 + T)² ≤ B`, `n ≤ B T + 1` only (`0 ≤ T`, `0 ≤ L`, `0 ≤ M` are derived; `n = 0` is trivial).
* `za_yeRegime_uniform`: centred uniform times satisfy the robust-program regime `yeRegime` of group Ye under
  `1 ≤ L`, `2 ≤ T`, `8 L (1 + T)² ≤ B`, `n ≤ 2 B T + 1`.
* `ZaRegime L T B n`: one sampling regime under which the hypotheses of all four Za headlines hold
  (`za_regime_hyps`); it is strictly stronger than what each single headline needs, so the headlines are stated with
  their own (weaker) hypotheses.
* `za_window_nonvacuous`, `za_regime_nonvacuous`: the hypotheses can be met in the critical regime
  `T = C₁ D² log D`, `B ≍ T²`, `n = ⌊B T⌋₊ + 1`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The common sampling regime of the four Za headlines: `1 ≤ L`, `2 ≤ T`, guard `8 L (1 + T)² ≤ B`, and
`B T ≤ 2 n ≤ 2 (B T + 1)` (the number of centred uniform samples is about `B T`). -/
def ZaRegime (L T B : ℝ) (n : ℕ) : Prop :=
  1 ≤ L ∧ 2 ≤ T ∧ 8 * L * (1 + T) ^ 2 ≤ B ∧ (n : ℝ) ≤ B * T + 1 ∧ B * T ≤ 2 * n

/-- A probability law with density at most `M` on `[-L, L]³` (and zero outside) can exist only if `M ≥ 0` and
`L ≥ 0`. -/
theorem za_law_nonneg {L M : ℝ} (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L)) : 0 ≤ M ∧ 0 ≤ L := by
  have h := Measure.le_iff'.1 hμ Set.univ
  rw [measure_univ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h
  constructor
  · by_contra hM
    replace hM := not_le.1 hM
    rw [ENNReal.ofReal_of_nonpos hM.le, zero_mul] at h
    exact absurd h (by simp)
  · by_contra hL
    replace hL := not_le.1 hL
    have hE : ytBox L = ∅ := by
      have : Set.Icc (-L) L = ∅ := Set.Icc_eq_empty (by linarith)
      simp [ytBox, this]
    rw [hE, measure_empty, mul_zero] at h
    exact absurd h (by simp)

/-- **Transfer for centred uniform samples**: the sixth-moment bound `htransfer` of the sampled pair transform holds
with `CT = ytCT M L` for `ytUniform n B` under the guard `1 ≤ B`, `4 L (1 + T)² ≤ B`, `n ≤ B T + 1`. -/
theorem za_transfer_uniform {n : ℕ} {L M T B : ℝ} (hB1 : 1 ≤ B) (hB4 : 4 * L * (1 + T) ^ 2 ≤ B)
    (hn : (n : ℝ) ≤ B * T + 1) (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L)) (Kc : Matrix (Fin n) (Fin n) ℂ) :
    ∫⁻ lam, ‖discResponse (ytUniform n B) B Kc lam‖ₑ ^ 6 ∂μ ≤
      ENNReal.ofReal (ytCT M L) * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3) := by
  obtain ⟨hM, hL⟩ := za_law_nonneg μ hμ
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [discResponse]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have hT : 0 ≤ T := by
      have hBT : 0 ≤ B * T := by linarith
      by_contra hT
      replace hT := not_le.1 hT
      have : B * T < 0 := mul_neg_of_pos_of_neg (by linarith) hT
      linarith
    exact yt_transfer_uniform hL hM hT hB1 hB4 hn μ hμ Kc

/-- Centred uniform samples satisfy the robust-program regime `yeRegime L T B` of group Ye when `1 ≤ L`, `2 ≤ T`,
`8 L (1 + T)² ≤ B` and `n ≤ 2 B T + 1` (all samples lie in `[-T, T]`). -/
theorem za_yeRegime_uniform {n : ℕ} {L T B : ℝ} (hL : 1 ≤ L) (hT : 2 ≤ T)
    (hB : 8 * L * (1 + T) ^ 2 ≤ B) (hn : (n : ℝ) ≤ 2 * B * T + 1) :
    yeRegime L T B (ytUniform n B) := by
  have h9 : (9 : ℝ) ≤ (1 + T) ^ 2 := by nlinarith
  have hB0 : 0 < B := by nlinarith
  refine ⟨hL, hT, hB, fun j => ?_, -(((n : ℝ) - 1) / (2 * B)), fun j : Fin n => ((j : ℕ) : ℤ),
    yt_fin_cast_injective n, fun j => ?_⟩
  · have h := ytUniform_bound (T := 2 * T) hB0 (by linarith) j
    linarith
  · rw [ytUniform_eq n hB0.ne']
    rfl

/-- The common regime `ZaRegime` implies the sampling hypotheses of all four Za headlines: the Yt guard with
`n ≤ B T + 1`, the Yu sample count `B T ≤ 2 n`, and the Ye guard with `n ≤ 2 B T + 1`. -/
theorem za_regime_hyps {L T B : ℝ} {n : ℕ} (h : ZaRegime L T B n) :
    (1 ≤ B ∧ 4 * L * (1 + T) ^ 2 ≤ B ∧ (n : ℝ) ≤ B * T + 1 ∧ B * T ≤ 2 * n) ∧
      (1 ≤ L ∧ 2 ≤ T ∧ 8 * L * (1 + T) ^ 2 ≤ B ∧ (n : ℝ) ≤ 2 * B * T + 1) := by
  obtain ⟨hL, hT, hB, hn, hnB⟩ := h
  have h9 : (9 : ℝ) ≤ (1 + T) ^ 2 := by nlinarith
  have hLT : 0 ≤ L * (1 + T) ^ 2 := by positivity
  have hB1 : 1 ≤ B := by nlinarith
  have hBT : 0 ≤ B * T := by positivity
  exact ⟨⟨hB1, by linarith, hn, hnB⟩, ⟨hL, hT, hB, by linarith⟩⟩

/-- **Non-vacuity of the hypotheses of `za_exponent_exact`**: for every `C₁ > 0`, every `L` and every `D ≥ 1`, the
span `T = C₁ D² log D`, the rate `B = max 1 (4L) (1 + T)²` and `n = ⌊B T⌋₊ + 1` samples meet the window
`C₁ D² log D ≤ T ≤ 2 C₁ D² log D`, the guard `1 ≤ B`, `4 L (1 + T)² ≤ B` and `B T ≤ 2 n ≤ 2 (B T + 1)`. -/
theorem za_window_nonvacuous (L : ℝ) {C₁ D : ℝ} (hC : 0 < C₁) (hD : 1 ≤ D) :
    ∃ (T B : ℝ) (n : ℕ), T = C₁ * D ^ 2 * Real.log D ∧ B = max 1 (4 * L) * (1 + T) ^ 2 ∧
      n = ⌊B * T⌋₊ + 1 ∧
      C₁ * D ^ 2 * Real.log D ≤ T ∧ T ≤ 2 * C₁ * D ^ 2 * Real.log D ∧
      1 ≤ B ∧ 4 * L * (1 + T) ^ 2 ≤ B ∧ (n : ℝ) ≤ B * T + 1 ∧ B * T ≤ 2 * n := by
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD
  have hT0 : 0 ≤ C₁ * D ^ 2 * Real.log D := by positivity
  set T := C₁ * D ^ 2 * Real.log D with hTdef
  set B := max 1 (4 * L) * (1 + T) ^ 2 with hBdef
  have hsq : 1 ≤ (1 + T) ^ 2 := by nlinarith
  have hsq0 : 0 ≤ (1 + T) ^ 2 := by positivity
  have hB1 : 1 ≤ B := by
    have : 1 * (1 + T) ^ 2 ≤ max 1 (4 * L) * (1 + T) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hsq0
    linarith
  have hB4 : 4 * L * (1 + T) ^ 2 ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) hsq0
  have hBT : 0 ≤ B * T := mul_nonneg (by linarith) hT0
  have hfl : ((⌊B * T⌋₊ : ℕ) : ℝ) ≤ B * T := Nat.floor_le hBT
  have hlt : B * T < ((⌊B * T⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨T, B, ⌊B * T⌋₊ + 1, rfl, rfl, rfl, le_rfl, by linarith, hB1, hB4, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-- **Non-vacuity of the common regime in the critical window**: for `1 ≤ L`, `C₁ > 0` and `D ≥ max 3 (2/C₁)`, the
span `T = C₁ D² log D`, the rate `B = 8 L (1 + T)²` and `n = ⌊B T⌋₊ + 1` satisfy the window
`C₁ D² log D ≤ T ≤ 2 C₁ D² log D` and `ZaRegime L T B n`. -/
theorem za_regime_nonvacuous {L C₁ D : ℝ} (hL : 1 ≤ L) (hC : 0 < C₁) (hD3 : 3 ≤ D) (hDC : 2 / C₁ ≤ D) :
    ∃ (T B : ℝ) (n : ℕ), T = C₁ * D ^ 2 * Real.log D ∧ B = 8 * L * (1 + T) ^ 2 ∧ n = ⌊B * T⌋₊ + 1 ∧
      C₁ * D ^ 2 * Real.log D ≤ T ∧ T ≤ 2 * C₁ * D ^ 2 * Real.log D ∧ ZaRegime L T B n := by
  have hlog : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hT2 : 2 ≤ C₁ * D ^ 2 * Real.log D := by
    have h1 : 2 ≤ C₁ * D := by
      have := (div_le_iff₀ hC).1 hDC
      linarith
    have h2 : C₁ * D ≤ C₁ * D ^ 2 := by
      have : D ≤ D ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hC.le
    have h3 : C₁ * D ^ 2 ≤ C₁ * D ^ 2 * Real.log D := by
      have : 0 ≤ C₁ * D ^ 2 := by positivity
      nlinarith
    linarith
  set T := C₁ * D ^ 2 * Real.log D with hTdef
  set B := 8 * L * (1 + T) ^ 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hBT : 0 ≤ B * T := mul_nonneg hB0 (by linarith)
  have hfl : ((⌊B * T⌋₊ : ℕ) : ℝ) ≤ B * T := Nat.floor_le hBT
  have hlt : B * T < ((⌊B * T⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨T, B, ⌊B * T⌋₊ + 1, rfl, rfl, rfl, le_rfl, by linarith, hL, hT2, le_rfl, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

end GwExponent.Algebra
