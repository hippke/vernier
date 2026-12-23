-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuGrid
import GwExponent.Algebra.YuThr

/-!
# Part Yu, package `YuRegimeSnr`: the span `T ≍ D² log D` meets the signal-to-noise condition

Source: THEOREM.md sect. 8 ("Take T = C D² log D ... Choosing C large gives the required power and size").
For fixed box, `κmin > 0`, `α > 0`, `0 ≤ π < 1` there are `C₁ ≥ 1`, `D₁ ≥ 3` such that for all `D ≥ D₁` and all
`T ∈ [C₁ D² log D, 2 C₁ D² log D]`: `T ≥ 1` and `yuReq α π (yuKbox lo hi · T⁶) ≤ κmin T / (8√2 D²)`.

Statement.
* `yu_regime_snr`.

Proof plan (explicit constants).
* `K = yuKbox lo hi ≥ 1` (`yu_kbox_ge_one`); `t₁ = max 1 (log (4/(1-π)))`; `L₂ = log (2/(1-π)) ≥ 0`;
  `A = 2 (4 (1 + |log (2K/α)|) + 1) + 8 t₁ + 32 L₂ ≥ 0`. Take `C₁ = max 1 (12 (A + 192)/κmin)`, `D₁ = max 3 (2 C₁)`.
* For `D ≥ D₁`: `D > 0`; `log D ≥ 1` (`Real.exp_one_lt_d9`, `Real.add_one_le_exp`/`Real.le_log_iff_exp_le`, `3 ≤ D`);
  `T ≥ C₁ D² log D ≥ 1 · 9 · 1 ≥ 1`.
* `log T ≤ 4 log D`: `Real.log_le_log` with `T ≤ 2C₁ D² log D`; `Real.log_mul`, `Real.log_pow`;
  `log (2C₁) ≤ log D` (`2C₁ ≤ D`), `log (log D) ≤ log D - 1` (`Real.log_le_sub_one_of_pos`).
* `log (2 K T⁶/α) = log (2K/α) + 6 log T` (`Real.log_mul`, `Real.log_div`, `Real.log_pow`, all arguments positive), so
  `max 1 (log (2KT⁶/α)) ≤ 1 + |log (2K/α)| + 24 log D` (`max_le`, `le_abs_self`), hence (unfold `yuReq`, `yuThr`)
  `yuReq ≤ A + 192 log D ≤ (A + 192) log D` (`log D ≥ 1`, `A ≥ 0`).
* `κmin T/(8√2 D²) ≥ κmin C₁ log D / (8√2) ≥ κmin C₁ log D / 12 ≥ (A + 192) log D`
  (`√2 ≤ 3/2` by `Real.sqrt_le_sqrt`/`Real.sqrt_le'` with `2 ≤ (3/2)²`; `div_le_div_iff₀`; `le_max_right`;
  `mul_div_cancel₀`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yu_regime_snr (lo hi : ℝ × ℝ × ℝ) (hlh : lo ≤ hi) {κmin α π : ℝ} (hκ : 0 < κmin)
    (hα : 0 < α) (hπ0 : 0 ≤ π) (hπ : π < 1) :
    ∃ C₁ D₁ : ℝ, 1 ≤ C₁ ∧ 3 ≤ D₁ ∧ ∀ D : ℝ, D₁ ≤ D → ∀ T : ℝ, C₁ * D ^ 2 * Real.log D ≤ T →
      T ≤ 2 * C₁ * D ^ 2 * Real.log D →
      1 ≤ T ∧ yuReq α π (yuKbox lo hi * T ^ 6) ≤ κmin * T / (8 * Real.sqrt 2 * D ^ 2) := by
  set K := yuKbox lo hi with hKdef
  have hK : 1 ≤ K := yu_kbox_ge_one lo hi hlh
  have hK0 : 0 < K := by linarith
  set t₁ := max 1 (Real.log (4 / (1 - π))) with ht₁
  set L₂ := Real.log (2 / (1 - π)) with hL₂
  have hπ' : 0 < 1 - π := by linarith
  have hL₂0 : 0 ≤ L₂ := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hπ']
    linarith
  set A : ℝ := 2 * (4 * (1 + |Real.log (2 * K / α)|) + 1) + 8 * t₁ + 32 * L₂ with hA
  have ht₁0 : 1 ≤ t₁ := le_max_left _ _
  have hA0 : 0 ≤ A := by
    have := abs_nonneg (Real.log (2 * K / α))
    rw [hA]; nlinarith
  set C₁ : ℝ := max 1 (12 * (A + 192) / κmin) with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_left _ _
  refine ⟨C₁, max 3 (2 * C₁), hC₁1, le_max_left _ _, ?_⟩
  intro D hD T hT1 hT2
  have hD3 : 3 ≤ D := le_trans (le_max_left _ _) hD
  have hD2C : 2 * C₁ ≤ D := le_trans (le_max_right _ _) hD
  have hD0 : 0 < D := by linarith
  -- `log D ≥ 1`
  have hlogD : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le hD0]
    have := Real.exp_one_lt_d9
    linarith
  have hDsq : 9 ≤ D ^ 2 := by nlinarith
  have hTge : C₁ * D ^ 2 * Real.log D ≤ T := hT1
  have hT1' : 1 ≤ T := by
    have : 1 ≤ C₁ * D ^ 2 * Real.log D := by
      have h1 : 1 ≤ C₁ * D ^ 2 := by nlinarith
      nlinarith
    linarith
  refine ⟨hT1', ?_⟩
  have hT0 : 0 < T := by linarith
  -- `T ≤ D ^ 4`, hence `log T ≤ 4 log D`
  have hlogle : Real.log D ≤ D := by
    have := Real.log_le_sub_one_of_pos hD0
    linarith
  have hTD : T ≤ D ^ 4 := by
    have h1 : 2 * C₁ * D ^ 2 * Real.log D ≤ D * D ^ 2 * D := by
      have hC : 2 * C₁ * D ^ 2 ≤ D * D ^ 2 := by nlinarith
      calc 2 * C₁ * D ^ 2 * Real.log D ≤ D * D ^ 2 * Real.log D :=
            mul_le_mul_of_nonneg_right hC (by linarith)
        _ ≤ D * D ^ 2 * D := mul_le_mul_of_nonneg_left hlogle (by positivity)
    calc T ≤ 2 * C₁ * D ^ 2 * Real.log D := hT2
      _ ≤ D * D ^ 2 * D := h1
      _ = D ^ 4 := by ring
  have hlogT : Real.log T ≤ 4 * Real.log D := by
    have := Real.log_le_log hT0 hTD
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  -- the logarithm in the threshold
  have hlogN : Real.log (2 * (K * T ^ 6) / α) ≤ |Real.log (2 * K / α)| + 24 * Real.log D := by
    have heq : 2 * (K * T ^ 6) / α = (2 * K / α) * T ^ 6 := by ring
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := le_abs_self (Real.log (2 * K / α))
    push_cast
    linarith
  have hmax : max 1 (Real.log (2 * (K * T ^ 6) / α)) ≤
      1 + |Real.log (2 * K / α)| + 24 * Real.log D := by
    apply max_le
    · have := abs_nonneg (Real.log (2 * K / α)); linarith
    · have := abs_nonneg (Real.log (2 * K / α)); linarith
  have hreq : yuReq α π (K * T ^ 6) ≤ (A + 192) * Real.log D := by
    unfold yuReq yuThr
    rw [← ht₁, ← hL₂]
    have : 2 * (4 * max 1 (Real.log (2 * (K * T ^ 6) / α)) + 1) + 8 * t₁ + 32 * L₂ ≤
        A + 192 * Real.log D := by
      rw [hA]; nlinarith
    nlinarith
  -- the right-hand side
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hκC : 12 * (A + 192) ≤ κmin * C₁ := by
    have h := le_max_right 1 (12 * (A + 192) / κmin)
    rw [← hC₁, div_le_iff₀ hκ] at h
    linarith
  have hrhs : (A + 192) * Real.log D ≤ κmin * T / (8 * Real.sqrt 2 * D ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : κmin * (C₁ * D ^ 2 * Real.log D) ≤ κmin * T :=
      mul_le_mul_of_nonneg_left hTge hκ.le
    have h2 : (A + 192) * Real.log D * (8 * Real.sqrt 2 * D ^ 2) ≤
        (A + 192) * Real.log D * (12 * D ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have h3 : (A + 192) * Real.log D * (12 * D ^ 2) ≤ κmin * (C₁ * D ^ 2 * Real.log D) := by
      have : 0 ≤ D ^ 2 * Real.log D := by positivity
      nlinarith
    linarith
  exact le_trans hreq hrhs

end GwExponent.Algebra
