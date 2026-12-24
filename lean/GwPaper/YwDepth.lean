-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwCrit
import GwExponent.Algebra.YoDefs

/-!
# Yw: the depth of the GW problem reached from the Boolean problem (package)

On the critical family `m = critM τ₀ D`, the Boolean problem at sign amplitude `h = (log n)^a` (`a > 1/2`) corresponds
(through the sign map, Gaussian amplitude `√(π/2) h`) to the GW problem at span `m` and depth
`D' = √κ √m/(√(π/2) h)`, and `D^{1-ε} ≤ D' ≤ D` for all large `D`: only a polylogarithmic factor in depth is lost.

Proof plan. `gwAmp m D' κ = √κ √m / D' = √(π/2) h` (`field_simp`; `h > 0`, `m ≥ 1`). From `yw_crit_asymp`:
`hG² = κ m/D² ∈ [κ τ₀ log D, κ(τ₀ log D + 1)]` and `D⁶ ≤ n ≤ D⁷`, so `6 log D ≤ log n ≤ 7 log D`.
`D' = D · hG/(√(π/2) h)`. Upper: `hG ≤ √(κ(τ₀+1) log D) ≤ √(π/2) (6 log D)^a ≤ √(π/2) h` for large `D` (`a > 1/2`).
Lower: `hG/(√(π/2) h) ≥ √(κ τ₀ log D)/(√(π/2)(7 log D)^a) ≥ D^{-ε}` for large `D` (`(log D)^k/D^ε → 0`:
`isLittleO_log_rpow_rpow_atTop`), then `Real.rpow_sub`, `Real.rpow_one`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

theorem yw_depth {τ₀ κ a ε : ℝ} (hτ : 0 < τ₀) (hκ : 0 < κ) (ha : 1 / 2 < a) (hε : 0 < ε) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      gwAmp (critM τ₀ D)
          (Real.sqrt κ * Real.sqrt (critM τ₀ D) / (Real.sqrt (Real.pi / 2) * yoH a (critM τ₀ D))) κ =
        Real.sqrt (Real.pi / 2) * yoH a (critM τ₀ D) ∧
      D ^ (1 - ε) ≤ Real.sqrt κ * Real.sqrt (critM τ₀ D) / (Real.sqrt (Real.pi / 2) * yoH a (critM τ₀ D)) ∧
      Real.sqrt κ * Real.sqrt (critM τ₀ D) / (Real.sqrt (Real.pi / 2) * yoH a (critM τ₀ D)) ≤ D := by
  have h2a : (0:ℝ) < 2 * a - 1 := by linarith
  set s : ℝ := Real.sqrt (Real.pi / 2) with hs
  have hspos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
  set g : ℝ := Real.sqrt (κ * τ₀) with hg
  have hgpos : 0 < g := Real.sqrt_pos.2 (by positivity)
  have hg2 : g ^ 2 = κ * τ₀ := Real.sq_sqrt (by positivity)
  obtain ⟨Dc, hDc1, hDc⟩ := yw_crit_asymp hτ hκ (ε := 1) one_pos
  set c : ℝ := g / (s * 7 ^ a) with hc
  have hcpos : 0 < c := by positivity
  have hlit := (isLittleO_log_rpow_rpow_atTop a hε).def hcpos
  have hev : ∀ᶠ D : ℝ in atTop, ‖Real.log D ^ a‖ ≤ c * ‖D ^ ε‖ := hlit
  set K : ℝ := κ * (τ₀ + 1) * 2 / Real.pi with hK
  have hKev : ∀ᶠ D : ℝ in atTop, K ≤ Real.log D ^ (2 * a - 1) :=
    ((tendsto_rpow_atTop h2a).comp Real.tendsto_log_atTop).eventually_ge_atTop K
  have hall := (hev.and hKev).and (eventually_ge_atTop (max Dc (Real.exp 1)))
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 hall
  refine ⟨max D₁ (max Dc (Real.exp 1)), le_trans hDc1 (le_trans (le_max_left Dc (Real.exp 1))
    (le_max_right D₁ _)), ?_⟩
  intro D hD
  obtain ⟨⟨hl, hKl⟩, hDm⟩ := hD₁ D (le_trans (le_max_left _ _) hD)
  have hDm' : max Dc (Real.exp 1) ≤ D := le_trans (le_max_right _ _) hD
  have hDc' : Dc ≤ D := le_trans (le_max_left _ _) hDm'
  have hDe : Real.exp 1 ≤ D := le_trans (le_max_right _ _) hDm'
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 1) hDe
  have hD1 : 1 ≤ D := le_trans (Real.one_le_exp (by norm_num)) hDe
  obtain ⟨hm1, hn1, hn2, hG1, hG2⟩ := hDc D hDc'
  set m : ℕ := critM τ₀ D with hm
  set ℓ : ℝ := Real.log D with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hDe
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  have hn7 : (m:ℝ) ^ 3 ≤ D ^ 7 := by
    have : D ^ ((6:ℝ) + 1) = D ^ 7 := by
      rw [show ((6:ℝ) + 1) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [← this]; exact hn2
  have hnpos : (0:ℝ) < (m:ℝ) ^ 3 := by positivity
  have hlo : 6 * ℓ ≤ Real.log ((m:ℝ) ^ 3) := by
    have := Real.log_le_log (by positivity) hn1
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hhi : Real.log ((m:ℝ) ^ 3) ≤ 7 * ℓ := by
    have := Real.log_le_log hnpos hn7
    rw [Real.log_pow D 7] at this
    push_cast at this
    linarith
  have hlogpos : 0 < Real.log ((m:ℝ) ^ 3) := by linarith
  set h : ℝ := yoH a m with hh
  have hhdef : h = Real.log ((m:ℝ) ^ 3) ^ a := rfl
  have hhpos : 0 < h := by rw [hhdef]; exact Real.rpow_pos_of_pos hlogpos a
  have hh_lo : ℓ ^ a ≤ h := by
    rw [hhdef]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hh_hi : h ≤ 7 ^ a * ℓ ^ a := by
    rw [hhdef, ← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow hlogpos.le hhi (by linarith)
  set X : ℝ := Real.sqrt κ * Real.sqrt m with hX
  have hXpos : 0 < X := by positivity
  have hGdef : gwAmp m D κ = X / D := rfl
  have hXG : X = gwAmp m D κ * D := by rw [hGdef]; field_simp
  have hGpos : 0 < gwAmp m D κ := by rw [hGdef]; positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold gwAmp
    field_simp
    exact hX.symm
  · -- lower bound
    have hgG : g ≤ gwAmp m D κ := by
      rw [← pow_le_pow_iff_left₀ hgpos.le hGpos.le (two_ne_zero)]
      rw [hg2]
      have : κ * τ₀ ≤ κ * τ₀ * ℓ := by
        have := mul_le_mul_of_nonneg_left hℓ1 (by positivity : 0 ≤ κ * τ₀)
        linarith
      linarith
    have hshD : s * h ≤ g * D ^ ε := by
      have h1 : ℓ ^ a ≤ c * D ^ ε := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
          Real.norm_of_nonneg (Real.rpow_nonneg hDpos.le _)] at hl
        exact hl
      have h2 : s * h ≤ s * (7 ^ a * (c * D ^ ε)) := by
        apply mul_le_mul_of_nonneg_left _ hspos.le
        calc h ≤ 7 ^ a * ℓ ^ a := hh_hi
          _ ≤ 7 ^ a * (c * D ^ ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
      calc s * h ≤ s * (7 ^ a * (c * D ^ ε)) := h2
        _ = g * D ^ ε := by rw [hc]; field_simp
    rw [Real.rpow_sub hDpos, Real.rpow_one, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    rw [hXG]
    have h3 : D * (s * h) ≤ D * (g * D ^ ε) := mul_le_mul_of_nonneg_left hshD hDpos.le
    have h4 : g * D ≤ gwAmp m D κ * D := mul_le_mul_of_nonneg_right hgG hDpos.le
    have h5 : D * (g * D ^ ε) = g * D * D ^ ε := by ring
    nlinarith [Real.rpow_pos_of_pos hDpos ε]
  · -- upper bound
    have hGs : gwAmp m D κ ≤ s * h := by
      rw [← pow_le_pow_iff_left₀ hGpos.le (by positivity) (two_ne_zero)]
      have e1 : ℓ ^ (2 * a) = ℓ * ℓ ^ (2 * a - 1) := by
        rw [← Real.rpow_one_add' (by linarith) (by linarith)]; ring_nf
      have e2 : (ℓ ^ a) ^ 2 = ℓ ^ (2 * a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
      have h1 : (ℓ ^ a) ^ 2 ≤ h ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hh_lo 2
      have h2 : ℓ * K ≤ (ℓ ^ a) ^ 2 := by
        rw [e2, e1]; exact mul_le_mul_of_nonneg_left hKl (by linarith)
      have h3 : (s * h) ^ 2 = Real.pi / 2 * h ^ 2 := by rw [mul_pow, hs2]
      have h4 : Real.pi / 2 * (ℓ * K) = ℓ * (κ * (τ₀ + 1)) := by
        rw [hK]; field_simp
      have h5 : Real.pi / 2 * (ℓ * K) ≤ Real.pi / 2 * h ^ 2 :=
        mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
      have : κ * (τ₀ * ℓ + 1) ≤ ℓ * (κ * (τ₀ + 1)) := by nlinarith [mul_pos hκ hτ]
      linarith
    rw [div_le_iff₀ (by positivity), hXG]
    have := mul_le_mul_of_nonneg_right hGs hDpos.le
    nlinarith

end GwPaper.Yw
