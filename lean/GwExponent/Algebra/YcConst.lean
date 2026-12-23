-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcDefs

/-!
# Yc package `YcConst`: cancellation of the powers of `R` and `δ` (exponent arithmetic per `k`)

With `D₁ = ycN1 · ycD k R δ` (class density, `L²` test) and `D₂ = ycN2 · ycD k R δ · ycV k R δ` (pair density,
`L⁴` test), `θ = 2 - k/3`, `q = 12/k`, the class constant `D₁^{(1-θ)q/2} D₂^{θq/4}` is bounded independently of
`R > 0` and `0 < δ ≤ 1/2`:
* `yc_const3`: `k = 3` (`θ = 1`, exponents `0, 1`): `D₂ = 72 ycN2` exactly.
* `yc_const4`: `k = 4` (exponents `1/2, 1/2`): `D₁ D₂ = 632448 ycN2` exactly.
* `yc_const5`: `k = 5` (exponents `4/5, 1/5`): `D₁^{4/5} D₂^{1/5} ≤ 61000 + 32000 ycN2`
  (`D₁ = 61000/R`, `D₂ = 32000 ycN2 R⁴ δ³`; the `R` powers cancel, `δ^{3/5} ≤ 1`).
* `yc_exponents`: the values of `(1-θ)q/2`, `θq/4` for `k = 3, 4, 5` and `1/q = (1-θ)/2 + θ/4`, `0 ≤ θ ≤ 1`.
* `yc_const_bound`: in `ℝ≥0∞`, `ofReal(D₁)^{(1-θ)q/2} · ofReal(D₂)^{θq/4} ≤ ofReal ycKcls` for `k ∈ {3, 4, 5}`.

Source: architect plan step 3 and the design report sect. 1 item 2 ("the δ powers cancel"). Checked by hand:
`72 N₂`, `√(632448 N₂) ≈ 8.3·10⁵`, `61000^{4/5}(32000 N₂)^{1/5} ≈ 8.4·10⁵`, all `≤ ycKcls = 1.1·10¹²`. (careful `Real.rpow` bookkeeping).

Proof plan:
* `yc_const3`: `unfold ycD ycV`; `rw [if_neg (by norm_num)]`; `norm_num`; `R ^ ((3:ℝ) - 6) = (R ^ 3)⁻¹`
  (`Real.rpow_neg`, `Real.rpow_natCast`; `(3:ℝ) - 6 = -(3:ℕ)` by `norm_num`); `field_simp`; `ring`.
* `yc_const4`: same with `R ^ ((4:ℝ) - 6) = (R ^ 2)⁻¹`; `field_simp`; `ring` (`ycN1 = 61`).
* `yc_const5`: `unfold ycD ycV ycN1`, `if_pos rfl`, `norm_num`. Write `D₁ = 61000 * R⁻¹`, `D₂ = (32000 ycN2 δ³) * R ^ 4`.
  `Real.mul_rpow` (nonneg factors), `Real.inv_rpow`, `(R^4)^{1/5} = R^{4/5}` (`← Real.rpow_natCast`, `← Real.rpow_mul`),
  `(R^{4/5})⁻¹ R^{4/5} = 1` (`inv_mul_cancel₀`, `Real.rpow_pos_of_pos`). Remaining `61000^{4/5} (32000 ycN2 δ³)^{1/5}
  ≤ (4/5)·61000 + (1/5)·32000 ycN2 δ³` by `Real.geom_mean_le_arith_mean2_weighted` (weights `4/5 + 1/5 = 1`), and
  `δ³ ≤ 1` (`pow_le_one₀`), `linarith`/`nlinarith` with `ycN2 = 1100000`.
* `yc_exponents`: `unfold ycTheta; interval_cases k <;> norm_num`.
* `yc_const_bound`: `interval_cases k`, then:
  `k = 3`: exponents `0` and `1` (`yc_exponents`, `norm_num [ycTheta]`), `ENNReal.rpow_zero`, `ENNReal.rpow_one`,
  `one_mul`, `yc_const3`, `ENNReal.ofReal_le_ofReal` (`72 ycN2 ≤ ycKcls`, `norm_num [ycKcls, ycN2]`).
  `k = 4`: `ENNReal.ofReal_rpow_of_nonneg` (both bases `≥ 0`: `ycN1, ycN2 ≥ 0`, `ycD ≥ 0` for `R, δ > 0` by `unfold ycD;
  positivity`, `ycV ≥ 0`), `← ENNReal.ofReal_mul`, `← Real.mul_rpow`, `yc_const4`, then `x^{1/2} ≤ x` for `x ≥ 1`
  (`Real.rpow_le_self_of_one_le`-style: `Real.rpow_le_rpow_of_exponent_le` with `x ≥ 1`, `Real.rpow_one`), and
  `632448 ycN2 ≤ ycKcls`.
  `k = 5`: `ENNReal.ofReal_rpow_of_nonneg`, `← ENNReal.ofReal_mul`, `yc_const5`, `61000 + 32000 ycN2 ≤ ycKcls`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_const3 {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) : ycN2 * ycD 3 R δ * ycV 3 R δ = 72 * ycN2 := by
  unfold ycD ycV
  rw [if_neg (by norm_num)]
  have h : R ^ (((3:ℕ):ℝ) - 6) = (R ^ 3)⁻¹ := by
    rw [show ((3:ℕ):ℝ) - 6 = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [h]
  field_simp
  ring

theorem yc_const4 {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    (ycN1 * ycD 4 R δ) * (ycN2 * ycD 4 R δ * ycV 4 R δ) = 632448 * ycN2 := by
  unfold ycD ycV ycN1
  rw [if_neg (by norm_num)]
  have h : R ^ (((4:ℕ):ℝ) - 6) = (R ^ 2)⁻¹ := by
    rw [show ((4:ℕ):ℝ) - 6 = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [h]
  field_simp
  ring

theorem yc_const5 {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (ycN1 * ycD 5 R δ) ^ ((4 : ℝ) / 5) * (ycN2 * ycD 5 R δ * ycV 5 R δ) ^ ((1 : ℝ) / 5) ≤
      61000 + 32000 * ycN2 := by
  have hN2 : (0 : ℝ) ≤ ycN2 := by norm_num [ycN2]
  have hD : ycD 5 R δ = 1000 / R := by unfold ycD; rw [if_pos rfl]
  have hV : ycV 5 R δ = 32 * R ^ 5 * δ ^ 3 := by unfold ycV; norm_num
  have h1 : ycN1 * ycD 5 R δ = 61000 * R⁻¹ := by rw [hD, ycN1]; ring
  have h2 : ycN2 * ycD 5 R δ * ycV 5 R δ = (32000 * ycN2 * δ ^ 3) * R ^ 4 := by
    rw [hD, hV]; field_simp; ring
  have hA0 : 0 ≤ 32000 * ycN2 * δ ^ 3 := by positivity
  have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
  have hA1 : 32000 * ycN2 * δ ^ 3 ≤ 32000 * ycN2 := by
    nlinarith [mul_le_mul_of_nonneg_left hδ3 (by linarith : (0 : ℝ) ≤ 32000 * ycN2)]
  rw [h1, h2, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hA0 (by positivity)]
  have hR4 : (R ^ 4 : ℝ) ^ ((1 : ℝ) / 5) = R ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
  have hRinv : (R⁻¹) ^ ((4 : ℝ) / 5) = (R ^ ((4 : ℝ) / 5))⁻¹ := Real.inv_rpow hR.le _
  have hpos : 0 < R ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hR _
  rw [hR4, hRinv]
  have key : (61000 : ℝ) ^ ((4 : ℝ) / 5) * (R ^ ((4 : ℝ) / 5))⁻¹ *
      ((32000 * ycN2 * δ ^ 3) ^ ((1 : ℝ) / 5) * R ^ ((4 : ℝ) / 5)) =
      (61000 : ℝ) ^ ((4 : ℝ) / 5) * (32000 * ycN2 * δ ^ 3) ^ ((1 : ℝ) / 5) := by
    field_simp
  rw [key]
  have gm := Real.geom_mean_le_arith_mean2_weighted (w₁ := (4 : ℝ) / 5) (w₂ := (1 : ℝ) / 5)
    (p₁ := 61000) (p₂ := 32000 * ycN2 * δ ^ 3) (by norm_num) (by norm_num) (by norm_num) hA0
    (by norm_num)
  linarith [hA1, gm]

theorem yc_exponents {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) :
    0 ≤ ycTheta k ∧ ycTheta k ≤ 1 ∧ 1 / ((12 : ℝ) / k) = (1 - ycTheta k) / 2 + ycTheta k / 4 ∧
    ((k = 3 → (1 - ycTheta k) * ((12 : ℝ) / k) / 2 = 0 ∧ ycTheta k * ((12 : ℝ) / k) / 4 = 1) ∧
     (k = 4 → (1 - ycTheta k) * ((12 : ℝ) / k) / 2 = 1 / 2 ∧ ycTheta k * ((12 : ℝ) / k) / 4 = 1 / 2) ∧
     (k = 5 → (1 - ycTheta k) * ((12 : ℝ) / k) / 2 = 4 / 5 ∧ ycTheta k * ((12 : ℝ) / k) / 4 = 1 / 5)) := by
  unfold ycTheta
  interval_cases k <;> norm_num

theorem yc_const_bound {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) :
    ENNReal.ofReal (ycN1 * ycD k R δ) ^ ((1 - ycTheta k) * ((12 : ℝ) / k) / 2) *
        ENNReal.ofReal (ycN2 * ycD k R δ * ycV k R δ) ^ (ycTheta k * ((12 : ℝ) / k) / 4) ≤
      ENNReal.ofReal ycKcls := by
  obtain ⟨-, -, -, h3, h4, h5⟩ := yc_exponents hk3 hk5
  have hN1 : (0 : ℝ) ≤ ycN1 := by norm_num [ycN1]
  have hN2 : (0 : ℝ) ≤ ycN2 := by norm_num [ycN2]
  have hDnn : 0 ≤ ycD k R δ := by
    unfold ycD; split_ifs <;> positivity
  have hVnn : 0 ≤ ycV k R δ := by unfold ycV; positivity
  have hA : 0 ≤ ycN1 * ycD k R δ := mul_nonneg hN1 hDnn
  have hB : 0 ≤ ycN2 * ycD k R δ * ycV k R δ := mul_nonneg (mul_nonneg hN2 hDnn) hVnn
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl
  · rw [(h3 rfl).1, (h3 rfl).2, ENNReal.rpow_zero, ENNReal.rpow_one, one_mul,
      yc_const3 hR hδ]
    apply ENNReal.ofReal_le_ofReal
    norm_num [ycKcls, ycN2]
  · rw [(h4 rfl).1, (h4 rfl).2, ENNReal.ofReal_rpow_of_nonneg hA (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hB (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow hA hB, yc_const4 hR hδ]
    apply ENNReal.ofReal_le_ofReal
    have hx : (1 : ℝ) ≤ 632448 * ycN2 := by norm_num [ycN2]
    calc (632448 * ycN2) ^ ((1 : ℝ) / 2) ≤ (632448 * ycN2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = 632448 * ycN2 := Real.rpow_one _
      _ ≤ ycKcls := by norm_num [ycKcls, ycN2]
  · rw [(h5 rfl).1, (h5 rfl).2, ENNReal.ofReal_rpow_of_nonneg hA (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hB (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := yc_const5 hR hδ hδ2
    have hK : (61000 : ℝ) + 32000 * ycN2 ≤ ycKcls := by norm_num [ycKcls, ycN2]
    linarith

end GwExponent.Algebra
