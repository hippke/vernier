-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdCore
import GwPaper.CdOutSup

/-!
# CdSplit: core/outside split and the sup extrapolation in `m` (package)

Plan.
* `cd_J_split`: `cdJ m = ∫⁻_{cdV ≤ rc²} + ∫⁻_{cdOut}` (`lintegral_add_compl`; `{cdV ≤ rc²}ᶜ = cdOut` by `ext; simp [cdOut, not_le]`;
  measurability: `cdV` continuous, `measurableSet_le`), then `cd_core_le`.
* `cd_out_extrap`: on `cdOut`, `‖G‖₊^{2m} = ‖G‖₊^{2(m-k)} ‖G‖₊^{2k} ≤ ofReal (Shat^{2(m-k)}) ‖G‖₊^{2k}` (`cd_out_sup`,
  `pow_le_pow_left`, `ENNReal.ofReal_pow`, `pow_add` with `2m = 2(m-k) + 2k`), `setLIntegral_mono`, `lintegral_const_mul`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_J_split (m : ℕ) :
    cdJ m ≤ ENNReal.ofReal (cdCoreB m) + ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m) := by
  have hS : MeasurableSet {y : Θ | cdV y ≤ cdRc ^ 2} :=
    measurableSet_le (by unfold cdV; fun_prop) (by fun_prop)
  have hc : {y : Θ | cdV y ≤ cdRc ^ 2}ᶜ = cdOut := by
    ext y
    simp [cdOut, not_le]
  unfold cdJ
  rw [← lintegral_add_compl _ hS, hc]
  exact add_le_add (cd_core_le m) le_rfl

theorem cd_out_extrap (m k : ℕ) (hk : k ≤ m) :
    ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m) ≤
      ENNReal.ofReal (cdShat ^ (2 * (m - k))) * ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * k) := by
  have hO : MeasurableSet cdOut := by
    show MeasurableSet {y : Θ | cdRc ^ 2 < cdV y}
    exact measurableSet_lt measurable_const (by unfold cdV; fun_prop)
  have hpt : ∀ y ∈ cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m) ≤
      ENNReal.ofReal (cdShat ^ (2 * (m - k))) * (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * k) := by
    intro y hy
    have hG : ‖cdG y‖ ≤ cdShat := cd_out_sup y hy
    have e : (‖cdG y‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖cdG y‖ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    have h2m : 2 * m = 2 * (m - k) + 2 * k := by omega
    have h1 : (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * (m - k)) ≤ ENNReal.ofReal (cdShat ^ (2 * (m - k))) := by
      rw [e, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hG _)
    rw [h2m, pow_add]
    exact mul_le_mul' h1 le_rfl
  calc ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m)
      ≤ ∫⁻ y in cdOut, ENNReal.ofReal (cdShat ^ (2 * (m - k))) * (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * k) :=
        setLIntegral_mono' hO hpt
    _ = ENNReal.ofReal (cdShat ^ (2 * (m - k))) * ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * k) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end GwPaper.Cr
