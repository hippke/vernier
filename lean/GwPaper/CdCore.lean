-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdMainPt
import GwPaper.CdWhiten
import GwPaper.CdNorm

/-!
# CdCore: the core ball `∫_{cdV ≤ rc²} ‖G‖^{2m} ≤ cdCoreB m` (package)

Plan. Pointwise `(‖cdG y‖₊ : ℝ≥0∞)^(2m) = ofReal ((‖cdG y‖²)^m) ≤ ofReal (cdP (cdV y) ^ m)` (`cd_normSq_le`, `pow_le_pow_left`
with `0 ≤ ‖G‖²`; `ENNReal.ofReal_pow`, `ofReal_norm_eq_coe_nnnorm`); `setLIntegral_mono`; then `cd_whiten` with
`f v = cdP v ^ m` (`cdP v > 0` for all `v`: `1 - v + (81/100) v² = (81/100)(v - 50/81)² + 56/81·…`, positive since
the discriminant `1 - 4·81/100 < 0`; `nlinarith [sq_nonneg (v - 50/81)]`), `r = cdRc`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_P_pos (v : ℝ) : 0 < cdP v := by
  unfold cdP cdQ
  nlinarith [sq_nonneg (v - 50 / 81)]

theorem cd_core_le (m : ℕ) :
    ∫⁻ y in {y : Θ | cdV y ≤ cdRc ^ 2}, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m) ≤ ENNReal.ofReal (cdCoreB m) := by
  have hpt : ∀ y : Θ, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m) ≤ ENNReal.ofReal (cdP (cdV y) ^ m) := by
    intro y
    have e : (‖cdG y‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖cdG y‖ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    have h2 : ‖cdG y‖ ^ (2 * m) = (‖cdG y‖ ^ 2) ^ m := by rw [← pow_mul, mul_comm]
    rw [e, ← ENNReal.ofReal_pow (norm_nonneg _), h2]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (by positivity) (cd_normSq_le y) m
  have hS : MeasurableSet {y : Θ | cdV y ≤ cdRc ^ 2} :=
    measurableSet_le (by unfold cdV; fun_prop) (by fun_prop)
  have hf : Continuous (fun v : ℝ => cdP v ^ m) := by
    unfold cdP cdQ; fun_prop
  have hf0 : ∀ v : ℝ, 0 ≤ cdP v ^ m := fun v => pow_nonneg (cd_P_pos v).le m
  calc ∫⁻ y in {y : Θ | cdV y ≤ cdRc ^ 2}, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m)
      ≤ ∫⁻ y in {y : Θ | cdV y ≤ cdRc ^ 2}, ENNReal.ofReal (cdP (cdV y) ^ m) :=
        setLIntegral_mono' hS (fun y _ => hpt y)
    _ = ENNReal.ofReal (4 * π * cdD0 * ∫ ρ in (0 : ℝ)..cdRc, ρ ^ 2 * cdP (ρ ^ 2) ^ m) :=
        cd_whiten (fun v => cdP v ^ m) hf hf0 cdRc (by unfold cdRc; norm_num)
    _ = ENNReal.ofReal (cdCoreB m) := rfl

end GwPaper.Cr
