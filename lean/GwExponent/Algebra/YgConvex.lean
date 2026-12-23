-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDefs

/-!
# Yg package: measure-theoretic glue (continuity of `yeDisc`, power of a finite sum, the source law against the box)

Statements:
* `yg_disc_continuous`: `λ ↦ yeDisc ε t A λ` is continuous.
* `yg_lintegral_sum_rpow`: `∫⁻ ‖∑_{i ∈ s} G i‖ₑ^q dμ ≤ #s^{q-1} ∑_{i ∈ s} ∫⁻ ‖G i‖ₑ^q dμ` for `q ≥ 1`, measurable `G i`.
* `yg_lintegral_le_box`: `μ ≤ M · Leb|_{yeBox L}` ⇒ `∫⁻ g dμ ≤ M ∫⁻_{yeBox L} g`.
Source:, plan item 4 (convexity `|∑_ε x_ε|^q ≤ 2^{l(q-1)} ∑ |x_ε|^q`, `μ ≤ M Leb|box`). Difficulty: easy.

Proof plan.
* `yg_disc_continuous`: unfold `yeDisc`, `yePhase`, `dot3`; `continuous_finset_sum _ fun J _ => continuous_const.mul ?_`;
  `Complex.continuous_exp.comp`, `continuous_const.mul`, `Complex.continuous_ofReal.comp`, and `dot3 λ y` continuous in `λ`
  (`continuous_fst`, `continuous_snd` compositions, `Continuous.add`, `Continuous.mul`; `fun_prop` should do it).
* `yg_lintegral_sum_rpow`: pointwise `‖∑ G i x‖ₑ ≤ ∑ ‖G i x‖ₑ` (`enorm_sum_le` / `eNorm_sum_le`), `ENNReal.rpow_le_rpow`
  (`q ≥ 0`), then `ENNReal.rpow_sum_le_const_mul_sum_rpow (s := s) (hp := hq)`; integrate (`lintegral_mono`),
  `lintegral_const_mul'` (the constant is finite: `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.natCast_ne_top`) and
  `lintegral_finset_sum'` (`AEMeasurable` of `x ↦ ‖G i x‖ₑ ^ q` from `(hG i).eNorm.pow_const q`).
* `yg_lintegral_le_box`: `(lintegral_mono' hμ le_rfl).trans`; `lintegral_smul_measure`, `smul_eq_mul`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The sampled k-fold sum is continuous in the source parameters. -/
theorem yg_disc_continuous {k n : ℕ} (ε : Fin k → Bool) (t : Fin n → ℝ) (A : (Fin k → Fin n) → ℂ) :
    Continuous (yeDisc ε t A) := by
  unfold yeDisc yePhase dot3 yeF
  fun_prop

/-- The `q`-th power of a finite sum, integrated. -/
theorem yg_lintegral_sum_rpow {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι : Type*} (s : Finset ι)
    (G : ι → X → ℂ) (hG : ∀ i, Measurable (G i)) (q : ℝ) (hq : 1 ≤ q) :
    ∫⁻ x, ‖∑ i ∈ s, G i x‖ₑ ^ q ∂μ ≤ (s.card : ℝ≥0∞) ^ (q - 1) * ∑ i ∈ s, ∫⁻ x, ‖G i x‖ₑ ^ q ∂μ := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hc : (s.card : ℝ≥0∞) ^ (q - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  have hpt : ∀ x, ‖∑ i ∈ s, G i x‖ₑ ^ q ≤ (s.card : ℝ≥0∞) ^ (q - 1) * ∑ i ∈ s, ‖G i x‖ₑ ^ q := fun x =>
    (ENNReal.rpow_le_rpow (eNorm_sum_le s (fun i => G i x)) hq0).trans
      (ENNReal.rpow_sum_le_const_mul_sum_rpow s (fun i => ‖G i x‖ₑ) hq)
  calc ∫⁻ x, ‖∑ i ∈ s, G i x‖ₑ ^ q ∂μ
      ≤ ∫⁻ x, (s.card : ℝ≥0∞) ^ (q - 1) * ∑ i ∈ s, ‖G i x‖ₑ ^ q ∂μ := lintegral_mono fun x => hpt x
    _ = (s.card : ℝ≥0∞) ^ (q - 1) * ∫⁻ x, ∑ i ∈ s, ‖G i x‖ₑ ^ q ∂μ := lintegral_const_mul' _ _ hc
    _ = (s.card : ℝ≥0∞) ^ (q - 1) * ∑ i ∈ s, ∫⁻ x, ‖G i x‖ₑ ^ q ∂μ := by
        rw [lintegral_finsetSum' s fun i _ => ((hG i).eNorm.pow_const q).aemeasurable]

/-- A source law with density at most `M` on the box. -/
theorem yg_lintegral_le_box (μ : Measure (ℝ × ℝ × ℝ)) (M L : ℝ)
    (hμ : μ ≤ ENNReal.ofReal M • volume.restrict (yeBox L)) (g : ℝ × ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂μ ≤ ENNReal.ofReal M * ∫⁻ x in yeBox L, g x := by
  calc ∫⁻ x, g x ∂μ ≤ ∫⁻ x, g x ∂(ENNReal.ofReal M • volume.restrict (yeBox L)) :=
        lintegral_mono' hμ le_rfl
    _ = ENNReal.ofReal M * ∫⁻ x in yeBox L, g x := lintegral_smul_measure _ _

end GwExponent.Algebra
