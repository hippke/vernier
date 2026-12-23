-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaDualBound
import GwExponent.Algebra.YaAbsorb
import GwExponent.Algebra.YaCont

/-!
# Part Ya, package YaTrunc: the `L²` bound on balls

Statement (`ya_trunc_bound`): under `hdens`, for measurable `F`, measurable `g ∈ L¹(ν)` and every `n : ℕ`,
`∫⁻ |1_{B_n} E_F g|² ≤ C ∫⁻ |g|² dν`, with `B_n = closedBall 0 n ⊂ ℝ³` (sup norm).
Source: `EXTENSION.md` sect. A. Template: the `key` step of the private `OneSided.core_bound`
(OneSided.lean lines 490-528), with `ψ = halfResponse G ^ 3` replaced by `E_F g` and the AM-GM absorption replaced
by `ya_absorb_sqrt`.

Proof plans. Write `E = yeExtG ν F g`, `φ = (closedBall 0 n).indicator E`, `M = ∫ ‖g‖ dν`.
* `ya_trunc_measurable` (2 lines): `(ya_continuous_extG ν F hF g hg1).measurable.indicator measurableSet_closedBall`.
* `ya_trunc_integrable` (3 lines): `((ya_continuous_extG ..).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall`.
* `ya_trunc_memLp` (8 lines): `rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]`;
  `IsFiniteMeasure (volume.restrict (closedBall 0 n))` from `measure_closedBall_lt_top`;
  `MemLp.of_bound (ya_continuous_extG ..).aestronglyMeasurable M (ae_of_all _ fun l => ya_norm_extG_le ν F g l)`.
* `ya_trunc_ne_top` (8 lines): copy of `hA` in OneSided lines 515-521: `hφ2.eLpNorm_lt_top`,
  `eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero`, `ENNReal.rpow_ofNat`, `ENNReal.pow_ne_top`.
* `ya_trunc_bound` (about 25 lines): pointwise `E λ * conj (φ λ) = ((‖φ λ‖^2 : ℝ) : ℂ)` (case split on
  `λ ∈ closedBall 0 n`: `Set.indicator_of_mem`, `Complex.mul_conj`, `Complex.normSq_eq_norm_sq`; else `Set.indicator_of_notMem`, `simp`);
  `ya_enorm_integral_mul_conj E φ hpt (hφ2.integrable_norm_pow two_ne_zero)` turns the left side of
  `ya_dual_bound ν F hF C hdens g hgm hg1 φ hφm hφ1 hφ2` into `A = ∫⁻ ‖φ‖ₑ²`; then
  `ya_absorb_sqrt A (∫⁻ ‖g‖ₑ² ∂ν) C (ya_trunc_ne_top ..) that` is the claim.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem ya_trunc_measurable {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ)
    (hF : Measurable F) (g : X → ℂ) (hg1 : Integrable g ν) (n : ℕ) :
    Measurable ((Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator (yeExtG ν F g)) := by
  exact (ya_continuous_extG ν F hF g hg1).measurable.indicator measurableSet_closedBall

theorem ya_trunc_integrable {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ)
    (hF : Measurable F) (g : X → ℂ) (hg1 : Integrable g ν) (n : ℕ) :
    Integrable ((Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator (yeExtG ν F g)) := by
  exact ((ya_continuous_extG ν F hF g hg1).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall

theorem ya_trunc_memLp {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ)
    (hF : Measurable F) (g : X → ℂ) (hg1 : Integrable g ν) (n : ℕ) :
    MemLp ((Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator (yeExtG ν F g)) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact MemLp.of_bound (ya_continuous_extG ν F hF g hg1).aestronglyMeasurable (∫ x, ‖g x‖ ∂ν)
    (ae_of_all _ fun l => ya_norm_extG_le ν F g l)

theorem ya_trunc_ne_top {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ)
    (hF : Measurable F) (g : X → ℂ) (hg1 : Integrable g ν) (n : ℕ) :
    ∫⁻ l, ‖(Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator (yeExtG ν F g) l‖ₑ ^ 2 ≠ ⊤ := by
  have h := (ya_trunc_memLp ν F hF g hg1 n).eLpNorm_lt_top
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume)
    (f := (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator (yeExtG ν F g)) (p := 2)
    two_ne_zero (ya_trunc_memLp ν F hF g hg1 n).aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat] at h2
  rw [← h2]
  exact ENNReal.pow_ne_top h.ne

/-- The `L²` density bound on the ball of radius `n`. -/
theorem ya_trunc_bound {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (F : X → ℝ × ℝ × ℝ) (hF : Measurable F) (C : ℝ≥0∞)
    (hdens : ∀ ψ : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable ψ → ∫⁻ x, ψ (F x) ∂ν ≤ C * ∫⁻ y, ψ y)
    (g : X → ℂ) (hgm : Measurable g) (hg1 : Integrable g ν) (n : ℕ) :
    ∫⁻ l, ‖(Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator (yeExtG ν F g) l‖ₑ ^ 2 ≤
      C * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν := by
  set φ := (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator (yeExtG ν F g) with hφdef
  have hpt : ∀ lam, yeExtG ν F g lam * (starRingEnd ℂ) (φ lam) = ((‖φ lam‖ ^ 2 : ℝ) : ℂ) := by
    intro lam
    by_cases h : lam ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) n
    · rw [hφdef, Set.indicator_of_mem h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · rw [hφdef, Set.indicator_of_notMem h]
      simp
  have hmem := ya_trunc_memLp ν F hF g hg1 n
  have hsq := ya_enorm_integral_mul_conj (yeExtG ν F g) φ hpt (hmem.integrable_norm_pow two_ne_zero)
  have hdual := ya_dual_bound ν F hF C hdens g hgm hg1 φ (ya_trunc_measurable ν F hF g hg1 n)
    (ya_trunc_integrable ν F hF g hg1 n) hmem
  rw [hsq] at hdual
  exact ya_absorb_sqrt _ _ _ (ya_trunc_ne_top ν F hF g hg1 n) hdual

end GwExponent.Algebra
