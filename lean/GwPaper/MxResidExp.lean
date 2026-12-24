-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs
import GwPaper.MxFubiniSq

/-!
# MxResidExp — expected least-squares residual of a process with covariance K (target 5)

**Statement.** Under the hypotheses of `MxFubiniSq`,
`E lsResid(φ) = ∫₀¹ K(t,t) - ∫₀¹∫₀¹ K - 3 ∫₀¹∫₀¹ (2s-1)(2t-1) K`; for `K = ibK` the right side is `c1Expr`.

**Proof plan.** Unfold `lsResid`; `∫ t, φ t = ∫ t, 1 * φ t` (`one_mul`); `integral_sub`, `integral_const_mul` with the
three integrability facts of `mx_expect_int_sq`, `mx_expect_sq_int (f := 1)` and `(f := fun t => 2t - 1)`
(`continuous_const`, `fun_prop`); rewrite the three expectations; simplify `1 * 1 * K = K` and
`(2s-1)(2t-1) K` (`ring_nf` under `intervalIntegral.integral_congr`). `mx_expected_lsResid_ibK`: specialise and
`rfl`/unfold `c1Expr`.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem mx_expected_lsResid (φ : Ω → ℝ → ℝ) (hmeas : Measurable (Function.uncurry φ))
    (hcont : ∀ ω, Continuous (φ ω))
    (hint : Integrable (fun p : Ω × ℝ => φ p.1 p.2 ^ 2) (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (K : ℝ → ℝ → ℝ) (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, φ ω s * φ ω t ∂P = K s t) :
    ∫ ω, lsResid (φ ω) ∂P =
      (∫ t in (0 : ℝ)..1, K t t) - (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, K s t)
        - 3 * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (2 * s - 1) * (2 * t - 1) * K s t := by
  obtain ⟨hA, hA'⟩ := mx_expect_int_sq φ hmeas hcont hint K hK
  obtain ⟨hB, hB'⟩ := mx_expect_sq_int φ hmeas hcont hint K hK (fun _ => 1) continuous_const
  obtain ⟨hC, hC'⟩ := mx_expect_sq_int φ hmeas hcont hint K hK (fun t => 2 * t - 1) (by fun_prop)
  have hB2 : Integrable (fun ω => (∫ t in (0 : ℝ)..1, φ ω t) ^ 2) P := by
    simpa only [one_mul] using hB
  have hB3 : ∫ ω, (∫ t in (0 : ℝ)..1, φ ω t) ^ 2 ∂P
      = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, K s t := by
    simpa only [one_mul] using hB'
  have hC2 : ∫ ω, (∫ t in (0 : ℝ)..1, (2 * t - 1) * φ ω t) ^ 2 ∂P
      = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (2 * s - 1) * (2 * t - 1) * K s t := hC'
  have key : ∫ ω, lsResid (φ ω) ∂P = ∫ ω, ((∫ t in (0 : ℝ)..1, φ ω t ^ 2)
      - (∫ t in (0 : ℝ)..1, φ ω t) ^ 2 - 3 * (∫ t in (0 : ℝ)..1, (2 * t - 1) * φ ω t) ^ 2) ∂P :=
    rfl
  have hAB : Integrable (fun ω => (∫ t in (0 : ℝ)..1, φ ω t ^ 2) - (∫ t in (0 : ℝ)..1, φ ω t) ^ 2) P :=
    hA.sub hB2
  have hC3 : Integrable (fun ω => 3 * (∫ t in (0 : ℝ)..1, (2 * t - 1) * φ ω t) ^ 2) P :=
    hC.const_mul 3
  rw [key, integral_sub hAB hC3, integral_sub hA hB2, integral_const_mul, hA', hB3, hC2]

theorem mx_expected_lsResid_ibK (φ : Ω → ℝ → ℝ) (hmeas : Measurable (Function.uncurry φ))
    (hcont : ∀ ω, Continuous (φ ω))
    (hint : Integrable (fun p : Ω × ℝ => φ p.1 p.2 ^ 2) (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, φ ω s * φ ω t ∂P = ibK s t) :
    ∫ ω, lsResid (φ ω) ∂P = c1Expr := by
  exact mx_expected_lsResid φ hmeas hcont hint ibK hK

end GwPaper.Mx
