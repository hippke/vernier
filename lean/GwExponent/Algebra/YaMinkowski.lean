-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs

/-!
# Part Ya, package YaMinkowski: Minkowski for a finite sum in `lintegral` form

Statement: for `1 ≤ q` and a.e.-measurable `G c : Z → ℂ`,
`(∫⁻ |∑_{c ∈ s} G_c|^q)^{1/q} ≤ ∑_{c ∈ s} (∫⁻ |G_c|^q)^{1/q}`.
Source: `EXTENSION.md` sect. B2 (recombination of dyadic pieces).

Proof plan (about 10 lines): `have h := eLpNorm'_sum_le (μ := ρ) (f := G) (s := s)
  (fun c _ => (hG c).aestronglyMeasurable) hq` (`MeasureTheory.eLpNorm'_sum_le`, LpSeminorm/TriangleInequality.lean);
`simp only [eLpNorm'_eq_lintegral_eNorm] at h` (definitional: `eLpNorm' f q μ = (∫⁻ ‖f a‖ₑ ^ q ∂μ) ^ (1 / q)`);
`(∑ c ∈ s, G c) z = ∑ c ∈ s, G c z` by `Finset.sum_apply` (`simpa only [Finset.sum_apply] using h`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yaMink_sum_le {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) {ι : Type*} (s : Finset ι)
    (G : ι → Z → ℂ) (hG : ∀ c, AEMeasurable (G c) ρ) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ z, ‖∑ c ∈ s, G c z‖ₑ ^ q ∂ρ) ^ (1 / q) ≤ ∑ c ∈ s, (∫⁻ z, ‖G c z‖ₑ ^ q ∂ρ) ^ (1 / q) := by
  have h := eLpNorm'_sum_le (μ := ρ) (f := G) (s := s)
    (fun c _ => (hG c).aestronglyMeasurable) hq
  simp only [eLpNorm'_eq_lintegral_eNorm] at h
  simpa only [Finset.sum_apply] using h

end GwExponent.Algebra
