-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# MxFubiniSq — expectations of quadratic functionals of a process with given covariance (target 5)

**Statements.** Let `φ : Ω → ℝ → ℝ` be jointly measurable, continuous in `t` for every `ω`, with
`E ∫₀¹ φ(t)² dt < ∞` (integrability on `P ⊗ Leb|[0,1]`), and covariance `E[φ(s) φ(t)] = K(s,t)` on `[0,1]²`. Then
* `ω ↦ ∫₀¹ φ_ω²` is integrable and `E ∫₀¹ φ² = ∫₀¹ K(t,t) dt`;
* for continuous `f`, `ω ↦ (∫₀¹ f φ_ω)²` is integrable and `E (∫₀¹ f φ)² = ∫₀¹∫₀¹ f(s) f(t) K(s,t) ds dt`.
(Applied with `K = ibK`, the covariance of integrated Brownian motion, and `K = stepK`, the covariance of unit-span
Brownian increments; any process with that covariance qualifies.)

**Proof plan.**
* First item: `intervalIntegral.integral_of_le`, then `integral_integral_swap`/`MeasureTheory.integral_prod`
  on `P.prod (volume.restrict (Ioc 0 1))` (the hypothesis is on `Icc`; `Ioc ⊆ Icc`, `Measure.restrict_mono`
  and `Integrable.mono_measure`); inner `∫ ω, φ ω t * φ ω t = K t t` for `t ∈ Ioc 0 1` (`sq`, `hK`), via
  `setIntegral_congr_fun`. Integrability in `ω`: `Integrable.integral_prod_left`.
* Second item: `(∫ f φ)² = ∫∫ f(s) f(t) φ(s) φ(t) ds dt` (`sq`, `← intervalIntegral.integral_mul_const`,
  `← integral_const_mul`, i.e. `MeasureTheory.integral_prod_mul` on `[0,1]²`). The triple function
  `(ω, s, t) ↦ f s f t φ_ω(s) φ_ω(t)` is integrable on `P ⊗ Leb|[0,1]²` since
  `|φ(s)φ(t)| ≤ (φ(s)² + φ(t)²)/2` and `f` is bounded on `[0,1]` (`IsCompact.exists_bound_of_continuousOn`),
  using the hypothesis integrability (`Integrable.mono'`, `Integrable.prod_mul`-type lemmas, measurability from
  `hmeas.comp`). Swap `E` with the double integral (`integral_integral_swap`, twice) and use `hK` a.e. on the square.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma mx_interval_eq (g : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, g t = ∫ t in Icc (0 : ℝ) 1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem mx_expect_int_sq (φ : Ω → ℝ → ℝ) (hmeas : Measurable (Function.uncurry φ))
    (hcont : ∀ ω, Continuous (φ ω))
    (hint : Integrable (fun p : Ω × ℝ => φ p.1 p.2 ^ 2) (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (K : ℝ → ℝ → ℝ) (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, φ ω s * φ ω t ∂P = K s t) :
    Integrable (fun ω => ∫ t in (0 : ℝ)..1, φ ω t ^ 2) P ∧
      ∫ ω, (∫ t in (0 : ℝ)..1, φ ω t ^ 2) ∂P = ∫ t in (0 : ℝ)..1, K t t := by
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have h1 : Integrable (fun ω => ∫ t, φ ω t ^ 2 ∂μ) P := hint.integral_prod_left
  simp_rw [mx_interval_eq]
  refine ⟨h1, ?_⟩
  rw [integral_integral_swap (f := fun ω t => φ ω t ^ 2) hint]
  refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  simp only [sq]
  exact hK t ht t ht

theorem mx_expect_sq_int (φ : Ω → ℝ → ℝ) (hmeas : Measurable (Function.uncurry φ))
    (hcont : ∀ ω, Continuous (φ ω))
    (hint : Integrable (fun p : Ω × ℝ => φ p.1 p.2 ^ 2) (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (K : ℝ → ℝ → ℝ) (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, φ ω s * φ ω t ∂P = K s t)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun ω => (∫ t in (0 : ℝ)..1, f t * φ ω t) ^ 2) P ∧
      ∫ ω, (∫ t in (0 : ℝ)..1, f t * φ ω t) ^ 2 ∂P =
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, f s * f t * K s t := by
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have : IsFiniteMeasure μ := ⟨by simp [hμ]⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hφm : Measurable fun p : Ω × ℝ => φ p.1 p.2 := hmeas
  have hfm : Measurable f := hf.measurable
  have hA : Integrable (fun p : Ω × ℝ => (f p.2 * φ p.1 p.2) ^ 2) (P.prod μ) := by
    refine Integrable.mono' (hint.const_mul (M ^ 2)) ?_ ?_
    · exact (((hfm.comp measurable_snd).mul hφm).pow_const 2).aestronglyMeasurable
    · have hmem : ∀ᵐ p ∂(P.prod μ), p.2 ∈ Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
      filter_upwards [hmem] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have h0 := hM _ hp
      rw [Real.norm_eq_abs] at h0
      have h2 : f p.2 ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  set g : Ω × (ℝ × ℝ) → ℝ := fun q => (f q.2.1 * φ q.1 q.2.1) * (f q.2.2 * φ q.1 q.2.2) with hg
  have hAs : Integrable (fun q : Ω × (ℝ × ℝ) => (f q.2.1 * φ q.1 q.2.1) ^ 2) (P.prod (μ.prod μ)) := by
    have h := hA.comp_fst μ
    have e := (measurePreserving_prodAssoc P μ μ).symm
    exact e.integrable_comp_of_integrable h
  have hAt : Integrable (fun q : Ω × (ℝ × ℝ) => (f q.2.2 * φ q.1 q.2.2) ^ 2) (P.prod (μ.prod μ)) := by
    have e := (MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ))
    exact e.integrable_comp_of_integrable hAs
  have hgi : Integrable g (P.prod (μ.prod μ)) := by
    refine Integrable.mono' ((hAs.add hAt).div_const 2) ?_ (ae_of_all _ fun q => ?_)
    · have m1 : Measurable fun q : Ω × (ℝ × ℝ) => φ q.1 q.2.1 :=
        hφm.comp (measurable_fst.prodMk measurable_snd.fst)
      have m2 : Measurable fun q : Ω × (ℝ × ℝ) => φ q.1 q.2.2 :=
        hφm.comp (measurable_fst.prodMk measurable_snd.snd)
      exact ((((hfm.comp measurable_snd.fst).mul m1)).mul
        ((hfm.comp measurable_snd.snd).mul m2)).aestronglyMeasurable
    · simp only [hg, Real.norm_eq_abs, Pi.add_apply]
      generalize f q.2.1 * φ q.1 q.2.1 = a
      generalize f q.2.2 * φ q.1 q.2.2 = b
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have hsq : ∀ ω, (∫ t in (0 : ℝ)..1, f t * φ ω t) ^ 2 = ∫ z, g (ω, z) ∂(μ.prod μ) := by
    intro ω
    rw [mx_interval_eq, sq]
    exact (integral_prod_mul (fun s => f s * φ ω s) (fun t => f t * φ ω t)).symm
  simp_rw [hsq]
  refine ⟨hgi.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun ω z => g (ω, z)) hgi]
  have hin : ∀ᵐ z ∂(μ.prod μ), ∫ ω, g (ω, z) ∂P = f z.1 * f z.2 * K z.1 z.2 := by
    have hz : ∀ᵐ z ∂(μ.prod μ), z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      rw [hμ, Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hz] with z hz
    rw [← hK z.1 hz.1 z.2 hz.2, ← integral_const_mul]
    congr 1; ext ω; simp only [hg]; ring
  have hint2 : Integrable (fun z : ℝ × ℝ => f z.1 * f z.2 * K z.1 z.2) (μ.prod μ) :=
    hgi.integral_prod_right.congr hin
  rw [integral_congr_ae hin, integral_prod_symm _ hint2]
  simp_rw [mx_interval_eq]
  rfl

end GwPaper.Mx
