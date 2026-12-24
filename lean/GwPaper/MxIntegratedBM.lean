-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxIntegratedBM — the phase of a Brownian frequency path has covariance ibK (target 5)

**Statement.** Let `B` be a real Brownian motion in Mathlib's sense (`ProbabilityTheory.IsBrownianReal B P`:
centred Gaussian finite-dimensional laws with `cov(B_s, B_t) = min(s,t)`), with `B_s` measurable for each `s` and
EVERY path continuous (a continuous modification; visible hypothesis). Then `Φ = ibPhase B`,
`Φ_ω(t) = ∫₀ᵗ B_s(ω) ds`, satisfies the hypotheses of `MxFubiniSq`/`MxResidExp` with `K = ibK`:
jointly measurable, continuous in `t`, `E ∫₀¹ Φ² < ∞`, and `E[Φ(s) Φ(t)] = ibK s t` on `[0,1]²`.

Note: Mathlib has the predicate but not (yet) the existence of Brownian motion; the hypotheses are the standard
ones satisfied by any Brownian motion with continuous paths.

**Proof plan.**
* Moments: `E B_a = 0` (`IsPreBrownianReal.integral_eval`), `E[B_a B_b] = min a b`
  (`IsPreBrownianReal.covariance_eval` with `covariance` = `E[XY] - E X E Y`, `covariance_def`/`covariance_eq_sub`),
  `E B_a² = a` and `B_a ∈ L²` (Gaussian law: `HasGaussianLaw`/`IsGaussianProcess` give `MemLp _ 2`).
* Continuity in `t`: `intervalIntegral.continuous_primitive` (or `continuous_parametric_intervalIntegral_of_continuous`)
  from continuity of `s ↦ B s.toNNReal ω` (`hcont ω` composed with `continuous_real_toNNReal`).
* Joint measurability: `measurable_uncurry_of_continuous_of_measurable` (continuous in `t` for each `ω`, measurable in
  `ω` for each `t`: `Measurable` of a parametric interval integral, via `StronglyMeasurable.integral_prod_right'` /
  Riemann sums, or `Measurable.intervalIntegral`-style lemma; the map `(ω, s) ↦ B s ω` is jointly measurable by the
  same Carathéodory lemma).
* Covariance: for `s, t ∈ [0,1]`, `Φ(s) Φ(t) = ∫₀ˢ∫₀ᵗ B_a B_b db da`; Fubini on `P ⊗ Leb|[0,1]²` (integrable since
  `E|B_a B_b| ≤ √(ab) ≤ 1`, `integral_integral_swap`) gives `∫₀ˢ∫₀ᵗ min(a,b) db da`, which equals `ibK s t`
  (polynomial integration after splitting at `a = b`; WLOG `s ≤ t` using symmetry of both sides, `min_comm`).
* Integrability of `Φ²` on `P ⊗ Leb|[0,1]`: `Φ_ω(t)² ≤ t ∫₀ᵗ B² ≤ ∫₀¹ B_a²` (Cauchy–Schwarz on intervals,
  `inner_mul_le_norm_mul_norm` in `L²` or `intervalIntegral` Jensen), whose expectation is `∫₀¹ a da = 1/2`
  (Tonelli: `lintegral_prod`), then `Integrable.mono'`.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The path map `(ω, s) ↦ B_{s⁺}(ω)` is jointly measurable. -/
private lemma mx_F_meas (B : ℝ≥0 → Ω → ℝ) (hmeasB : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) :
    Measurable (fun p : Ω × ℝ => B p.2.toNNReal p.1) := by
  have := measurable_uncurry_of_continuous_of_measurable
    (u := fun (s : ℝ) (ω : Ω) => B s.toNNReal ω)
    (fun ω => (hcont ω).comp continuous_real_toNNReal) (fun s => hmeasB _)
  exact this.comp measurable_swap

omit [IsProbabilityMeasure P] in
private lemma mx_memLp {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (a : ℝ≥0) : MemLp (B a) 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval a).memLp_two

private lemma mx_mom {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (a b : ℝ≥0) :
    ∫ ω, B a ω * B b ω ∂P = ((min a b : ℝ≥0) : ℝ) := by
  have h := hB.covariance_eval a b
  rw [covariance_eq_sub (mx_memLp hB a) (mx_memLp hB b), hB.integral_eval, hB.integral_eval] at h
  simpa using h

private lemma mx_H_int {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hmeasB : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) {s t : ℝ} :
    Integrable (fun q : Ω × (ℝ × ℝ) => B q.2.1.toNNReal q.1 * B q.2.2.toNNReal q.1)
      (P.prod ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t)))) := by
  have hF := mx_F_meas B hmeasB hcont
  have hHm : Measurable (fun q : Ω × (ℝ × ℝ) => B q.2.1.toNNReal q.1 * B q.2.2.toNNReal q.1) :=
    (hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  rw [integrable_prod_iff' hHm.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun p =>
      (mx_memLp hB p.1.toNNReal).integrable_mul (mx_memLp hB p.2.toNNReal)
  · have hmeas2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ => ∫ ω, ‖B p.1.toNNReal ω * B p.2.toNNReal ω‖ ∂P)
        ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t))) :=
      (StronglyMeasurable.integral_prod_left (μ := P)
        (f := fun ω (p : ℝ × ℝ) => ‖B p.1.toNNReal ω * B p.2.toNNReal ω‖)
        hHm.norm.stronglyMeasurable).aestronglyMeasurable
    refine Integrable.mono' (integrable_const ((s + t) / 2)) hmeas2 ?_
    have hmem : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) t))),
        p ∈ Ioc 0 s ×ˢ Ioc 0 t := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have i1 : Integrable (fun ω => B p.1.toNNReal ω * B p.1.toNNReal ω) P :=
      (mx_memLp hB p.1.toNNReal).integrable_mul (mx_memLp hB p.1.toNNReal)
    have i2 : Integrable (fun ω => B p.2.toNNReal ω * B p.2.toNNReal ω) P :=
      (mx_memLp hB p.2.toNNReal).integrable_mul (mx_memLp hB p.2.toNNReal)
    have i3 : Integrable (fun ω => B p.1.toNNReal ω * B p.2.toNNReal ω) P :=
      (mx_memLp hB p.1.toNNReal).integrable_mul (mx_memLp hB p.2.toNNReal)
    calc ∫ ω, ‖B p.1.toNNReal ω * B p.2.toNNReal ω‖ ∂P
        ≤ ∫ ω, (B p.1.toNNReal ω * B p.1.toNNReal ω + B p.2.toNNReal ω * B p.2.toNNReal ω) / 2 ∂P := by
          refine integral_mono i3.norm ((i1.add i2).div_const 2) (fun ω => ?_)
          simp only [Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|B p.1.toNNReal ω| - |B p.2.toNNReal ω|),
            sq_abs (B p.1.toNNReal ω), sq_abs (B p.2.toNNReal ω)]
      _ = (p.1 + p.2) / 2 := by
          rw [integral_div, integral_add i1 i2, mx_mom hB, mx_mom hB]
          simp [Real.coe_toNNReal _ h1.le, Real.coe_toNNReal _ h3.le]
      _ ≤ (s + t) / 2 := by linarith

private lemma mx_min_int {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ p, min p.1 p.2 ∂((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) t))) =
      ∫ a in (0 : ℝ)..s, ∫ b in (0 : ℝ)..t, min a b := by
  have hint : Integrable (fun p : ℝ × ℝ => min p.1 p.2)
      ((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    refine Integrable.mono' (integrable_const (s + t))
      (continuous_fst.min continuous_snd).aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) t))),
        p ∈ Ioc 0 s ×ˢ Ioc 0 t := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min h1.le h3.le)]
    linarith [min_le_left p.1 p.2]
  rw [integral_prod _ hint, intervalIntegral.integral_of_le hs]
  simp_rw [intervalIntegral.integral_of_le ht]

private lemma mx_inner {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    ∫ b in (0 : ℝ)..t, min a b = a * t - a ^ 2 / 2 := by
  have hc : Continuous fun b : ℝ => min a b := continuous_const.min continuous_id
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ b in (0 : ℝ)..a, min a b = ∫ b in (0 : ℝ)..a, b := by
    refine intervalIntegral.integral_congr fun b hb => ?_
    rw [uIcc_of_le ha] at hb; exact min_eq_right hb.2
  have h2 : ∫ b in a..t, min a b = ∫ b in a..t, a := by
    refine intervalIntegral.integral_congr fun b hb => ?_
    rw [uIcc_of_le hat] at hb; exact min_eq_left hb.1
  rw [h1, h2, integral_id, intervalIntegral.integral_const]
  simp; ring

private lemma mx_minint_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ a in (0 : ℝ)..s, ∫ b in (0 : ℝ)..t, min a b = s ^ 2 * t / 2 - s ^ 3 / 6 := by
  have h : ∫ a in (0 : ℝ)..s, ∫ b in (0 : ℝ)..t, min a b = ∫ a in (0 : ℝ)..s, (a * t - a ^ 2 / 2) := by
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [uIcc_of_le hs] at ha
    exact mx_inner ha.1 (ha.2.trans hst)
  rw [h, intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_div, integral_id, integral_pow]
  · ring
  · exact (continuous_id.mul continuous_const).intervalIntegrable _ _
  · exact ((continuous_pow 2).div_const 2).intervalIntegrable _ _

private lemma mx_cov {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hmeasB : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun ω => ibPhase B ω s * ibPhase B ω t) P ∧
      ∫ ω, ibPhase B ω s * ibPhase B ω t ∂P = ∫ a in (0 : ℝ)..s, ∫ b in (0 : ℝ)..t, min a b := by
  have hH := mx_H_int hB hmeasB hcont (s := s) (t := t)
  have key : (fun ω => ibPhase B ω s * ibPhase B ω t) = fun ω =>
      ∫ p, B p.1.toNNReal ω * B p.2.toNNReal ω
        ∂((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    funext ω
    simp only [ibPhase, intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le ht]
    exact (integral_prod_mul (fun a : ℝ => B a.toNNReal ω) (fun b : ℝ => B b.toNNReal ω)).symm
  rw [key]
  refine ⟨hH.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun ω (p : ℝ × ℝ) => B p.1.toNNReal ω * B p.2.toNNReal ω) hH,
    ← mx_min_int hs ht]
  have hmem : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) s)).prod (volume.restrict (Ioc (0 : ℝ) t))),
      p ∈ Ioc 0 s ×ˢ Ioc 0 t := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  refine integral_congr_ae ?_
  filter_upwards [hmem] with p hp
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  rw [mx_mom hB]
  simp [Real.coe_toNNReal _ h1.le, Real.coe_toNNReal _ h3.le]

private lemma mx_ibK_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ a in (0 : ℝ)..s, ∫ b in (0 : ℝ)..t, min a b = ibK s t := by
  rcases le_total s t with hst | hts
  · rw [mx_minint_le hs hst, ibK, min_eq_left hst, max_eq_right hst]
  · have hsym : ∫ a in (0 : ℝ)..s, ∫ b in (0 : ℝ)..t, min a b =
        ∫ a in (0 : ℝ)..t, ∫ b in (0 : ℝ)..s, min a b := by
      rw [← mx_min_int hs ht, ← mx_min_int ht hs]
      rw [← integral_prod_swap]
      simp only [Prod.fst_swap, Prod.snd_swap, min_comm]
    rw [hsym, mx_minint_le ht hts, ibK, min_eq_right hts, max_eq_left hts]

private lemma mx_phase_meas_t (B : ℝ≥0 → Ω → ℝ) (hmeasB : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) (t : ℝ) : Measurable (fun ω => ibPhase B ω t) := by
  have hF := mx_F_meas B hmeasB hcont
  have h1 : ∀ S : Set ℝ, Measurable (fun ω => ∫ s in S, B s.toNNReal ω) := fun S =>
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).measurable
  have h2 : (fun ω => ibPhase B ω t) =
      fun ω => (∫ s in Ioc 0 t, B s.toNNReal ω) - ∫ s in Ioc t 0, B s.toNNReal ω := by
    funext ω; rfl
  rw [h2]
  exact (h1 _).sub (h1 _)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private lemma mx_phase_cont (B : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous fun s => B s ω) (ω : Ω) :
    Continuous (ibPhase B ω) :=
  intervalIntegral.continuous_primitive
    (fun a b => ((hcont ω).comp continuous_real_toNNReal).intervalIntegrable a b) 0

private lemma mx_phase_meas (B : ℝ≥0 → Ω → ℝ) (hmeasB : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) : Measurable (Function.uncurry (ibPhase B)) := by
  set u : ℝ → Ω → ℝ := fun t ω => ibPhase B ω t with hu
  have h1 : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => mx_phase_cont B hcont ω)
      (fun t => mx_phase_meas_t B hmeasB hcont t)
  have h2 : Function.uncurry (ibPhase B) = Function.uncurry u ∘ Prod.swap := by
    funext p
    simp only [Function.comp_apply, Function.uncurry, Prod.fst_swap, Prod.snd_swap, hu]
  rw [h2]
  exact h1.comp measurable_swap

theorem mx_ibPhase_hyps (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hmeasB : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) :
    Measurable (Function.uncurry (ibPhase B)) ∧ (∀ ω, Continuous (ibPhase B ω)) ∧
      Integrable (fun p : Ω × ℝ => ibPhase B p.1 p.2 ^ 2) (P.prod (volume.restrict (Icc (0 : ℝ) 1))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, ibPhase B ω s * ibPhase B ω t ∂P = ibK s t := by
  have hm := mx_phase_meas B hmeasB hcont
  refine ⟨hm, mx_phase_cont B hcont, ?_, fun s hs t ht => ?_⟩
  · have hm2 : Measurable (fun p : Ω × ℝ => ibPhase B p.1 p.2 ^ 2) := by
      have : Measurable (fun p : Ω × ℝ => Function.uncurry (ibPhase B) p ^ 2) := hm.pow_const 2
      exact this
    rw [integrable_prod_iff' hm2.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [sq] using (mx_cov hB hmeasB hcont ht.1 ht.1).1
    · have hpoly : Integrable (fun t : ℝ => t ^ 2 * t / 2 - t ^ 3 / 6) (volume.restrict (Icc 0 1)) :=
        (by fun_prop : Continuous fun t : ℝ => t ^ 2 * t / 2 - t ^ 3 / 6).integrableOn_Icc
      refine hpoly.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h := (mx_cov hB hmeasB hcont ht.1 ht.1).2
      rw [mx_minint_le ht.1 le_rfl] at h
      simp only [Real.norm_eq_abs, abs_pow, sq_abs]
      rw [← h]
      simp [sq]
  · rw [(mx_cov hB hmeasB hcont hs.1 ht.1).2, mx_ibK_eq hs.1 ht.1]

end GwPaper.Mx
