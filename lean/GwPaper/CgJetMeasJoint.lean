-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgMeasDeriv
import GwPaper.CgFieldBasic

/-!
# CgJetMeasJoint: the jet of the translated field is jointly measurable in `(ω, θ₁)`

* `cg_jetVec_shift`: `jetVec (cgShift X θ₁) ω p = iteratedFDeriv (ord p) (X · ω p.1) θ₁ (dirs p)`.
* `cg_jet_measurable_joint`: `(ω, θ₁) ↦ jetVec (cgShift X θ₁) ω` is measurable (product σ-algebra on `Ω × Θ`).
* `cg_jet_measurable`: for fixed `θ₁`, `ω ↦ jetVec (cgShift X θ₁) ω` is measurable; also `jetVec X`.

## Proof plan
* `cg_jetVec_shift`: `unfold jetVec cgShift`; `iteratedFDeriv_comp_add_right` (Mathlib/Analysis/Calculus/ContDiff/
  FTaylorSeries.lean, unconditional), `zero_add`.
* `cg_jet_measurable_joint`: `measurable_pi_lambda`; fix `p = (c, a)`; rewrite with `cg_jetVec_shift`. Apply
  `cg_measurable_uncurry` to `u θ ω := iteratedFDeriv ℝ (jetOrd a) (X · ω c) θ (jetDirs a)`:
  - continuity in `θ`: `(hsmooth ω)` gives `ContDiff ℝ 2 (X · ω c)` (`contDiff_pi.mp`), hence
    `Continuous (iteratedFDeriv ℝ m _)` for `m ≤ 2` (`ContDiff.continuous_iteratedFDeriv`, `jetOrd a ≤ 2` by `cases a`),
    evaluated at fixed directions (`ContinuousMultilinearMap.continuous_eval_const`/`.apply`).
  - measurability in `ω`, by cases on `a`: order 0: `iteratedFDeriv_zero_apply`, `measurable_pi_apply` ∘ `hmeas θ`;
    order 1: `iteratedFDeriv_one_apply` then `cg_measurable_fderiv_apply`; order 2: `iteratedFDeriv_two_apply` gives
    `fderiv (fderiv f) θ e_k e_l = fderiv (θ' ↦ fderiv f θ' e_l) θ e_k` (`fderiv_clm_apply` with constant argument, using
    differentiability of `fderiv f` from `ContDiff ℝ 2`), then `cg_measurable_fderiv_apply` twice (inner function measurable
    by the order-1 case for every `θ'`, differentiable in `θ'` since `fderiv f` is C¹).
* `cg_jet_measurable`: compose the joint statement with `ω ↦ (ω, θ₁)` (`measurable_id.prodMk measurable_const`); for
  `jetVec X` argue directly as in the joint proof at `θ = 0` (or note `cgShift X 0 = X` by `funext; simp [cgShift]`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {X : Θ → Ω → V4}

omit [MeasurableSpace Ω] in
theorem cg_jetVec_shift (θ₁ : Θ) (ω : Ω) (p : JetIdx) :
    jetVec (cgShift X θ₁) ω p = iteratedFDeriv ℝ (jetOrd p.2) (fun θ => X θ ω p.1) θ₁ (jetDirs p.2) := by
  unfold jetVec cgShift
  have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun θ => X θ ω p.1) (jetOrd p.2) θ₁ 0
  simp only [zero_add] at this
  exact congrArg (fun L => L (jetDirs p.2)) this

omit [MeasurableSpace Ω] in
private lemma cgjmj_cont_comp (hsmooth : ∀ ω, ContDiff ℝ 2 (fun θ => X θ ω)) (c : Fin 4) (a : Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3))
    (ω : Ω) : Continuous (fun θ => iteratedFDeriv ℝ (jetOrd a) (fun θ' => X θ' ω c) θ (jetDirs a)) := by
  have h2 : ContDiff ℝ 2 (fun θ => X θ ω c) := (contDiff_pi.mp (hsmooth ω)) c
  have hle : jetOrd a ≤ 2 := by
    rcases a with a | a | a <;> simp [jetOrd]
  have hc := h2.continuous_iteratedFDeriv (m := jetOrd a) (by exact_mod_cast hle)
  exact (continuous_eval_const (jetDirs a)).comp hc

private lemma cgjmj_meas_one (hmeas : ∀ θ, Measurable (X θ)) (hsmooth : ∀ ω, ContDiff ℝ 2 (fun θ => X θ ω))
    (c : Fin 4) (θ e : Θ) :
    Measurable (fun ω => fderiv ℝ (fun θ' => X θ' ω c) θ e) :=
  cg_measurable_fderiv_apply (u := fun θ ω => X θ ω c) (fun θ => (measurable_pi_apply c).comp (hmeas θ))
    (fun ω => ((contDiff_pi.mp (hsmooth ω)) c).differentiable (by norm_num)) θ e

private lemma cgjmj_meas_two (hmeas : ∀ θ, Measurable (X θ)) (hsmooth : ∀ ω, ContDiff ℝ 2 (fun θ => X θ ω))
    (c : Fin 4) (θ e e' : Θ) :
    Measurable (fun ω => fderiv ℝ (fderiv ℝ (fun θ' => X θ' ω c)) θ e e') := by
  have hfun : ∀ ω, fderiv ℝ (fderiv ℝ (fun θ' => X θ' ω c)) θ e e'
      = fderiv ℝ (fun θ' => fderiv ℝ (fun θ'' => X θ'' ω c) θ' e') θ e := by
    intro ω
    have h2 : ContDiff ℝ 2 (fun θ => X θ ω c) := (contDiff_pi.mp (hsmooth ω)) c
    have hd : Differentiable ℝ (fderiv ℝ (fun θ => X θ ω c)) :=
      ((h2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
    have := ((ContinuousLinearMap.apply ℝ ℝ e').hasFDerivAt.comp θ (hd θ).hasFDerivAt)
    have h3 : HasFDerivAt (fun θ' => fderiv ℝ (fun θ'' => X θ'' ω c) θ' e')
        ((ContinuousLinearMap.apply ℝ ℝ e').comp (fderiv ℝ (fderiv ℝ (fun θ' => X θ' ω c)) θ)) θ := this
    rw [h3.fderiv]
    rfl
  simp_rw [hfun]
  refine cg_measurable_fderiv_apply (u := fun θ' ω => fderiv ℝ (fun θ'' => X θ'' ω c) θ' e')
    (fun θ' => cgjmj_meas_one hmeas hsmooth c θ' e') (fun ω => ?_) θ e
  have h2 : ContDiff ℝ 2 (fun θ => X θ ω c) := (contDiff_pi.mp (hsmooth ω)) c
  exact (((h2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))).clm_apply (differentiable_const e')

theorem cg_jet_measurable_joint (hmeas : ∀ θ, Measurable (X θ)) (hsmooth : ∀ ω, ContDiff ℝ 2 (fun θ => X θ ω)) :
    Measurable (fun q : Ω × Θ => jetVec (cgShift X q.2) q.1) := by
  refine measurable_pi_iff.mpr fun p => ?_
  obtain ⟨c, a⟩ := p
  simp_rw [cg_jetVec_shift]
  refine cg_measurable_uncurry (u := fun θ ω => iteratedFDeriv ℝ (jetOrd a) (fun θ' => X θ' ω c) θ (jetDirs a))
    (fun θ => ?_) (fun ω => cgjmj_cont_comp hsmooth c a ω)
  rcases a with a | a | a
  · have key : Measurable (fun ω => X θ ω c) := (measurable_pi_apply c).comp (hmeas θ)
    exact key
  · have key := cgjmj_meas_one hmeas hsmooth c θ (Pi.single a 1)
    convert key using 1
    funext ω
    exact iteratedFDeriv_one_apply _
  · obtain ⟨k, l⟩ := a
    have key := cgjmj_meas_two hmeas hsmooth c θ (Pi.single k 1) (Pi.single l 1)
    convert key using 1
    funext ω
    exact iteratedFDeriv_two_apply _ _ _

theorem cg_jet_measurable (hmeas : ∀ θ, Measurable (X θ)) (hsmooth : ∀ ω, ContDiff ℝ 2 (fun θ => X θ ω))
    (θ₁ : Θ) : Measurable (jetVec (cgShift X θ₁)) ∧ Measurable (jetVec X) := by
  have hj := cg_jet_measurable_joint hmeas hsmooth
  have h1 : ∀ t : Θ, Measurable (jetVec (cgShift X t)) := fun t =>
    hj.comp (measurable_id.prodMk measurable_const)
  refine ⟨h1 θ₁, ?_⟩
  have : cgShift X 0 = X := by
    funext θ
    simp [cgShift]
  rw [← this]
  exact h1 0

end GwPaper.Cr
