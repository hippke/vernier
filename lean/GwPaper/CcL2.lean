-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcLagOrth

/-!
# CcL2: the Laguerre functions as an orthonormal family in `L²((0,∞), dx)` (package)

With `ν = volume.restrict (Ioi 0)`, `√w = ccSqW`, `φ_m = ccPhi m = L_m √w/√(m+1)`:
* `cc_memLp_phi`: `φ_m ∈ L²(ν)`; `cc_memLp_mul_sqw`: `H √w ∈ L²(ν)` when `∫ H² w < ∞`;
* `cc_inner_toLp`: the `L²(ν)` inner product of two `toLp` classes is `∫_{Ioi 0} F G`;
* `cc_phi_orthonormal`: `(φ_m)` is orthonormal in `Lp ℝ 2 ν`;
* `cc_integral_phi_mul`: `∫ φ_m (H √w) = ccCoef H m / √(m+1)`;
* `cc_integral_mul_sqw_sq`: `∫ (H √w)(H √w) = ∫ H² w`.

The `√w` weighting keeps every integral a plain Lebesgue integral over `Ioi 0`, the form used in CrDefs.

## Proof plan
1. Pointwise on `Ioi 0`: `ccSqW x ^ 2 = x * exp (-x)` (`Real.sq_sqrt`, `x e^{-x} ≥ 0`), hence
   `φ_m φ_n = L_m L_n w / (√(m+1) √(n+1))` and `(H √w)² = H² w` there.
2. `MemLp _ 2 ν` from `memLp_two_iff_integrable_sq` (needs `AEStronglyMeasurable`; `ccSqW` and `lagL` are continuous,
   CcLagBasic `cc_continuous_lagL`) and the integrability of the square: CcLagBasic `cc_integrableOn_lag_sq_w`,
   hypothesis `hH2`, transported by `IntegrableOn.congr_fun` with step 1.
3. `cc_inner_toLp`: `MeasureTheory.L2.inner_def`, `MemLp.coeFn_toLp` (a.e. equality) and `integral_congr_ae`;
   `real_inner_eq_mul`/`RCLike.inner_apply`, `conj_trivial`, `mul_comm`.
4. `cc_phi_orthonormal`: `orthonormal_iff_ite`; `cc_inner_toLp`, step 1, `integral_div`, `CcLagOrth.cc_lag_orth`;
   for `m = n`: `(m+1)/(√(m+1))² = 1` (`Real.sq_sqrt`, `mul_self_sqrt`).
5. `cc_integral_phi_mul`: step 1 (`ccSqW² = w`), `integral_div`, `ccCoef` (shape `H x * lagL m x * x * exp (-x)`, `ring_nf`
   inside `setIntegral_congr_fun measurableSet_Ioi`). `cc_integral_mul_sqw_sq`: step 1.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma ccl2_sqw_sq {x : ℝ} (hx : 0 ≤ x) : ccSqW x ^ 2 = x * Real.exp (-x) := by
  unfold ccSqW
  exact Real.sq_sqrt (mul_nonneg hx (Real.exp_pos _).le)

private lemma ccl2_cont_sqw : Continuous ccSqW := by
  unfold ccSqW
  fun_prop

private lemma ccl2_sqw_pos {x : ℝ} (hx : 0 < x) : 0 < ccSqW x := by
  unfold ccSqW
  exact Real.sqrt_pos.2 (mul_pos hx (Real.exp_pos _))

theorem cc_memLp_mul_sqw {H : ℝ → ℝ} (hH : AEStronglyMeasurable H (volume.restrict (Ioi (0 : ℝ))))
    (hH2 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    MemLp (fun x => H x * ccSqW x) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : AEStronglyMeasurable (fun x => H x * ccSqW x) (volume.restrict (Ioi (0 : ℝ))) :=
    hH.mul ccl2_cont_sqw.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine hH2.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx' : 0 ≤ x := le_of_lt hx
  simp only
  rw [mul_pow, ccl2_sqw_sq hx']
  ring

theorem cc_memLp_phi (m : ℕ) : MemLp (ccPhi m) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have h1 : AEStronglyMeasurable (fun x => lagL m x / Real.sqrt ((m : ℝ) + 1))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((cc_continuous_lagL m).div_const _).aestronglyMeasurable
  have h2 : IntegrableOn (fun x => (lagL m x / Real.sqrt ((m : ℝ) + 1)) ^ 2 * x * Real.exp (-x))
      (Ioi 0) := by
    have : IntegrableOn (fun x => lagL m x ^ 2 * x * Real.exp (-x) / ((m : ℝ) + 1)) (Ioi 0) :=
      (cc_integrableOn_lag_sq_w m).div_const ((m : ℝ) + 1)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have := cc_memLp_mul_sqw h1 h2
  refine this.ae_eq (Filter.Eventually.of_forall (fun x => ?_))
  simp only [ccPhi]
  ring

theorem cc_inner_toLp {F G : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Ioi (0 : ℝ))))
    (hG : MemLp G 2 (volume.restrict (Ioi (0 : ℝ)))) :
    inner ℝ (hF.toLp F) (hG.toLp G) = ∫ x in Ioi (0 : ℝ), F x * G x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem cc_phi_orthonormal : Orthonormal ℝ (fun m : ℕ => (cc_memLp_phi m).toLp (ccPhi m)) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [cc_inner_toLp]
  have key : ∫ x in Ioi (0 : ℝ), ccPhi m x * ccPhi n x =
      (∫ x in Ioi (0 : ℝ), lagL m x * lagL n x * x * Real.exp (-x)) /
        (Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : 0 ≤ x := le_of_lt hx
    have h := ccl2_sqw_sq hx'
    simp only [ccPhi]
    field_simp
    rw [h]
    ring
  rw [key, cc_lag_orth]
  by_cases h : m = n
  · subst h
    simp only [ite_true]
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
    field_simp
  · simp [h]

theorem cc_integral_phi_mul {H : ℝ → ℝ} (hH : AEStronglyMeasurable H (volume.restrict (Ioi (0 : ℝ))))
    (hH2 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x)) (Ioi 0)) (m : ℕ) :
    ∫ x in Ioi (0 : ℝ), ccPhi m x * (H x * ccSqW x) = ccCoef H m / Real.sqrt ((m : ℝ) + 1) := by
  unfold ccCoef
  rw [← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : 0 ≤ x := le_of_lt hx
  have h := ccl2_sqw_sq hx'
  simp only [ccPhi]
  field_simp
  rw [h]
  ring

theorem cc_integral_mul_sqw_sq (H : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), (H x * ccSqW x) * (H x * ccSqW x) = ∫ x in Ioi (0 : ℝ), H x ^ 2 * x * Real.exp (-x) := by
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have h := ccl2_sqw_sq (le_of_lt hx)
  have e : (H x * ccSqW x) * (H x * ccSqW x) = H x ^ 2 * ccSqW x ^ 2 := by ring
  rw [e, h]
  ring

end GwPaper.Cr
