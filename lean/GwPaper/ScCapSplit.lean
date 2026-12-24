-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScMassSeries
import GwPaper.ScEnergySeries
import GwPaper.ScObsInt

/-!
# Sc package `ScCapSplit`: splitting `capH0`, `capE` at the cap radius `t > 0`

`capH0 λ t s = ∫_{(0,t]} ℓ ρ₄ + (ℓ(λ,t) chiSf 1 t + s ∫_{(t,∞)} obsF(t,·) ρ₄)`,
`capE λ t s = ∫_{(0,t]} 4y ℓ'(y)² ρ₄ + s² scIobs t`.

Source: SgDefs (`capProf`, `capProfD`, `capH0`, `capE`).

## Proof plan
* `Ioi 0 = Ioc 0 t ∪ Ioi t` (`Set.Ioc_union_Ioi_eq_Ioi ht.le`), disjoint (`Set.Ioc_disjoint_Ioi_same`),
  `MeasureTheory.integral_union` (needs `IntegrableOn` of the actual integrand on both pieces).
* On `Ioc 0 t`: `capProf λ t s y = ell λ y` and `capProfD λ t s y = deriv (ell λ) y = scEllD λ y`
  (`if_pos`, `sc_deriv_ell`): `setIntegral_congr_fun measurableSet_Ioc`; integrability from
  `sc_integrableOn_ell_rho4`, `sc_integrableOn_energy` (`IntegrableOn.congr_fun`).
* On `Ioi t`: `capProf = ell λ t + s obsF t y`, `capProfD = s (y+2)/(2y²)` (`if_neg` from `t < y`);
  `integral_add`, `integral_mul_left`, `sc_integral_Ioi_rho4` (`ρ₄` integrable: `sc_integrableOn_rho4`),
  `sc_integrableOn_obsF_rho4`; energy: `sc_integral_obs_energy`, `sc_integrableOn_obs_energy`.
-/

open Real MeasureTheory Set GwQ1

namespace GwPaper.Sg

theorem sc_capH0_split_fixed {lam t s : ℝ} (ht : 0 < t) :
    capH0 lam t s = (∫ y in Ioc 0 t, ell lam y * rho4 y) +
      (ell lam t * chiSf 1 t + s * ∫ y in Ioi t, obsF t y * rho4 y) := by
  have h1 : IntegrableOn (fun y => capProf lam t s y * rho4 y) (Ioc 0 t) := by
    refine (sc_integrableOn_ell_rho4 lam t).congr_fun (fun y hy => ?_) measurableSet_Ioc
    simp only [capProf, if_pos hy.2]
  have hA : IntegrableOn (fun y => ell lam t * rho4 y) (Ioi t) :=
    (sc_integrableOn_rho4 ht.le).const_mul _
  have hB : IntegrableOn (fun y => s * (obsF t y * rho4 y)) (Ioi t) :=
    (sc_integrableOn_obsF_rho4 ht).const_mul _
  have h2 : IntegrableOn (fun y => capProf lam t s y * rho4 y) (Ioi t) := by
    refine (hA.add hB).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have : ¬ y ≤ t := not_le.2 hy
    simp only [capProf, if_neg this, Pi.add_apply]
    ring
  have e1 : ∫ y in Ioc 0 t, capProf lam t s y * rho4 y = ∫ y in Ioc 0 t, ell lam y * rho4 y := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
    simp only [capProf, if_pos hy.2]
  have e2 : ∫ y in Ioi t, capProf lam t s y * rho4 y =
      ell lam t * chiSf 1 t + s * ∫ y in Ioi t, obsF t y * rho4 y := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun y => ell lam t * rho4 y +
        s * (obsF t y * rho4 y)) (fun y hy => by
      have : ¬ y ≤ t := not_le.2 hy
      simp only [capProf, if_neg this]
      ring), integral_add hA hB, integral_const_mul, integral_const_mul, sc_integral_Ioi_rho4 ht.le]
  unfold capH0
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le,
    setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi h1 h2, e1, e2]

theorem sc_capE_split_fixed {lam t s : ℝ} (ht : 0 < t) :
    capE lam t s = (∫ y in Ioc 0 t, 4 * y * scEllD lam y ^ 2 * rho4 y) + s ^ 2 * scIobs t := by
  have h1 : IntegrableOn (fun y => 4 * y * capProfD lam t s y ^ 2 * rho4 y) (Ioc 0 t) := by
    refine (sc_integrableOn_energy lam t).congr_fun (fun y hy => ?_) measurableSet_Ioc
    simp only [capProfD, if_pos hy.2, sc_deriv_ell]
  have h2 : IntegrableOn (fun y => 4 * y * capProfD lam t s y ^ 2 * rho4 y) (Ioi t) := by
    refine (sc_integrableOn_obs_energy ht s).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have : ¬ y ≤ t := not_le.2 hy
    simp only [capProfD, if_neg this]
  have e1 : ∫ y in Ioc 0 t, 4 * y * capProfD lam t s y ^ 2 * rho4 y =
      ∫ y in Ioc 0 t, 4 * y * scEllD lam y ^ 2 * rho4 y := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
    simp only [capProfD, if_pos hy.2, sc_deriv_ell]
  have e2 : ∫ y in Ioi t, 4 * y * capProfD lam t s y ^ 2 * rho4 y = s ^ 2 * scIobs t := by
    rw [← sc_integral_obs_energy ht s]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    have : ¬ y ≤ t := not_le.2 hy
    simp only [capProfD, if_neg this]
  unfold capE
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le,
    setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi h1 h2, e1, e2]

/-! ### Machine-checked counterexamples to the frozen statements as Lean parses them -/

lemma sc_split_ell_zero (y : ℝ) : ell 0 y = 1 := by
  unfold ell
  rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp

/-- The frozen `sc_capH0_split`, verbatim, is false (instance `lam = 0, t = 2, s = 0`). -/
theorem sc_capH0_split_as_parsed_false : ¬ (∀ {lam t s : ℝ}, 0 < t → capH0 lam t s = ∫ y in Ioc 0 t, ell lam y * rho4 y +
      (ell lam t * chiSf 1 t + s * ∫ y in Ioi t, obsF t y * rho4 y)) := by
  intro h
  have h1 := h (lam := 0) (t := 2) (s := 0) two_pos
  have h2 := sc_capH0_split_fixed (lam := 0) (t := 2) (s := 0) two_pos
  have hc : IntegrableOn (fun _ : ℝ => ell 0 2 * chiSf 1 2 + 0 * ∫ y in Ioi 2, obsF 2 y * rho4 y) (Ioc 0 2) :=
    integrableOn_const (by simp)
  rw [integral_add (sc_integrableOn_ell_rho4 0 2) hc, integral_const] at h1
  simp only [sc_split_ell_zero, zero_mul, add_zero, one_mul, measureReal_restrict_apply_univ, smul_eq_mul,
    Real.volume_real_Ioc] at h1 h2
  have hpos : 0 < chiSf 1 2 := by unfold chiSf tailPoly; simp [Finset.sum_range_succ]; positivity
  norm_num at h1
  linarith

/-- The frozen `sc_capE_split`, verbatim, is false (instance `lam = 0, t = 2, s = 1`). -/
theorem sc_capE_split_as_parsed_false : ¬ (∀ {lam t s : ℝ}, 0 < t →
    capE lam t s = ∫ y in Ioc 0 t, 4 * y * scEllD lam y ^ 2 * rho4 y + s ^ 2 * scIobs t) := by
  intro h
  have h1 := h (lam := 0) (t := 2) (s := 1) two_pos
  have h2 := sc_capE_split_fixed (lam := 0) (t := 2) (s := 1) two_pos
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ) ^ 2 * scIobs 2) (Ioc 0 2) := integrableOn_const (by simp)
  rw [integral_add (sc_integrableOn_energy 0 2) hc, integral_const] at h1
  simp only [measureReal_restrict_apply_univ, smul_eq_mul, Real.volume_real_Ioc] at h1
  have hpos : 0 < scIobs 2 := by
    unfold scIobs
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (2:ℝ)) (fun y hy => ⟨?_, hy⟩))
      · simp
      · have : (0:ℝ) < y := lt_trans two_pos hy
        simp only [Function.mem_support]; positivity
    · exact ae_restrict_of_forall_mem measurableSet_Ioi (fun y _ => by positivity)
    · exact sc_integrableOn_iobs two_pos
  norm_num at h1
  linarith


/-! The frozen statements below parse `∫ y in Ioc 0 t, f y + c` as `∫ y in Ioc 0 t, (f y + c)`
(Mathlib integral notation has body precedence 60), which is FALSE. The `_fixed` versions above
(integral parenthesised) are fully proved. -/

theorem sc_capH0_split {lam t s : ℝ} (ht : 0 < t) :
    capH0 lam t s = (∫ y in Ioc 0 t, ell lam y * rho4 y) +
      (ell lam t * chiSf 1 t + s * ∫ y in Ioi t, obsF t y * rho4 y) := by
  exact sc_capH0_split_fixed ht

theorem sc_capE_split {lam t s : ℝ} (ht : 0 < t) :
    capE lam t s = (∫ y in Ioc 0 t, 4 * y * scEllD lam y ^ 2 * rho4 y) + s ^ 2 * scIobs t := by
  exact sc_capE_split_fixed ht

end GwPaper.Sg
