-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScCapSplit
import GwPaper.ScObsParts

/-!
# Sc package `ScCapForms`: closed forms of `capH0` and `capE`

* `capH0 λ t 0 = 1 - Qtail(t;λ) + ℓ(λ,t) e^{-t/2}(1 + t/2)` (the frozen `capH0_plain` of ScMain);
* `capH0 λ t s = capH0 λ t 0 + s scIobs t`;
* `capE λ t 0 = scCapE0 λ t`; `capE λ t s = capE λ t 0 + s² scIobs t`.

Source: `ScDefs.lean` header; the S2 certificate verifier step 4 (`H0_cap = 1 - Qtail + L4 Q0`, `+ s Iobs`,
`Eg = Eg_cap + s² Iobs`).

## Proof plan
Rewrite with `sc_capH0_split`, `sc_integral_Ioc_ell_rho4`, `sc_chiSf_one`, `sc_integral_obsF_rho4`
(and the same at `s = 0`, `zero_mul`), `ring`; energy: `sc_capE_split`, `sc_integral_Ioc_energy`, `ring`.
-/

open Real MeasureTheory Set GwQ1

namespace GwPaper.Sg

-- Local copies (proved in ScCapSplit as sc_cf_capH0_split / sc_cf_capE_split; that olean is stale).

theorem sc_cf_capH0_split {lam t s : ℝ} (ht : 0 < t) :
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

theorem sc_cf_capE_split {lam t s : ℝ} (ht : 0 < t) :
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

theorem sc_capH0_plain_closed {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    capH0 lam t 0 = 1 - Qtail t lam + ell lam t * (Real.exp (-t / 2) * (1 + t / 2)) := by
  have h0 := sc_cf_capH0_split (lam := lam) (t := t) (s := 0) ht
  rw [h0, sc_integral_Ioc_ell_rho4 hlam ht.le, sc_chiSf_one]
  ring

theorem sc_capH0_obs {lam t : ℝ} (ht : 0 < t) (s : ℝ) :
    capH0 lam t s = capH0 lam t 0 + s * scIobs t := by
  have h1 := sc_cf_capH0_split (lam := lam) (t := t) (s := s) ht
  have h0 := sc_cf_capH0_split (lam := lam) (t := t) (s := 0) ht
  rw [h1, h0, sc_integral_obsF_rho4 ht]
  ring

theorem sc_capE_plain {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) : capE lam t 0 = scCapE0 lam t := by
  rw [sc_cf_capE_split ht, sc_integral_Ioc_energy hlam ht.le]
  ring

theorem sc_capE_obs {lam t : ℝ} (ht : 0 < t) (s : ℝ) :
    capE lam t s = capE lam t 0 + s ^ 2 * scIobs t := by
  have h1 := sc_cf_capE_split (lam := lam) (t := t) (s := s) ht
  have h0 := sc_cf_capE_split (lam := lam) (t := t) (s := 0) ht
  rw [h1, h0]
  ring

end GwPaper.Sg
