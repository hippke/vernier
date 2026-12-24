-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpDens
import GwPaper.SpMassSeries

/-!
# SpSqSeries

Closed form of the ideal second moment: `spSqIdeal λ t = e^{-λ} Σ' a_k μ^k spG k t`.
Plan: as `SpMassSeries` with `sp_hasSum_sq_rho2` on `Ioc 0 t` and `ell2 λ t² e^{-t/2}` on `Ioi t`, where
`ell2 λ t² = e^{-λ} Σ a_k/k! (λt/4)^k` (`sp_hasSum_besF0_sq`) and `a_k/k! (λt/4)^k e^{-t/2} = a_k μ^k (chiSf k - chiSf (k-1))`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

private lemma spsq_term (lam t : ℝ) (k : ℕ) :
    Real.exp (-lam) * (spA k * (lam / 2) ^ k) * (1 - chiSf k t)
      + Real.exp (-lam) * Real.exp (-t / 2) * (spA k / (k.factorial : ℝ) * (lam * t / 4) ^ k)
    = Real.exp (-lam) * (spA k * (lam / 2) ^ k * spG k t) := by
  have hz : (lam * t / 4) ^ k = (lam / 2) ^ k * (t / 2) ^ k := by
    rw [← mul_pow]; congr 1; ring
  rw [hz]
  cases k with
  | zero =>
    have h0 : spA 0 = 1 := by simp [spA]
    simp only [spG, h0, pow_zero, Nat.factorial_zero, Nat.cast_one]
    unfold GwQ1.chiSf GwQ1.tailPoly
    simp [neg_div]
    ring
  | succ m =>
    have h1 := GwQ1.tailPoly_succ m t
    simp only [spG]
    have h2 : chiSf (m + 1) t = chiSf m t + Real.exp (-t / 2) * ((t / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      unfold GwQ1.chiSf
      rw [h1, show -t / 2 = -(t / 2) by ring]
      ring
    rw [h2]
    field_simp
    ring

theorem sp_sqIdeal_eq {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    spSqIdeal lam t = Real.exp (-lam) * ∑' k : ℕ, spA k * (lam / 2) ^ k * spG k t := by
  have hA : ∀ k, 0 ≤ spA k := fun k => by unfold spA; positivity
  have hT : ∀ k, 0 ≤ Real.exp (-lam) * (spA k * (lam / 2) ^ k) := fun k => by
    have := hA k
    have : 0 ≤ (lam / 2) ^ k := pow_nonneg (by linarith) k
    positivity
  have hdens : ∀ k u, 0 ≤ u → 0 ≤ densF k u := fun k u hu => by unfold GwQ1.densF; positivity
  -- ell2 facts
  have hell_nn : ∀ u, 0 ≤ u → 0 ≤ ell2 lam u := fun u hu => (sp_ell2_pos lam u hlam hu).le
  have hell_le : ∀ u, 0 ≤ u → u ≤ t → ell2 lam u ≤ ell2 lam t := fun u hu hut =>
    sp_ell2_monoOn hlam (Set.mem_Ici.2 hu) (Set.mem_Ici.2 ht.le) hut
  have hcont : Continuous (ell2 lam) := sp_continuous_ell2 lam
  -- split
  have hprof_cont : Continuous (spProfP lam t) := by
    unfold spProfP; exact hcont.comp (continuous_id.min continuous_const)
  have hint_all : IntegrableOn (fun u => spProfP lam t u ^ 2 * rho2 u) (Ioi 0) := by
    refine sp_integrableOn_bdd_mul_rho2 ((hprof_cont.pow 2).measurable) (B := ell2 lam t ^ 2) ?_
    intro u hu
    unfold spProfP
    have h1 : 0 ≤ ell2 lam (min u t) := hell_nn _ (le_min hu ht.le)
    have h2 : ell2 lam (min u t) ≤ ell2 lam t := hell_le _ (le_min hu ht.le) (min_le_right _ _)
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ h1 h2 2
  have hsplit : spSqIdeal lam t = (∫ u in Ioc 0 t, spProfP lam t u ^ 2 * rho2 u)
      + ∫ u in Ioi t, spProfP lam t u ^ 2 * rho2 u := by
    unfold spSqIdeal
    rw [← Ioc_union_Ioi_eq_Ioi ht.le]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (fun x hx => lt_trans ht hx))
  -- Ioc part
  set F : ℕ → ℝ → ℝ := fun k u => Real.exp (-lam) * (spA k * (lam / 2) ^ k * densF k u) with hF
  have hFc : ∀ k, F k = fun u => (Real.exp (-lam) * (spA k * (lam / 2) ^ k)) * densF k u := by
    intro k; funext u; simp only [hF]; ring
  have hFint : ∀ k, IntegrableOn (F k) (Ioc 0 t) := by
    intro k; rw [hFc k]; exact (sc_integrableOn_densF_Ioc k t).const_mul _
  have hFnn : ∀ k, ∀ u ∈ Ioc 0 t, 0 ≤ F k u := by
    intro k u hu
    rw [hFc k]; exact mul_nonneg (hT k) (hdens k u hu.1.le)
  have hFI : ∀ k, ∫ u in Ioc 0 t, F k u = Real.exp (-lam) * (spA k * (lam / 2) ^ k) * (1 - chiSf k t) := by
    intro k; rw [hFc k, integral_const_mul, sc_integral_Ioc_densF k ht.le]
  set g : ℝ → ℝ := fun u => ell2 lam u ^ 2 * rho2 u with hg
  have hgint : IntegrableOn g (Ioc 0 t) := by
    have hr : IntegrableOn (fun u => ell2 lam t ^ 2 * rho2 u) (Ioc 0 t) :=
      ((sp_integrableOn_rho2 (le_refl (0:ℝ))).mono_set Ioc_subset_Ioi_self).const_mul _
    refine Integrable.mono' hr ((hcont.pow 2).measurable.mul (by unfold rho2; fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h1 := hell_nn u hu.1.le
    have h2 := hell_le u hu.1.le hu.2
    have h3 := sp_rho2_nonneg u
    simp only [hg, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 2) h3
  have hFsum : ∀ u, HasSum (fun k => F k u) (g u) := fun u => sp_hasSum_sq_rho2 lam u
  have hsumInt : Summable (fun k => ∫ u in Ioc 0 t, ‖F k u‖) := by
    have hnorm : ∀ k, ∫ u in Ioc 0 t, ‖F k u‖ = ∫ u in Ioc 0 t, F k u := by
      intro k
      refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
      exact Real.norm_of_nonneg (hFnn k u hu)
    simp_rw [hnorm]
    refine summable_of_sum_range_le (c := ∫ u in Ioc 0 t, g u) (fun k => integral_nonneg_of_ae ?_) (fun n => ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hFnn k u hu
    · rw [← integral_finsetSum _ (fun k _ => hFint k)]
      refine integral_mono_of_nonneg ?_ hgint ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact Finset.sum_nonneg (fun k _ => hFnn k u hu)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact sum_le_hasSum (Finset.range n) (fun k _ => hFnn k u hu) (hFsum u)
  have hH := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioc 0 t)) (F := F)
    hFint hsumInt
  have htsum : ∫ u in Ioc 0 t, (∑' k, F k u) = ∫ u in Ioc 0 t, spProfP lam t u ^ 2 * rho2 u := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    rw [(hFsum u).tsum_eq]
    simp only [hg, spProfP, min_eq_left hu.2]
  rw [htsum] at hH
  simp_rw [hFI] at hH
  have hIoi : ∫ u in Ioi t, spProfP lam t u ^ 2 * rho2 u = ell2 lam t ^ 2 * Real.exp (-t / 2) := by
    have : ∫ u in Ioi t, spProfP lam t u ^ 2 * rho2 u = ∫ u in Ioi t, ell2 lam t ^ 2 * rho2 u := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      simp only [spProfP, min_eq_right (le_of_lt (Set.mem_Ioi.1 hu))]
    rw [this, integral_const_mul, sp_integral_Ioi_rho2 ht.le]
  have hH2 : HasSum (fun k : ℕ => Real.exp (-lam) * Real.exp (-t / 2) * (spA k / (k.factorial : ℝ) * (lam * t / 4) ^ k))
      (ell2 lam t ^ 2 * Real.exp (-t / 2)) := by
    have := (sp_hasSum_besF0_sq (lam * t / 4)).mul_left (Real.exp (-lam) * Real.exp (-t / 2))
    convert this using 1
    rw [sp_ell2_eq, mul_pow, ← Real.exp_natCast_mul]
    rw [show ((2:ℕ) : ℝ) * (-lam / 2) = -lam by push_cast; ring]
    ring
  have hTot := hH.add hH2
  simp_rw [spsq_term] at hTot
  rw [hsplit, hIoi, ← hTot.tsum_eq, tsum_mul_left]

end GwPaper.Sp
