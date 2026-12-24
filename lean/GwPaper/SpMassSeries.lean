-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScDensInt
import GwPaper.SpDens
import GwPaper.SpCapFeas

/-!
# SpMassSeries

Closed form of the ideal mass: `spMassIdeal λ t = Σ' poisW μ k · spG k t`.
Plan: split `Ioi 0 = Ioc 0 t ∪ Ioi t`. On `Ioc 0 t`: `integral_tsum` of nonnegative terms (`sp_hasSum_ell2_rho2`,
`ScDensInt.sc_integral_Ioc_densF`): `Σ poisW (1 - chiSf k t)`. On `Ioi t`: `ell2 λ t · e^{-t/2}` (`sp_integral_Ioi_rho2`)
`= Σ poisW μ k e^{-t/2}(t/2)^k/k!` (series of `ell2`) `= Σ poisW (chiSf k t - chiSf (k-1) t)`. Add termwise
(`chiSf k - (chiSf k - chiSf (k-1)) = …`, `spG`). Summability: `poisW` summable, `0 ≤ spG ≤ 1`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

private theorem spms_Ioc {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∫ u in Set.Ioc (0 : ℝ) t, ell2 lam u * rho2 u = ∑' k : ℕ, poisW (lam / 2) k * (1 - chiSf k t) := by
  have hμ : 0 ≤ lam / 2 := by positivity
  set F : ℕ → ℝ → ℝ := fun k y => poisW (lam / 2) k * densF k y with hF
  have hpt : ∀ y, ell2 lam y * rho2 y = ∑' k, F k y :=
    fun y => ((sp_hasSum_ell2_rho2 lam y).tsum_eq).symm
  have hint : ∀ k, Integrable (F k) (volume.restrict (Set.Ioc 0 t)) :=
    fun k => (GwPaper.Sg.sc_integrableOn_densF_Ioc k t).const_mul _
  have hnk : ∀ k, ∫ y in Set.Ioc 0 t, F k y = poisW (lam / 2) k * (1 - chiSf k t) := by
    intro k
    simp only [hF]
    rw [integral_const_mul, GwPaper.Sg.sc_integral_Ioc_densF _ ht]
  have hnorm : ∀ k, ∫ y in Set.Ioc 0 t, ‖F k y‖ = poisW (lam / 2) k * (1 - chiSf k t) := by
    intro k
    rw [← hnk k]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
    have h0 : 0 ≤ F k y :=
      mul_nonneg (poisW_nonneg hμ k) (densF_nonneg _ (le_of_lt hy.1))
    simpa using abs_of_nonneg h0
  have hle : ∀ k, 0 ≤ 1 - chiSf k t := fun k => by linarith [chiSf_le_one k ht]
  have hsum : Summable (fun k => ∫ y in Set.Ioc 0 t, ‖F k y‖) := by
    simp_rw [hnorm]
    refine (summable_poisW (lam / 2)).of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    · exact mul_nonneg (poisW_nonneg hμ k) (hle k)
    · have := chiSf_nonneg k ht
      have := poisW_nonneg hμ k
      nlinarith
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  simp_rw [← hpt] at h1
  rw [← h1]
  simp_rw [hnk]

theorem sp_G_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ spG k t := by
  cases k with
  | zero => simp [spG]
  | succ k => simp only [spG]; linarith [chiSf_le_one k ht]

theorem sp_G_le_one (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : spG k t ≤ 1 := by
  cases k with
  | zero => simp [spG]
  | succ k => simp only [spG]; linarith [chiSf_nonneg k ht]

theorem sp_G_anti (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : spG (k + 1) t ≤ spG k t := by
  cases k with
  | zero => simp only [spG]; linarith [chiSf_nonneg 0 ht]
  | succ k =>
    simp only [spG]
    linarith [chiSf_mono_index ht (Nat.le_succ k)]

private theorem spms_term {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (1 - chiSf k t) + Real.exp (-(t / 2)) * (t / 2) ^ k / (k.factorial : ℝ) = spG k t := by
  cases k with
  | zero =>
    simp [spG, chiSf, GwQ1.tailPoly]
  | succ k =>
    have h := chiSf_succ_sub k t
    simp only [spG]
    have : Real.exp (-(t / 2)) * (t / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)
        = Real.exp (-(t / 2)) * ((t / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
    rw [this]
    linarith

theorem sp_massIdeal_eq {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    spMassIdeal lam t = ∑' k : ℕ, poisW (lam / 2) k * spG k t := by
  have ht0 : 0 ≤ t := ht.le
  have hμ : 0 ≤ lam / 2 := by positivity
  have hcont : Continuous (spProfP lam t) := by
    unfold spProfP
    exact (sp_continuous_ell2 lam).comp (continuous_id.min continuous_const)
  have hbdd : IntegrableOn (fun u => spProfP lam t u * rho2 u) (Set.Ioi 0) := by
    refine sp_integrableOn_bdd_mul_rho2 hcont.measurable (B := ell2 lam t) (fun u hu => ?_)
    have hp := sp_ell2_pos lam (min u t) hlam (le_min hu ht0)
    rw [abs_of_pos (by unfold spProfP; exact hp)]
    unfold spProfP
    exact sp_ell2_monoOn hlam (show min u t ∈ Set.Ici 0 from le_min hu ht0)
      (show t ∈ Set.Ici 0 from ht0) (min_le_right _ _)
  have hsplit : Set.Ioc (0 : ℝ) t ∪ Set.Ioi t = Set.Ioi 0 := Ioc_union_Ioi_eq_Ioi ht0
  unfold spMassIdeal
  rw [← hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hbdd.mono_set (by rw [← hsplit]; exact subset_union_left))
    (hbdd.mono_set (by rw [← hsplit]; exact subset_union_right))]
  have h1 : ∫ u in Set.Ioc (0 : ℝ) t, spProfP lam t u * rho2 u
      = ∫ u in Set.Ioc (0 : ℝ) t, ell2 lam u * rho2 u := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    simp only [spProfP, min_eq_left hu.2]
  have h2 : ∫ u in Set.Ioi t, spProfP lam t u * rho2 u = ell2 lam t * Real.exp (-t / 2) := by
    rw [← sp_integral_Ioi_rho2 ht0, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    simp only [spProfP, min_eq_right (le_of_lt (show t < u from hu))]
  rw [h1, h2, spms_Ioc hlam ht0]
  -- series for the tail
  have h3 := (sp_hasSum_ell2_rho2 lam t).mul_left 2
  have hrt : ell2 lam t * Real.exp (-t / 2) = 2 * (ell2 lam t * rho2 t) := by
    unfold rho2; ring
  have h4 : ∀ k : ℕ, 2 * (poisW (lam / 2) k * densF k t)
      = poisW (lam / 2) k * (Real.exp (-(t / 2)) * (t / 2) ^ k / (k.factorial : ℝ)) := by
    intro k
    unfold GwQ1.densF
    field_simp
  simp_rw [h4] at h3
  rw [hrt, ← h3.tsum_eq]
  have hs1 : Summable (fun k : ℕ => poisW (lam / 2) k * (1 - chiSf k t)) := by
    refine (summable_poisW (lam / 2)).of_nonneg_of_le
      (fun k => mul_nonneg (poisW_nonneg hμ k) (by linarith [chiSf_le_one k ht0])) (fun k => ?_)
    have := chiSf_nonneg k ht0
    have := poisW_nonneg hμ k
    nlinarith
  rw [← Summable.tsum_add hs1 h3.summable]
  refine tsum_congr (fun k => ?_)
  rw [← mul_add, spms_term ht0 k]

end GwPaper.Sp
