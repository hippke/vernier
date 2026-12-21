-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ4.Density
import GwQ4.GaussModel
import GwQ2.Model

/-!
# Null and population-alternative laws of the independent-cell model as Gaussian data

With `Q̄ = chi4.withDensity (lamPop D)`:

* `gaussCells_null_Q2`: `gaussCells n 0 = GwQ2.nullLaw n chi4` (all cells `‖Z_i‖²`);
* `altLaw_eq_popPowerG`: for every measurable event `A` and every signal family with
 `‖sig c‖² = λ(D, c)`, `GwQ2.altLaw n chi4 Q̄ A = popPowerG n sig A`
 `= (1/n) Σ_u ∫_0^1 P(( ‖Z_i + 1{i=u} sig c‖² )_i ∈ A) dc`.

So the statement "every test of size ≤ α under `nullLaw` has power < β under `altLaw`" is a
statement about the Gaussian data model (independent standard Gaussian vectors in `ℝ⁴`, signal of
squared norm `λ(D,c)` in a uniformly chosen cell, orientation `c ~ U(0,1)`).
-/

open MeasureTheory Real Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace GwQ1

lemma sigmaFinite_update {n : ℕ} (u : Fin n) (ν Q : Measure ℝ) [SigmaFinite ν] [SigmaFinite Q] :
    ∀ i, SigmaFinite (Function.update (fun _ : Fin n => ν) u Q i) := by
  intro i
  rcases eq_or_ne i u with rfl | h
  · rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; infer_instance

lemma prod_update_apply {n : ℕ} (u : Fin n) (ν Q : Measure ℝ) (s : Fin n → Set ℝ) :
    ∏ i, (Function.update (fun _ : Fin n => ν) u Q i) (s i) =
      Q (s u) * ∏ i ∈ Finset.univ.erase u, ν (s i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- `Measure.pi` is linear (for countable sums) in one coordinate. -/
theorem pi_update_sum {n : ℕ} (u : Fin n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (r : ℕ → ℝ≥0∞) (μ : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hQ : IsFiniteMeasure (Measure.sum fun j => r j • μ j)) :
    Measure.pi (Function.update (fun _ : Fin n => ν) u (Measure.sum fun j => r j • μ j)) =
      Measure.sum (fun j => r j • Measure.pi (Function.update (fun _ : Fin n => ν) u (μ j))) := by
  have := sigmaFinite_update u ν (Measure.sum fun j => r j • μ j)
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs), prod_update_apply,
    Measure.sum_apply _ (hs u), ← ENNReal.tsum_mul_right]
  congr 1
  funext j
  have := sigmaFinite_update u ν (μ j)
  rw [smul_apply, smul_eq_mul, Measure.pi_pi, prod_update_apply, smul_apply, smul_eq_mul,
    mul_assoc]

/-- Orientation average of a Poisson-weighted family: `∫_0^1 Σ_j p_j(λ_c/2) P_j(A) dc = Σ_j w_j P_j(A)`. -/
theorem mix_lintegral {β : Type*} [MeasurableSpace β] (D : ℝ) (P : ℕ → Measure β) (A : Set β)
    (hA : MeasurableSet A) :
    ∫⁻ c in Icc (0 : ℝ) 1,
        (Measure.sum fun j => ENNReal.ofReal (poisW (((lamOf D c).toNNReal : ℝ) / 2) j) • P j) A =
      (Measure.sum fun j => ENNReal.ofReal (GwQ2.wPois D j) • P j) A := by
  simp only [Measure.sum_apply _ hA, smul_apply, smul_eq_mul]
  rw [lintegral_tsum (fun j => ((measurable_poisW_lamOf D j).mul_const _).aemeasurable)]
  congr 1
  funext j
  rw [lintegral_mul_const _ (measurable_poisW_lamOf D j)]
  simp only [Real.coe_toNNReal _ (lamOf_nonneg D _)]
  rw [lintegral_poisW_eq_wPois]

instance isProbabilityMeasure_lamPop (D : ℝ) :
    IsProbabilityMeasure (GwQ2.chi4.withDensity fun y => ENNReal.ofReal (GwQ2.lamPop D y)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lamPop_lintegral]⟩

/-- **Planted cell `u`, orientation-averaged**: the c-average of the Gaussian planted laws is Q2's
`plantedLaw` with `Q = chi4.withDensity (lamPop D)`. -/
theorem planted_gauss (n : ℕ) (u : Fin n) (D : ℝ) (sig : ℝ → E4)
    (hsig : ∀ c ∈ Icc (0 : ℝ) 1, ‖sig c‖ ^ 2 = lamOf D c) (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A) :
    ∫⁻ c in Icc (0 : ℝ) 1, gaussCells n (plant n u (sig c)) A =
      GwQ2.plantedLaw n GwQ2.chi4
        (GwQ2.chi4.withDensity fun y => ENNReal.ofReal (GwQ2.lamPop D y)) u A := by
  have hfam : ∀ lam : ℝ≥0, altFam n u lam = Function.update (fun _ => chi2 1) u (ncx2 lam) := by
    intro lam; funext i
    by_cases h : i = u
    · subst h; simp [altFam]
    · simp [altFam, h]
  have hpt : ∀ c ∈ Icc (0 : ℝ) 1, gaussCells n (plant n u (sig c)) A =
      (Measure.sum fun j => ENNReal.ofReal (poisW (((lamOf D c).toNNReal : ℝ) / 2) j) •
        Measure.pi (Function.update (fun _ => chi2 1) u (chi2 (j + 1)))) A := by
    intro c hc
    have hl : ‖sig c‖₊ ^ 2 = (lamOf D c).toNNReal := by
      ext; push_cast; rw [hsig c hc, Real.coe_toNNReal _ (lamOf_nonneg D c)]
    rw [gaussCells_plant, hl, altLaw, hfam, ncx2,
      pi_update_sum u (chi2 1) _ _ (by rw [← ncx2]; infer_instance)]
  rw [setLIntegral_congr_fun measurableSet_Icc hpt, mix_lintegral D _ A hA, GwQ2.plantedLaw,
    lamPop_withDensity, chi4_eq_chi2,
    pi_update_sum u (chi2 1) _ _ (by rw [← lamPop_withDensity]; infer_instance)]

/-- Q2's null law is the Gaussian null model. -/
theorem gaussCells_null_Q2 (n : ℕ) : gaussCells n 0 = GwQ2.nullLaw n GwQ2.chi4 := by
  rw [gaussCells_null, nullLaw, GwQ2.nullLaw, chi4_eq_chi2]

/-- **Q2's population alternative is the Gaussian population model**: for every measurable event
`A`, `altLaw n chi4 (chi4.withDensity Λ) A = (1/n) Σ_u ∫_0^1 P_{u, sig c}(A) dc`. -/
theorem altLaw_eq_popPowerG (n : ℕ) (D : ℝ) (sig : ℝ → E4)
    (hsig : ∀ c ∈ Icc (0 : ℝ) 1, ‖sig c‖ ^ 2 = lamOf D c) (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A) :
    GwQ2.altLaw n GwQ2.chi4 (GwQ2.chi4.withDensity fun y => ENNReal.ofReal (GwQ2.lamPop D y)) A =
      popPowerG n sig A := by
  rw [GwQ2.altLaw, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
    Finset.mul_sum, popPowerG]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [planted_gauss n u D sig hsig A hA]

/-- The same with the standard signal direction `√λ e₁` (no hypothesis on the signal). -/
theorem altLaw_eq_popPowerG_std (n : ℕ) (D : ℝ) (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    GwQ2.altLaw n GwQ2.chi4 (GwQ2.chi4.withDensity fun y => ENNReal.ofReal (GwQ2.lamPop D y)) A =
      popPowerG n (sigStd D) A :=
  altLaw_eq_popPowerG n D (sigStd D) (fun c _ => norm_sigStd_sq D c) A hA

end GwQ1
