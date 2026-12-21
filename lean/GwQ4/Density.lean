-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ4.Gauss
import GwQ2.Numbers
import GwQ1.MaxTest

/-!
# (b) Densities and likelihood ratios; the bridge to Q2's `lamPop`

* `chi2_succ_eq_withDensity`: `chi2 (j+1) = (chi2 1).withDensity ((y/2)^j/(j+1)!)` (`y ≥ 0`).
* `withDensity_chi2_series`: for weights `a_j ≥ 0`,
 `(chi2 1).withDensity (Σ_j a_j (y/2)^j/(j+1)!) = Σ_j a_j • chi2 (j+1)`.
* `ncx2_eq_withDensity_chi2`: `ncx2 λ = (chi2 1).withDensity (ncx2LR λ)`,
 `ncx2LR λ y = Σ_j p_j(λ/2) (y/2)^j/(j+1)!` (the density ratio to `chi2 1`).
* `ncx2_eq_withDensity`: `ncx2 λ = volume.withDensity (ncx2Pdf λ)`,
 `ncx2Pdf λ x = Σ_j p_j(λ/2) chiDens (j+1) x` (Poisson mixture of the chi-square densities).
* Q2 bridge: `chi4 = chi2 1`; `Rdepth D · gOrient c = lamOf D c`;
 `chi4.withDensity (lamPop D) = Σ_j w_j • chi2 (j+1)`;
 `popMix_eq`: `chi4.withDensity (lamPop D) A = ∫_0^1 ncx2 (λ(D,c)) A dc` (the planted law of Q2
 is the orientation mixture of the noncentral laws), `popMix_gauss`: the same with the Gaussian
 laws `‖Z + sig c‖²`; `lamPop_integrable`, `lamPop_integral` discharge Q2's hypotheses
 `hΛi`, `hΛ1` for every `D`.
-/

open MeasureTheory Real Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace GwQ1

/-- `j`-th likelihood-ratio term `(y⁺/2)^j / (j+1)!`. -/
def lrTerm (j : ℕ) (y : ℝ) : ℝ := (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ)

lemma lrTerm_nonneg (j : ℕ) (y : ℝ) : 0 ≤ lrTerm j y := by
  unfold lrTerm
  have : 0 ≤ max y 0 := le_max_right _ _
  positivity

lemma measurable_lrTerm (j : ℕ) : Measurable (lrTerm j) := by
  unfold lrTerm
  exact (((continuous_id.max continuous_const).div_const 2).pow j |>.div_const _).measurable

/-- `chiDens (j+1) y = chiDens 1 y · (y⁺/2)^j/(j+1)!`. -/
lemma chiDens_succ (j : ℕ) (y : ℝ) : chiDens (j + 1) y = chiDens 1 y * lrTerm j y := by
  unfold chiDens lrTerm
  by_cases hy : 0 < y
  · simp only [hy, ite_true, max_eq_left hy.le, densF, Nat.factorial_one, Nat.cast_one]
    ring
  · simp [hy]

/-- `chi2 (j+1)` has density `(y⁺/2)^j/(j+1)!` with respect to `chi2 1`. -/
theorem chi2_succ_eq_withDensity (j : ℕ) :
    chi2 (j + 1) = (chi2 1).withDensity (fun y => ENNReal.ofReal (lrTerm j y)) := by
  simp only [chi2]
  rw [← withDensity_mul volume (measurable_chiDens 1).ennreal_ofReal
    (measurable_lrTerm j).ennreal_ofReal]
  congr 1
  funext y
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (chiDens_nonneg 1 y), chiDens_succ]

/-- Series of chi-square laws as a density with respect to `chi2 1`. -/
theorem withDensity_chi2_series (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hs : ∀ y : ℝ, Summable fun j => a j * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ)) :
    (chi2 1).withDensity
        (fun y => ENNReal.ofReal (∑' j, a j * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ))) =
      Measure.sum (fun j => ENNReal.ofReal (a j) • chi2 (j + 1)) := by
  have hfun : (fun y => ENNReal.ofReal (∑' j, a j * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ))) =
      ∑' j, (fun y => ENNReal.ofReal (a j) * ENNReal.ofReal (lrTerm j y)) := by
    funext y
    rw [ENNReal.tsum_apply, ENNReal.ofReal_tsum_of_nonneg
      (fun j => by have := lrTerm_nonneg j y; have := ha j; unfold lrTerm at *; positivity) (hs y)]
    congr 1
    funext j
    rw [← ENNReal.ofReal_mul (ha j), lrTerm, mul_div_assoc]
  rw [hfun, withDensity_tsum (f := fun j y => ENNReal.ofReal (a j) * ENNReal.ofReal (lrTerm j y))
    (fun j => (measurable_lrTerm j).ennreal_ofReal.const_mul _)]
  congr 1
  funext j
  rw [chi2_succ_eq_withDensity j, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  rfl

lemma poisW_le_one {μ : ℝ} (hμ : 0 ≤ μ) (j : ℕ) : poisW μ j ≤ 1 := by
  have := le_hasSum (hasSum_poisW μ) j (fun i _ => poisW_nonneg hμ i)
  exact this

/-- Density ratio of `ncx2 λ` to `chi2 1`: `Σ_j p_j(λ/2) (y⁺/2)^j/(j+1)!`. -/
def ncx2LR (lam : ℝ≥0) (y : ℝ) : ℝ :=
  ∑' j : ℕ, poisW ((lam : ℝ) / 2) j * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ)

lemma summable_ncx2LR (lam : ℝ≥0) (y : ℝ) :
    Summable fun j : ℕ => poisW ((lam : ℝ) / 2) j * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ) := by
  have hμ : 0 ≤ (lam : ℝ) / 2 := by positivity
  have ht : 0 ≤ max y 0 / 2 := by have := le_max_right y 0; positivity
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    (Real.summable_pow_div_factorial (max y 0 / 2))
  · have := poisW_nonneg hμ j; positivity
  · have hw := poisW_le_one hμ j
    have hw0 := poisW_nonneg hμ j
    have hf : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    have hfp : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hp : 0 ≤ (max y 0 / 2) ^ j := pow_nonneg ht j
    calc poisW ((lam : ℝ) / 2) j * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ)
        ≤ 1 * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ) := by gcongr
      _ ≤ (max y 0 / 2) ^ j / (j.factorial : ℝ) := by
          rw [one_mul]; exact div_le_div_of_nonneg_left hp hfp hf

lemma ncx2LR_nonneg (lam : ℝ≥0) (y : ℝ) : 0 ≤ ncx2LR lam y :=
  tsum_nonneg fun j => by
    have := poisW_nonneg (show 0 ≤ (lam : ℝ) / 2 by positivity) j
    have : 0 ≤ max y 0 := le_max_right _ _
    positivity

lemma ncx2LR_mono (lam : ℝ≥0) : Monotone (ncx2LR lam) := by
  intro y y' hyy
  unfold ncx2LR
  refine (summable_ncx2LR lam y).tsum_le_tsum (fun j => ?_) (summable_ncx2LR lam y')
  have h0 : 0 ≤ max y 0 / 2 := by have := le_max_right y 0; positivity
  have h1 : max y 0 / 2 ≤ max y' 0 / 2 := by gcongr
  have := poisW_nonneg (show 0 ≤ (lam : ℝ) / 2 by positivity) j
  gcongr

lemma measurable_ncx2LR (lam : ℝ≥0) : Measurable (ncx2LR lam) := (ncx2LR_mono lam).measurable

/-- **(b), ratio form.** `ncx2 λ = (chi2 1).withDensity (ncx2LR λ)`. -/
theorem ncx2_eq_withDensity_chi2 (lam : ℝ≥0) :
    ncx2 lam = (chi2 1).withDensity (fun y => ENNReal.ofReal (ncx2LR lam y)) := by
  rw [ncx2]
  exact (withDensity_chi2_series _ (poisW_nonneg (by positivity)) (summable_ncx2LR lam)).symm

/-- Lebesgue density of `ncx2 λ`: the Poisson(λ/2) mixture of the `chi2 (j+1)` densities. -/
def ncx2Pdf (lam : ℝ≥0) (x : ℝ) : ℝ := ∑' j : ℕ, poisW ((lam : ℝ) / 2) j * chiDens (j + 1) x

lemma ncx2Pdf_eq (lam : ℝ≥0) (x : ℝ) : ncx2Pdf lam x = chiDens 1 x * ncx2LR lam x := by
  unfold ncx2Pdf ncx2LR
  rw [← tsum_mul_left]
  congr 1
  funext j
  rw [chiDens_succ, lrTerm]
  ring

/-- **(b), Lebesgue form.** `ncx2 λ = volume.withDensity (ncx2Pdf λ)`. -/
theorem ncx2_eq_withDensity (lam : ℝ≥0) :
    ncx2 lam = volume.withDensity (fun x => ENNReal.ofReal (ncx2Pdf lam x)) := by
  rw [ncx2_eq_withDensity_chi2, chi2, ← withDensity_mul volume
    (measurable_chiDens 1).ennreal_ofReal (measurable_ncx2LR lam).ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (chiDens_nonneg 1 x), ncx2Pdf_eq]

/-! ## Bridge to Q2 (`GwQ2.chi4`, `GwQ2.lamPop`) -/

/-- Q2's null law is `chi2 1`. -/
theorem chi4_eq_chi2 : GwQ2.chi4 = chi2 1 := by
  unfold GwQ2.chi4 chi2
  congr 1
  funext y
  congr 1
  unfold GwQ2.chi4Pdf chiDens densF
  by_cases hy : 0 < y
  · rw [ite_cond_eq_true _ _ (eq_true hy.le), ite_cond_eq_true _ _ (eq_true hy), neg_div]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one]
    ring
  · rcases eq_or_lt_of_le (not_lt.1 hy) with h | h
    · simp [h]
    · simp [hy, not_le.2 h]

/-- Q2's noncentrality `R(D) g(c)` is Q1's `λ(D, c)`. -/
theorem lamOf_eq_Q2 (D c : ℝ) : GwQ2.Rdepth D * GwQ2.gOrient c = lamOf D c := by
  unfold GwQ2.Rdepth GwQ2.gOrient lamOf Rdepth gOrient
  ring

/-- Q2's planted law is the `w_j` mixture of `chi2 (j+1)`. -/
theorem lamPop_withDensity (D : ℝ) :
    GwQ2.chi4.withDensity (fun y => ENNReal.ofReal (GwQ2.lamPop D y)) =
      Measure.sum (fun j => ENNReal.ofReal (GwQ2.wPois D j) • chi2 (j + 1)) := by
  rw [chi4_eq_chi2]
  exact withDensity_chi2_series _ (GwQ2.wPois_nonneg D) (GwQ2.lamPop_summable D)

lemma continuous_poisW_lamOf (D : ℝ) (j : ℕ) : Continuous fun c => poisW (lamOf D c / 2) j := by
  unfold poisW lamOf gOrient Rdepth; fun_prop

/-- `∫_0^1 p_j(λ(D,c)/2) dc = w_j` (Q2's population weight). -/
theorem lintegral_poisW_eq_wPois (D : ℝ) (j : ℕ) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (poisW (lamOf D c / 2) j) =
      ENNReal.ofReal (GwQ2.wPois D j) := by
  have hcont := continuous_poisW_lamOf D j
  have hnn : ∀ c, 0 ≤ poisW (lamOf D c / 2) j :=
    fun c => poisW_nonneg (by have := lamOf_nonneg D c; positivity) j
  have hw : GwQ2.wPois D j = ∫ c in Ioc (0 : ℝ) 1, poisW (lamOf D c / 2) j := by
    rw [GwQ2.wPois, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc (fun c _ => ?_)
    simp only [poisW, lamOf_eq_Q2]
  rw [hw, ofReal_integral_eq_lintegral_ofReal
    ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self) (Eventually.of_forall hnn)]
  exact (setLIntegral_congr Ioc_ae_eq_Icc).symm

lemma measurable_poisW_lamOf (D : ℝ) (j : ℕ) :
    Measurable fun c => ENNReal.ofReal (poisW (((lamOf D c).toNNReal : ℝ) / 2) j) := by
  simp only [Real.coe_toNNReal _ (lamOf_nonneg D _)]
  exact (continuous_poisW_lamOf D j).measurable.ennreal_ofReal

/-- **Q2's planted law is the orientation mixture of the noncentral laws**: for every measurable
`A`, `(chi4.withDensity Λ)(A) = ∫_0^1 ncx2(λ(D,c))(A) dc`, `Λ = lamPop D`. -/
theorem popMix_eq (D : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    ∫⁻ c in Icc (0 : ℝ) 1, ncx2 (lamOf D c).toNNReal A =
      GwQ2.chi4.withDensity (fun y => ENNReal.ofReal (GwQ2.lamPop D y)) A := by
  rw [lamPop_withDensity, Measure.sum_apply _ hA]
  simp only [ncx2, Measure.sum_apply _ hA, smul_apply, smul_eq_mul]
  rw [lintegral_tsum (fun j => ((measurable_poisW_lamOf D j).mul_const _).aemeasurable)]
  congr 1
  funext j
  rw [lintegral_mul_const _ (measurable_poisW_lamOf D j)]
  simp only [Real.coe_toNNReal _ (lamOf_nonneg D _)]
  rw [lintegral_poisW_eq_wPois]

/-- **The same with the Gaussian data model**: for any signal family with `‖sig c‖² = λ(D,c)`,
`(chi4.withDensity Λ)(A) = ∫_0^1 P(‖Z + sig c‖² ∈ A) dc`, `Z ~ N(0, I₄)`. -/
theorem popMix_gauss (D : ℝ) (sig : ℝ → EuclideanSpace ℝ (Fin 4))
    (hsig : ∀ c ∈ Icc (0 : ℝ) 1, ‖sig c‖ ^ 2 = lamOf D c) (A : Set ℝ) (hA : MeasurableSet A) :
    ∫⁻ c in Icc (0 : ℝ) 1,
        (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (fun z => ‖z + sig c‖ ^ 2) A =
      GwQ2.chi4.withDensity (fun y => ENNReal.ofReal (GwQ2.lamPop D y)) A := by
  rw [← popMix_eq D A hA]
  refine setLIntegral_congr_fun measurableSet_Icc (fun c hc => ?_)
  rw [law_norm_sq_add_eq_ncx2 (sig c) (lamOf D c).toNNReal
    (by rw [hsig c hc, Real.coe_toNNReal _ (lamOf_nonneg D c)])]

/-- `∫ Λ dchi4 = 1` in `ℝ≥0∞`. -/
theorem lamPop_lintegral (D : ℝ) : ∫⁻ y, ENNReal.ofReal (GwQ2.lamPop D y) ∂GwQ2.chi4 = 1 := by
  have h := popMix_eq D univ MeasurableSet.univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h]
  simp [measure_univ, Real.volume_Icc]

/-- Q2's hypothesis `hΛi`, proved: `Λ = lamPop D` is integrable for `chi4`. -/
theorem lamPop_integrable (D : ℝ) : Integrable (GwQ2.lamPop D) GwQ2.chi4 := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (GwQ2.lamPop_measurable D).aestronglyMeasurable
    (Eventually.of_forall (GwQ2.lamPop_nonneg D))).1 ?_
  rw [lamPop_lintegral]; exact ENNReal.one_ne_top

/-- Q2's hypothesis `hΛ1`, proved: `∫ Λ dchi4 = 1`. -/
theorem lamPop_integral (D : ℝ) : ∫ y, GwQ2.lamPop D y ∂GwQ2.chi4 = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (GwQ2.lamPop_nonneg D))
    (GwQ2.lamPop_measurable D).aestronglyMeasurable, lamPop_lintegral]
  simp

end GwQ1
