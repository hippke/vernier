-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.PhaseCeiling
import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Stretch Target A4.2: F-statistic (`χ²_4`) second-moment ceiling

This file formalizes the exact second-moment identity and multi-block / multi-cell TV ceiling
for the F-statistic (`2F ~ χ²_4(λ)` vs `χ²_4(0)`) used in the F-statistic second-moment ceiling:
1. `hyp0F1Two z = ∑' j, z ^ j / (j! * (j + 1)!) = ₀F₁(; 2; z)` and its Bessel identity
 `hyp0F1Two (x² / 4) = (2 / x) * I₁(x)` for `x > 0`.
2. `noncentralChiSquaredMeasure_four_eq_withDensity`:
 `χ²_4(λ)` has likelihood ratio `chiSq4LR lam y = exp (-λ/2) * ₀F₁(; 2; λ y / 4)` with respect
 to `χ²_4(0)`.
3. `integral_chiSq4LR_sq` (single block):
 `E_{χ²_4(0)}[(chiSq4LR lam Y)²] = ₀F₁(; 2; λ² / 4)`.
4. `integral_chiSq4LR_prod_sq` (`m` independent blocks):
 `E_{(χ²_4(0))^⊗m}[(∏_{r=1}^m chiSq4LR lam (Y r))²] = (₀F₁(; 2; λ² / 4)) ^ m`.
5. `statTvDist_fStatCellMixture_le` and `fStat_depth_ceiling` (`N` independent cells, `m` blocks
 per cell):
 `statTvDist P̄_F P₀_F ≤ (1/2) √((₀F₁(; 2; λ² / 4)^m - 1) / N)`,
 and any test of level `α` and power `≥ 1 - β` (with `0 ≤ 1 - α - β`) requires
 `1 + 4 N (1 - α - β)² ≤ ₀F₁(; 2; λ² / 4)^m`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace GWCeiling

/-! ### The hypergeometric function `₀F₁(; 2; z)` -/

/-- The hypergeometric function `₀F₁(; 2; z) = ∑_{j=0}^∞ z^j / (j! (j + 1)!)`. -/
def hyp0F1Two (z : ℝ) : ℝ :=
  ∑' j : ℕ, z ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))

theorem hasSum_hyp0F1Two_eq_regularized (z : ℝ) :
    HasSum (fun j : ℕ => z ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))
      (Complex.regularizedHGFun 0 {(2 : ℂ)} (z : ℂ)).re := by
  have h := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 2 z
  refine h.congr_fun fun j => ?_
  have hG : Real.Gamma ((2 : ℝ) + (j : ℝ)) = ((j + 1).factorial : ℝ) := by
    have h1 : (2 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_nat_eq_factorial]
  rw [hG]

theorem hyp0F1Two_eq_regularized (z : ℝ) :
    hyp0F1Two z = (Complex.regularizedHGFun 0 {(2 : ℂ)} (z : ℂ)).re :=
  (hasSum_hyp0F1Two_eq_regularized z).tsum_eq

theorem hasSum_hyp0F1Two (z : ℝ) :
    HasSum (fun j : ℕ => z ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) (hyp0F1Two z) := by
  rw [hyp0F1Two_eq_regularized]
  exact hasSum_hyp0F1Two_eq_regularized z

theorem summable_hyp0F1Two (z : ℝ) :
    Summable fun j : ℕ => z ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) :=
  (hasSum_hyp0F1Two z).summable

theorem continuous_hyp0F1Two : Continuous hyp0F1Two := by
  have hc : Continuous ((fun p : ℝ × ℝ => (Complex.regularizedHGFun 0 {(p.1 : ℂ)} (p.2 : ℂ)).re) ∘
      (fun z : ℝ => ((2 : ℝ), z))) :=
    Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (continuous_const.prodMk continuous_id)
  refine hc.congr fun z => ?_
  dsimp only [Function.comp_apply]
  rw [hyp0F1Two_eq_regularized]
  simp

@[fun_prop]
theorem measurable_hyp0F1Two : Measurable hyp0F1Two := continuous_hyp0F1Two.measurable

@[simp]
theorem hyp0F1Two_zero : hyp0F1Two 0 = 1 := by
  rw [hyp0F1Two, tsum_eq_single 0]
  · simp
  · intro j hj; simp [zero_pow hj]

theorem one_le_hyp0F1Two {z : ℝ} (hz : 0 ≤ z) : 1 ≤ hyp0F1Two z := by
  have h := le_hasSum (hasSum_hyp0F1Two z) 0 fun j _ => by positivity
  simpa using h

theorem hyp0F1Two_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ hyp0F1Two z :=
  le_trans zero_le_one (one_le_hyp0F1Two hz)

/-- For `x > 0`, `₀F₁(; 2; x² / 4) = (2 / x) * I₁(x)`. -/
theorem hyp0F1Two_eq_besselI_one {x : ℝ} (hx : 0 < x) :
    hyp0F1Two (x ^ 2 / 4) = (2 / x) * Real.besselI 1 x := by
  rw [hyp0F1Two_eq_regularized]
  have h := Real.regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI 2 hx
  have h1 : (1 - 2 : ℝ) = -1 := by norm_num
  have h2 : (2 - 1 : ℝ) = 1 := by norm_num
  rw [h1, h2, Real.rpow_neg_one, inv_div] at h
  simpa using h

/-! ### Beta-Bessel convolution identity -/

/-- The uniform probability measure on `(0, 1]`. -/
def uniformUnit : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

instance isProbabilityMeasure_uniformUnit : IsProbabilityMeasure uniformUnit := by
  constructor
  rw [uniformUnit, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

/-- Elementary Beta integral: `∫_0^1 (1 - s)^p s^q ds = p! q! / (p + q + 1)!`. -/
theorem beta_integral_nat (p q : ℕ) :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ p * s ^ q =
      ((p.factorial : ℝ) * (q.factorial : ℝ)) / (((p + q + 1).factorial : ℝ)) := by
  induction p generalizing q with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    rw [integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero q), sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hq : ((q.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero q)
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hq, hq1]
  | succ p ih =>
    have hu : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (1 - t) ^ (p + 1)) (-((p + 1 : ℕ) : ℝ) * (1 - s) ^ p) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
      convert (h1.pow (p + 1)) using 1
      simp only [Nat.add_sub_cancel]
      ring
    have hv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ (q + 1) / ((q + 1 : ℕ) : ℝ)) (s ^ q) s := by
      intro s _
      have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      convert ((hasDerivAt_pow (q + 1) s).div_const ((q + 1 : ℕ) : ℝ)) using 1
      simp only [Nat.add_sub_cancel]
      field_simp [hq1]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero p), zero_mul, sub_zero,
      zero_pow (Nat.succ_ne_zero q), zero_div, mul_zero] at hparts
    have hrhs :
        ∫ s in (0 : ℝ)..1, (-((p + 1 : ℕ) : ℝ) * (1 - s) ^ p) * (s ^ (q + 1) / ((q + 1 : ℕ) : ℝ)) =
          -(((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) * ∫ s in (0 : ℝ)..1, (1 - s) ^ p * s ^ (q + 1) := by
      have heq : (fun s : ℝ => (-((p + 1 : ℕ) : ℝ) * (1 - s) ^ p) * (s ^ (q + 1) / ((q + 1 : ℕ) : ℝ))) =
          fun s => (-(((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ))) * ((1 - s) ^ p * s ^ (q + 1)) := by
        ext s; ring
      rw [heq, intervalIntegral.integral_const_mul]
    rw [hparts, hrhs, ih (q + 1)]
    have hidx : p + (q + 1) + 1 = p + 1 + q + 1 := by omega
    rw [hidx]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hq1]
    ring

/-- Power series of `I₀(√x)` for `x ≥ 0`: `∑_p (x / 4)^p / (p!)²`. -/
theorem hasSum_besselI_zero_sqrt {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun p : ℕ => (x / 4) ^ p / ((p.factorial : ℝ) ^ 2)) (Real.besselI 0 (Real.sqrt x)) := by
  have h := Real.hasSum_besselI_natCast 0 (Real.sqrt x)
  refine h.congr_fun fun p => ?_
  have hpow : (Real.sqrt x / 2) ^ (2 * p) = (x / 4) ^ p := by
    rw [pow_mul, div_pow, Real.sq_sqrt hx]
    norm_num
  simp only [add_zero, sq]
  rw [hpow]

/-- Bijection `(n : ℕ) × Fin (n + 1) ≃ ℕ × ℕ` grouping pairs by `p + q = n`. -/
private def antidiagSigmaEquiv : (n : ℕ) × Fin (n + 1) ≃ ℕ × ℕ where
  toFun s := (s.2.val, s.1 - s.2.val)
  invFun pq := ⟨pq.1 + pq.2, ⟨pq.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  left_inv s := by
    rcases s with ⟨n, ⟨i, hi⟩⟩
    dsimp only
    have hsum : i + (n - i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ hi)
    exact Sigma.ext hsum ((Fin.heq_ext_iff (congrArg (· + 1) hsum)).2 rfl)
  right_inv pq := by
    rcases pq with ⟨p, q⟩
    simp

/-- **Beta-Bessel convolution identity:**
`∫_0^1 I₀(√(a(1 - s))) I₀(√(b s)) ds = ₀F₁(; 2; (a + b) / 4)` for all `a, b ≥ 0`. -/
theorem lintegral_besselI_zero_beta {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ s, ENNReal.ofReal
        (Real.besselI 0 (Real.sqrt (a * (1 - s))) * Real.besselI 0 (Real.sqrt (b * s)))
        ∂uniformUnit =
      ENNReal.ofReal (hyp0F1Two ((a + b) / 4)) := by
  have hpoint : ∀ᵐ s ∂uniformUnit,
      ENNReal.ofReal
          (Real.besselI 0 (Real.sqrt (a * (1 - s))) * Real.besselI 0 (Real.sqrt (b * s))) =
        ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal
          (((a / 4) ^ p / (p.factorial : ℝ) ^ 2) * ((b / 4) ^ q / (q.factorial : ℝ) ^ 2) *
            ((1 - s) ^ p * s ^ q)) := by
    rw [uniformUnit, ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun s hs => ?_
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have hA := hasSum_besselI_zero_sqrt (mul_nonneg ha hs1)
    have hB := hasSum_besselI_zero_sqrt (mul_nonneg hb hs0)
    rw [ENNReal.ofReal_mul (Real.besselI_zero_left_pos _).le, ← hA.tsum_eq, ← hB.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) hA.summable,
      ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hB.summable,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun p => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_div_right_comm a (1 - s) 4, mul_pow, mul_div_right_comm b s 4, mul_pow]
    ring
  rw [lintegral_congr_ae hpoint, lintegral_tsum fun p =>
    (Measurable.tsum fun q => (Continuous.measurable (by fun_prop)).ennreal_ofReal).aemeasurable]
  have hterm (p : ℕ) :
      ∫⁻ s, ∑' q : ℕ, ENNReal.ofReal
          (((a / 4) ^ p / (p.factorial : ℝ) ^ 2) * ((b / 4) ^ q / (q.factorial : ℝ) ^ 2) *
            ((1 - s) ^ p * s ^ q)) ∂uniformUnit =
        ∑' q : ℕ, ENNReal.ofReal
          (((a / 4) ^ p * (b / 4) ^ q) /
            ((p.factorial : ℝ) * (q.factorial : ℝ) * (((p + q + 1).factorial : ℝ)))) := by
    rw [lintegral_tsum fun q => (Continuous.measurable (by fun_prop)).ennreal_ofReal.aemeasurable]
    refine tsum_congr fun q => ?_
    have hbeta :
        ∫⁻ s, ENNReal.ofReal ((1 - s) ^ p * s ^ q) ∂uniformUnit =
          ENNReal.ofReal (((p.factorial : ℝ) * (q.factorial : ℝ)) / (((p + q + 1).factorial : ℝ))) := by
      have hint : Integrable (fun s : ℝ => (1 - s) ^ p * s ^ q) uniformUnit :=
        ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hnn : ∀ᵐ s ∂uniformUnit, 0 ≤ (1 - s) ^ p * s ^ q := by
        rw [uniformUnit, ae_restrict_iff' measurableSet_Ioc]
        exact ae_of_all _ fun s hs => mul_nonneg (pow_nonneg (sub_nonneg.2 hs.2) _) (pow_nonneg hs.1.le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, uniformUnit,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), beta_integral_nat]
    have hsplit : (fun s : ℝ => ENNReal.ofReal
        (((a / 4) ^ p / (p.factorial : ℝ) ^ 2) * ((b / 4) ^ q / (q.factorial : ℝ) ^ 2) *
          ((1 - s) ^ p * s ^ q))) =
        fun s => ENNReal.ofReal (((a / 4) ^ p / (p.factorial : ℝ) ^ 2) * ((b / 4) ^ q / (q.factorial : ℝ) ^ 2)) *
          ENNReal.ofReal ((1 - s) ^ p * s ^ q) := by
      ext s
      rw [ENNReal.ofReal_mul (by positivity)]
    rw [hsplit, lintegral_const_mul _ (Continuous.measurable (by fun_prop)).ennreal_ofReal, hbeta,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p)
    have hq : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero q)
    field_simp [hp, hq]
  simp_rw [hterm]
  have hprod_sum :
      (∑' pq : ℕ × ℕ, ENNReal.ofReal
          (((a / 4) ^ pq.1 * (b / 4) ^ pq.2) /
            ((pq.1.factorial : ℝ) * (pq.2.factorial : ℝ) * (((pq.1 + pq.2 + 1).factorial : ℝ))))) =
        ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal
          (((a / 4) ^ p * (b / 4) ^ q) /
            ((p.factorial : ℝ) * (q.factorial : ℝ) * (((p + q + 1).factorial : ℝ)))) :=
    tsum_prod' (f := fun pq : ℕ × ℕ => ENNReal.ofReal
      (((a / 4) ^ pq.1 * (b / 4) ^ pq.2) /
        ((pq.1.factorial : ℝ) * (pq.2.factorial : ℝ) * (((pq.1 + pq.2 + 1).factorial : ℝ)))))
  rw [← hprod_sum, ← antidiagSigmaEquiv.tsum_eq]
  simp only [antidiagSigmaEquiv, Equiv.coe_fn_mk]
  rw [tsum_sigma (f := fun n (i : Fin (n + 1)) =>
    ENNReal.ofReal
      (((a / 4) ^ i.val * (b / 4) ^ (n - i.val)) /
        ((i.val.factorial : ℝ) * ((n - i.val).factorial : ℝ) *
          (((i.val + (n - i.val) + 1).factorial : ℝ)))))]
  have hdiag (n : ℕ) :
      ∑' i : Fin (n + 1),
          ENNReal.ofReal
            (((a / 4) ^ i.val * (b / 4) ^ (n - i.val)) /
              ((i.val.factorial : ℝ) * ((n - i.val).factorial : ℝ) *
                (((i.val + (n - i.val) + 1).factorial : ℝ)))) =
        ENNReal.ofReal (((a + b) / 4) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) := by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity,
      Fin.sum_univ_eq_sum_range fun m =>
        ((a / 4) ^ m * (b / 4) ^ (n - m)) /
          ((m.factorial : ℝ) * ((n - m).factorial : ℝ) * (((m + (n - m) + 1).factorial : ℝ)))]
    congr 1
    have hbinom : ((a + b) / 4) ^ n =
        ∑ m ∈ Finset.range (n + 1), (a / 4) ^ m * (b / 4) ^ (n - m) * (n.choose m : ℝ) := by
      rw [add_div, add_pow]
    rw [hbinom, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
    rw [Nat.add_sub_of_le hmn]
    have hch : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hnm_ne : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - m))
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have hn1_ne : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n + 1))
    field_simp [hm_ne, hnm_ne, hn_ne, hn1_ne]
    rw [← hch]
    ring
  simp_rw [hdiag]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_hyp0F1Two ((a + b) / 4))]
  rfl

/-! ### Likelihood ratio of `χ²_4(λ)` against `χ²_4(0)` -/

/-- Single-block F-statistic (`χ²_4`) likelihood ratio `Λ_4(λ; y) = e^{-λ/2} ₀F₁(; 2; λ y / 4)`. -/
def chiSq4LR (lam : ℝ≥0) (y : ℝ) : ℝ :=
  Real.exp (-(lam : ℝ) / 2) * hyp0F1Two ((lam : ℝ) * y / 4)

@[fun_prop]
theorem measurable_chiSq4LR (lam : ℝ≥0) : Measurable (chiSq4LR lam) := by
  unfold chiSq4LR
  exact measurable_const.mul (measurable_hyp0F1Two.comp (by fun_prop))

theorem chiSq4LR_nonneg_of_nonneg (lam : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ chiSq4LR lam y :=
  mul_nonneg (Real.exp_pos _).le (hyp0F1Two_nonneg (by positivity))

/-- `noncentralChiSquaredMeasure 4 lam` has density `chiSq4LR lam` against `χ²_4(0)`. -/
theorem noncentralChiSquaredMeasure_four_eq_withDensity (lam : ℝ≥0) :
    noncentralChiSquaredMeasure 4 lam =
      (noncentralChiSquaredMeasure 4 0).withDensity fun y => ENNReal.ofReal (chiSq4LR lam y) := by
  rw [noncentralChiSquaredMeasure_eq_withDensity (by norm_num : (0 : ℝ) < 4) lam,
    noncentralChiSquaredMeasure_eq_withDensity (by norm_num : (0 : ℝ) < 4) 0,
    ← withDensity_mul _ (measurable_noncentralChiSquaredPDF 4 0) (measurable_chiSq4LR lam).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Pi.mul_apply, noncentralChiSquaredPDF_eq_ofReal]
  rw [← ENNReal.ofReal_mul (noncentralChiSquaredPDFReal_nonneg 4 0 y)]
  congr 1
  by_cases hy : 0 < y
  · rw [noncentralChiSquaredPDFReal_of_pos (by norm_num) hy,
      noncentralChiSquaredPDFReal_zero_noncentrality, ite_eq_left ⟨by norm_num, hy⟩]
    have hpdf0 : chiSquaredPDFReal 4 y = Real.exp (-y / 2) * y / 4 := by
      rw [chiSquaredPDFReal_of_nonneg hy.le]
      have hG : Real.Gamma (4 / 2 : ℝ) = 1 := by norm_num
      have hp1 : (4 / 2 - 1 : ℝ) = 1 := by norm_num
      have hp2 : (4 / 2 : ℝ) = 2 := by norm_num
      rw [hG, hp1, hp2, Real.rpow_one, Real.rpow_two]
      ring
    rw [hpdf0, chiSq4LR, hyp0F1Two, ← mul_assoc,
      ← tsum_mul_left (a := Real.exp (-y / 2) * y / 4 * Real.exp (-(lam : ℝ) / 2))]
    refine tsum_congr fun n => ?_
    rw [poissonMeasure_real_singleton, chiSquaredPDFReal_of_nonneg hy.le]
    have hG : Real.Gamma ((4 + 2 * (n : ℝ)) / 2) = ((n + 1).factorial : ℝ) := by
      have he : (4 + 2 * (n : ℝ)) / 2 = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [he, Real.Gamma_nat_eq_factorial]
    have he1 : (4 + 2 * (n : ℝ)) / 2 - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have he2 : (4 + 2 * (n : ℝ)) / 2 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hG, he1, he2, Real.rpow_natCast, Real.rpow_natCast]
    push_cast
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [div_pow, div_pow, mul_pow, h4, pow_succ, pow_succ, pow_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n + 1))
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hn, hn1, h2n]
    ring
  · have hle : y ≤ 0 := not_lt.1 hy
    rw [noncentralChiSquaredPDFReal_of_nonpos hle, noncentralChiSquaredPDFReal_of_nonpos hle, zero_mul]

/-! ### Exact single-block second moment via Hopf coordinates on `ℝ² × ℝ²` -/

/-- Unit vector `(cos φ, sin φ)` in `EuclideanSpace ℝ (Fin 2)`. -/
private def unitVec2 (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos φ, Real.sin φ]

private theorem continuous_unitVec2 : Continuous unitVec2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i <;> fun_prop)

private theorem norm_sq_unitVec2 (φ : ℝ) : ‖unitVec2 φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [unitVec2, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

private theorem inner_unitVec2_unitVec2 (φ ψ : ℝ) :
    ⟪unitVec2 φ, unitVec2 ψ⟫ = Real.cos (φ - ψ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [unitVec2, dotProduct, Fin.sum_univ_two, Real.cos_sub]
  ring

private theorem inner_unitVec2 (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitVec2 φ, v⟫ = v 0 * Real.cos φ + v 1 * Real.sin φ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [unitVec2, dotProduct, Fin.sum_univ_two]

private theorem lintegral_uniformCircle_gaussLR_unitVec2 (c : ℝ) (hc : 0 ≤ c)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ φ, ENNReal.ofReal (gaussLR (c • unitVec2 φ) v) ∂uniformCircle =
      ENNReal.ofReal (Real.exp (-c ^ 2 / 2) * Real.besselI 0 (c * ‖v‖)) := by
  have hnorm_v : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  obtain ⟨ψ, hv0, hv1⟩ := exists_polar_coords (v 0) (v 1)
  rw [← hnorm_v] at hv0 hv1
  have hfn (φ : ℝ) : gaussLR (c • unitVec2 φ) v =
      Real.exp (-c ^ 2 / 2) * Real.exp ((c * ‖v‖) * Real.cos (φ - ψ)) := by
    unfold gaussLR
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow, norm_sq_unitVec2, mul_one,
      inner_smul_left, conj_trivial, inner_unitVec2, hv0, hv1, ← Real.exp_add]
    congr 1
    rw [Real.cos_sub]
    ring
  simp_rw [hfn]
  rw [lintegral_uniformCircle_ofReal_continuous (by fun_prop)
      (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    integral_const_mul, integral_uniformCircle_exp_cos_sub]

/-- Hopf-coordinate signal vector in `ℝ² × ℝ²` of squared norm `lam` for `s ∈ [0, 1]`. -/
private def hopfVec (lam : ℝ≥0) (s φ₁ φ₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt ((lam : ℝ) * (1 - s)) • unitVec2 φ₁, Real.sqrt ((lam : ℝ) * s) • unitVec2 φ₂)

private theorem continuous_hopfVec1 (lam : ℝ≥0) :
    Continuous fun p : ℝ × (ℝ × ℝ) => (hopfVec lam p.1 p.2.1 p.2.2).1 :=
  (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub continuous_fst))).smul
    (continuous_unitVec2.comp (continuous_fst.comp continuous_snd))

private theorem continuous_hopfVec2 (lam : ℝ≥0) :
    Continuous fun p : ℝ × (ℝ × ℝ) => (hopfVec lam p.1 p.2.1 p.2.2).2 :=
  (Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).smul
    (continuous_unitVec2.comp (continuous_snd.comp continuous_snd))

private theorem continuous_hopfVec (lam : ℝ≥0) :
    Continuous fun p : ℝ × (ℝ × ℝ) => hopfVec lam p.1 p.2.1 p.2.2 :=
  (continuous_hopfVec1 lam).prodMk (continuous_hopfVec2 lam)

/-- The Hopf-sphere average of `gaussLRPair (hopfVec lam s φ₁ φ₂) x` equals `chiSq4LR lam (‖x.1‖² + ‖x.2‖²)`. -/
private theorem lintegral_hopf_gaussLRPair (lam : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ p : ℝ × (ℝ × ℝ), ENNReal.ofReal (gaussLRPair (hopfVec lam p.1 p.2.1 p.2.2) x)
        ∂(uniformUnit.prod (uniformCircle.prod uniformCircle)) =
      ENNReal.ofReal (chiSq4LR lam (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)) := by
  have hm : Measurable fun p : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (gaussLRPair (hopfVec lam p.1 p.2.1 p.2.2) x) :=
    (continuous_gaussLRPair_comp (continuous_hopfVec lam) continuous_const).measurable.ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  have hslice : ∀ᵐ s ∂uniformUnit,
      (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (gaussLRPair (hopfVec lam s q.1 q.2) x)
          ∂(uniformCircle.prod uniformCircle)) =
        ENNReal.ofReal (Real.exp (-(lam : ℝ) / 2)) *
          ENNReal.ofReal (Real.besselI 0 (Real.sqrt ((lam : ℝ) * ‖x.1‖ ^ 2 * (1 - s))) *
            Real.besselI 0 (Real.sqrt ((lam : ℝ) * ‖x.2‖ ^ 2 * s))) := by
    rw [uniformUnit, ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun s hs => ?_
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have hsplit : (fun q : ℝ × ℝ => ENNReal.ofReal (gaussLRPair (hopfVec lam s q.1 q.2) x)) =
        fun q => ENNReal.ofReal (gaussLR (Real.sqrt ((lam : ℝ) * (1 - s)) • unitVec2 q.1) x.1) *
          ENNReal.ofReal (gaussLR (Real.sqrt ((lam : ℝ) * s) • unitVec2 q.2) x.2) := by
      ext q
      rw [← ENNReal.ofReal_mul (gaussLR_nonneg _ _)]
      rfl
    have hsm1 : Continuous fun φ : ℝ => Real.sqrt ((lam : ℝ) * (1 - s)) • unitVec2 φ :=
      (continuous_const_smul (Real.sqrt ((lam : ℝ) * (1 - s)))).comp continuous_unitVec2
    have hsm2 : Continuous fun φ : ℝ => Real.sqrt ((lam : ℝ) * s) • unitVec2 φ :=
      (continuous_const_smul (Real.sqrt ((lam : ℝ) * s))).comp continuous_unitVec2
    have hc1 : Continuous fun φ : ℝ => gaussLR (Real.sqrt ((lam : ℝ) * (1 - s)) • unitVec2 φ) x.1 := by
      unfold gaussLR
      exact Real.continuous_exp.comp
        ((Continuous.inner (𝕜 := ℝ) hsm1 continuous_const).sub ((hsm1.norm.pow 2).div_const 2))
    have hc2 : Continuous fun φ : ℝ => gaussLR (Real.sqrt ((lam : ℝ) * s) • unitVec2 φ) x.2 := by
      unfold gaussLR
      exact Real.continuous_exp.comp
        ((Continuous.inner (𝕜 := ℝ) hsm2 continuous_const).sub ((hsm2.norm.pow 2).div_const 2))
    rw [hsplit, lintegral_prod_mul hc1.measurable.ennreal_ofReal.aemeasurable
        hc2.measurable.ennreal_ofReal.aemeasurable,
      lintegral_uniformCircle_gaussLR_unitVec2 _ (Real.sqrt_nonneg _) x.1,
      lintegral_uniformCircle_gaussLR_unitVec2 _ (Real.sqrt_nonneg _) x.2,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.besselI_zero_left_pos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply congrArg ENNReal.ofReal
    have hsq1 : Real.sqrt ((lam : ℝ) * (1 - s)) ^ 2 = (lam : ℝ) * (1 - s) :=
      Real.sq_sqrt (mul_nonneg lam.coe_nonneg hs1)
    have hsq2 : Real.sqrt ((lam : ℝ) * s) ^ 2 = (lam : ℝ) * s :=
      Real.sq_sqrt (mul_nonneg lam.coe_nonneg hs0)
    have hexp : Real.exp (-(Real.sqrt ((lam : ℝ) * (1 - s))) ^ 2 / 2) *
        Real.exp (-(Real.sqrt ((lam : ℝ) * s)) ^ 2 / 2) = Real.exp (-(lam : ℝ) / 2) := by
      rw [← Real.exp_add, hsq1, hsq2]; congr 1; ring
    have ha1 : Real.sqrt ((lam : ℝ) * (1 - s)) * ‖x.1‖ =
        Real.sqrt ((lam : ℝ) * ‖x.1‖ ^ 2 * (1 - s)) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg x.1)]
      rw [← Real.sqrt_mul (mul_nonneg lam.coe_nonneg hs1)]
      congr 1; ring
    have ha2 : Real.sqrt ((lam : ℝ) * s) * ‖x.2‖ =
        Real.sqrt ((lam : ℝ) * ‖x.2‖ ^ 2 * s) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg x.2)]
      rw [← Real.sqrt_mul (mul_nonneg lam.coe_nonneg hs0)]
      congr 1; ring
    rw [ha1, ha2]
    calc Real.exp (-Real.sqrt ((lam : ℝ) * (1 - s)) ^ 2 / 2) *
            Real.besselI 0 (Real.sqrt ((lam : ℝ) * ‖x.1‖ ^ 2 * (1 - s))) *
          (Real.exp (-Real.sqrt ((lam : ℝ) * s) ^ 2 / 2) *
            Real.besselI 0 (Real.sqrt ((lam : ℝ) * ‖x.2‖ ^ 2 * s)))
        = (Real.exp (-Real.sqrt ((lam : ℝ) * (1 - s)) ^ 2 / 2) *
            Real.exp (-Real.sqrt ((lam : ℝ) * s) ^ 2 / 2)) *
          (Real.besselI 0 (Real.sqrt ((lam : ℝ) * ‖x.1‖ ^ 2 * (1 - s))) *
            Real.besselI 0 (Real.sqrt ((lam : ℝ) * ‖x.2‖ ^ 2 * s))) := by ring
      _ = _ := by rw [hexp]
  rw [lintegral_congr_ae hslice, lintegral_const_mul _
    (Continuous.measurable (by
      have hc1 : Continuous fun s : ℝ => Real.besselI 0 (Real.sqrt ((lam : ℝ) * ‖x.1‖ ^ 2 * (1 - s))) :=
        (Real.continuous_besselI_natCast 0).comp (by fun_prop)
      have hc2 : Continuous fun s : ℝ => Real.besselI 0 (Real.sqrt ((lam : ℝ) * ‖x.2‖ ^ 2 * s)) :=
        (Real.continuous_besselI_natCast 0).comp (by fun_prop)
      exact hc1.mul hc2)).ennreal_ofReal,
    lintegral_besselI_zero_beta (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  unfold chiSq4LR
  congr 2
  ring

/-- The law of `‖x.1‖² + ‖x.2‖²` under `stdComplexGaussian (Fin 2)` is `χ²_4(0)`. -/
private theorem map_norm_sq_add_stdComplexGaussian_fin2 :
    (stdComplexGaussian (Fin 2)).map (fun x => ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) =
      noncentralChiSquaredMeasure 4 0 := by
  have h1 : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun x => ‖x‖ ^ 2) =
      noncentralChiSquaredMeasure 2 0 := by
    have h := TauCeti.Probability.map_norm_sq_multivariateGaussian_noncentral (0 : EuclideanSpace ℝ (Fin 2))
    simpa [ProbabilityTheory.multivariateGaussian_zero_one] using h
  have hconv : (stdComplexGaussian (Fin 2)).map (fun x => ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) =
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun x => ‖x‖ ^ 2)) ∗
        ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun x => ‖x‖ ^ 2)) := by
    rw [Measure.conv, stdComplexGaussian,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hconv, h1, noncentralChiSquaredMeasure_zero_noncentrality,
    noncentralChiSquaredMeasure_zero_noncentrality, chiSquaredMeasure_conv_chiSquaredMeasure
      (by norm_num) (by norm_num)]
  norm_num

/-- Lower-integral form of A4.2a: `∫⁻ (chiSq4LR lam y)² dχ²_4(0) = ENNReal.ofReal (₀F₁(; 2; λ²/4))`. -/
theorem lintegral_chiSq4LR_sq (lam : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal ((chiSq4LR lam y) ^ 2) ∂(noncentralChiSquaredMeasure 4 0) =
      ENNReal.ofReal (hyp0F1Two ((lam : ℝ) ^ 2 / 4)) := by
  rw [← map_norm_sq_add_stdComplexGaussian_fin2,
    lintegral_map (by fun_prop : Measurable fun y => ENNReal.ofReal ((chiSq4LR lam y) ^ 2))
      (Continuous.measurable (by fun_prop))]
  set μH : Measure (ℝ × (ℝ × ℝ)) := uniformUnit.prod (uniformCircle.prod uniformCircle)
  have hsq (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
      ENNReal.ofReal ((chiSq4LR lam (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)) ^ 2) =
        ∫⁻ pq : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)),
          ENNReal.ofReal (gaussLRPair (hopfVec lam pq.1.1 pq.1.2.1 pq.1.2.2) x *
            gaussLRPair (hopfVec lam pq.2.1 pq.2.2.1 pq.2.2.2) x) ∂(μH.prod μH) := by
    have hcx : Continuous fun p : ℝ × (ℝ × ℝ) => gaussLRPair (hopfVec lam p.1 p.2.1 p.2.2) x :=
      continuous_gaussLRPair_comp (continuous_hopfVec lam) continuous_const
    rw [sq, ENNReal.ofReal_mul (chiSq4LR_nonneg_of_nonneg lam (by positivity)),
      ← lintegral_hopf_gaussLRPair lam x,
      ← lintegral_prod_mul hcx.measurable.ennreal_ofReal.aemeasurable
        hcx.measurable.ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun pq => ?_
    rw [← ENNReal.ofReal_mul (gaussLRPair_nonneg _ _)]
  simp_rw [hsq]
  have hmeas_swap : Measurable fun r : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      ((ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ))) =>
      ENNReal.ofReal (gaussLRPair (hopfVec lam r.2.1.1 r.2.1.2.1 r.2.1.2.2) r.1 *
        gaussLRPair (hopfVec lam r.2.2.1 r.2.2.2.1 r.2.2.2.2) r.1) := by
    have hr1 : Continuous fun r : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        ((ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ))) => r.1 := continuous_fst
    have hr21 : Continuous fun r : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        ((ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ))) => r.2.1 := continuous_fst.comp continuous_snd
    have hr22 : Continuous fun r : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        ((ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ))) => r.2.2 := continuous_snd.comp continuous_snd
    have hc1 := continuous_gaussLRPair_comp ((continuous_hopfVec lam).comp hr21) hr1
    have hc2 := continuous_gaussLRPair_comp ((continuous_hopfVec lam).comp hr22) hr1
    exact (hc1.mul hc2).measurable.ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
  refine (lintegral_congr fun pq : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) =>
    lintegral_gaussLRPair_mul (hopfVec lam pq.1.1 pq.1.2.1 pq.1.2.2)
      (hopfVec lam pq.2.1 pq.2.2.1 pq.2.2.2)).trans ?_
  have hcont_inner : Continuous fun pq : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) =>
      Real.exp (⟪(hopfVec lam pq.1.1 pq.1.2.1 pq.1.2.2).1, (hopfVec lam pq.2.1 pq.2.2.1 pq.2.2.2).1⟫ +
        ⟪(hopfVec lam pq.1.1 pq.1.2.1 pq.1.2.2).2, (hopfVec lam pq.2.1 pq.2.2.1 pq.2.2.2).2⟫) := by
    have hfst : Continuous fun pq : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) => pq.1 := continuous_fst
    have hsnd : Continuous fun pq : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) => pq.2 := continuous_snd
    refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · exact Continuous.inner (𝕜 := ℝ) ((continuous_hopfVec1 lam).comp hfst)
        ((continuous_hopfVec1 lam).comp hsnd)
    · exact Continuous.inner (𝕜 := ℝ) ((continuous_hopfVec2 lam).comp hfst)
        ((continuous_hopfVec2 lam).comp hsnd)
  rw [lintegral_prod_symm _ hcont_inner.measurable.ennreal_ofReal.aemeasurable]
  have houter : ∀ᵐ q ∂μH,
      (∫⁻ p, ENNReal.ofReal (Real.exp
          (⟪(hopfVec lam p.1 p.2.1 p.2.2).1, (hopfVec lam q.1 q.2.1 q.2.2).1⟫ +
            ⟪(hopfVec lam p.1 p.2.1 p.2.2).2, (hopfVec lam q.1 q.2.1 q.2.2).2⟫)) ∂μH) =
        ENNReal.ofReal (hyp0F1Two ((lam : ℝ) ^ 2 / 4)) := by
    have hq_unit : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂μH, q.1 ∈ Set.Ioc (0 : ℝ) 1 := by
      have h : ∀ᵐ s ∂uniformUnit, s ∈ Set.Ioc (0 : ℝ) 1 :=
        ae_restrict_mem measurableSet_Ioc
      exact MeasureTheory.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst) h
    filter_upwards [hq_unit] with q hq
    rcases q with ⟨t, ψ₁, ψ₂⟩
    have ht0 : 0 ≤ t := hq.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 hq.2
    have hcont_p : Continuous fun p : ℝ × (ℝ × ℝ) =>
        Real.exp (⟪(hopfVec lam p.1 p.2.1 p.2.2).1, (hopfVec lam t ψ₁ ψ₂).1⟫ +
          ⟪(hopfVec lam p.1 p.2.1 p.2.2).2, (hopfVec lam t ψ₁ ψ₂).2⟫) :=
      Real.continuous_exp.comp
        ((Continuous.inner (𝕜 := ℝ) (continuous_hopfVec1 lam) continuous_const).add
          (Continuous.inner (𝕜 := ℝ) (continuous_hopfVec2 lam) continuous_const))
    rw [lintegral_prod _ hcont_p.measurable.ennreal_ofReal.aemeasurable]
    have hinner_s : ∀ᵐ s ∂uniformUnit,
        (∫⁻ φs : ℝ × ℝ, ENNReal.ofReal (Real.exp
            (⟪(hopfVec lam s φs.1 φs.2).1, (hopfVec lam t ψ₁ ψ₂).1⟫ +
              ⟪(hopfVec lam s φs.1 φs.2).2, (hopfVec lam t ψ₁ ψ₂).2⟫))
            ∂(uniformCircle.prod uniformCircle)) =
          ENNReal.ofReal
            (Real.besselI 0 (Real.sqrt ((lam : ℝ) ^ 2 * (1 - t) * (1 - s))) *
              Real.besselI 0 (Real.sqrt ((lam : ℝ) ^ 2 * t * s))) := by
      rw [uniformUnit, ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs => ?_
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
      have hsplit : (fun φs : ℝ × ℝ => ENNReal.ofReal (Real.exp
          (⟪(hopfVec lam s φs.1 φs.2).1, (hopfVec lam t ψ₁ ψ₂).1⟫ +
            ⟪(hopfVec lam s φs.1 φs.2).2, (hopfVec lam t ψ₁ ψ₂).2⟫))) =
          fun φs =>
            ENNReal.ofReal (Real.exp (Real.sqrt ((lam : ℝ) ^ 2 * (1 - t) * (1 - s)) *
              Real.cos (φs.1 - ψ₁))) *
            ENNReal.ofReal (Real.exp (Real.sqrt ((lam : ℝ) ^ 2 * t * s) *
              Real.cos (φs.2 - ψ₂))) := by
        ext ⟨φ₁, φ₂⟩
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        simp only [hopfVec, inner_smul_left, inner_smul_right, conj_trivial,
          inner_unitVec2_unitVec2]
        have hr1 : Real.sqrt ((lam : ℝ) * (1 - s)) * Real.sqrt ((lam : ℝ) * (1 - t)) =
            Real.sqrt ((lam : ℝ) ^ 2 * (1 - t) * (1 - s)) := by
          rw [← Real.sqrt_mul (mul_nonneg lam.coe_nonneg hs1)]
          congr 1; ring
        have hr2 : Real.sqrt ((lam : ℝ) * s) * Real.sqrt ((lam : ℝ) * t) =
            Real.sqrt ((lam : ℝ) ^ 2 * t * s) := by
          rw [← Real.sqrt_mul (mul_nonneg lam.coe_nonneg hs0)]
          congr 1; ring
        rw [← hr1, ← hr2]
        ring
      have hce1 : Continuous fun φ₁ : ℝ =>
          Real.exp (Real.sqrt ((lam : ℝ) ^ 2 * (1 - t) * (1 - s)) * Real.cos (φ₁ - ψ₁)) := by
        fun_prop
      have hce2 : Continuous fun φ₂ : ℝ =>
          Real.exp (Real.sqrt ((lam : ℝ) ^ 2 * t * s) * Real.cos (φ₂ - ψ₂)) := by
        fun_prop
      rw [hsplit, lintegral_prod_mul hce1.measurable.ennreal_ofReal.aemeasurable
          hce2.measurable.ennreal_ofReal.aemeasurable,
        lintegral_uniformCircle_ofReal_continuous hce1 (fun _ => (Real.exp_pos _).le),
        lintegral_uniformCircle_ofReal_continuous hce2 (fun _ => (Real.exp_pos _).le),
        integral_uniformCircle_exp_cos_sub, integral_uniformCircle_exp_cos_sub,
        ← ENNReal.ofReal_mul (Real.besselI_zero_left_pos _).le]
    rw [lintegral_congr_ae hinner_s,
      lintegral_besselI_zero_beta (by positivity) (by positivity)]
    congr 2
    ring
  rw [lintegral_congr_ae houter, lintegral_const, measure_univ, mul_one]

/-- Integrability of `(chiSq4LR lam)²` under `χ²_4(0)`. -/
theorem integrable_chiSq4LR_sq (lam : ℝ≥0) :
    Integrable (fun y => (chiSq4LR lam y) ^ 2) (noncentralChiSquaredMeasure 4 0) := by
  refine ⟨((measurable_chiSq4LR lam).pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)).2 ?_⟩
  rw [lintegral_chiSq4LR_sq]
  exact ENNReal.ofReal_lt_top

/-- **Stretch A4.2a (single-block F-statistic second moment):**
`E_{χ²_4(0)}[Λ_4(λ; Y)²] = ₀F₁(; 2; λ² / 4)`. -/
theorem integral_chiSq4LR_sq (lam : ℝ≥0) :
    ∫ y, (chiSq4LR lam y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0) =
      hyp0F1Two ((lam : ℝ) ^ 2 / 4) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => sq_nonneg _)
    ((measurable_chiSq4LR lam).pow_const 2).aestronglyMeasurable,
    lintegral_chiSq4LR_sq, ENNReal.toReal_ofReal (hyp0F1Two_nonneg (by positivity))]

/-- Single-block `chiSq4LR lam` has mean `1` under `χ²_4(0)`. -/
theorem integral_chiSq4LR (lam : ℝ≥0) :
    ∫ y, chiSq4LR lam y ∂(noncentralChiSquaredMeasure 4 0) = 1 := by
  have : IsProbabilityMeasure (noncentralChiSquaredMeasure 4 0) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) 0
  have : IsProbabilityMeasure (noncentralChiSquaredMeasure 4 lam) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) lam
  have hnn : 0 ≤ᵐ[noncentralChiSquaredMeasure 4 0] chiSq4LR lam := by
    have hpos : ∀ᵐ y ∂(noncentralChiSquaredMeasure 4 0), 0 ≤ y := by
      rw [noncentralChiSquaredMeasure_eq_withDensity (by norm_num) 0,
        ae_withDensity_iff (measurable_noncentralChiSquaredPDF 4 0)]
      refine ae_of_all _ fun y hy => ?_
      by_contra hlt
      exact hy (by simp [noncentralChiSquaredPDF_of_nonpos (not_le.1 hlt).le])
    filter_upwards [hpos] with y hy
    exact chiSq4LR_nonneg_of_nonneg lam hy
  have hint := integrable_of_integrable_sq (measurable_chiSq4LR lam) (integrable_chiSq4LR_sq lam)
  have h1 : (noncentralChiSquaredMeasure 4 lam) Set.univ = 1 := measure_univ
  rw [noncentralChiSquaredMeasure_four_eq_withDensity lam, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint hnn] at h1
  have hge : 0 ≤ ∫ y, chiSq4LR lam y ∂(noncentralChiSquaredMeasure 4 0) := integral_nonneg_of_ae hnn
  have htoReal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal hge, ENNReal.toReal_one] at htoReal
  exact htoReal

/-! ### Stretch A4.2b & A4.2c: Multi-block (`m`) and multi-cell (`N`) F-statistic ceiling -/

/-- Null law on `m` independent coherent blocks: `(χ²_4(0))^⊗m`. -/
def fStatNullBlock (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m => noncentralChiSquaredMeasure 4 0

/-- Signal law on `m` independent coherent blocks: `(χ²_4(λ))^⊗m`. -/
def fStatSigBlock (m : ℕ) (lam : ℝ≥0) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m => noncentralChiSquaredMeasure 4 lam

instance isProbabilityMeasure_fStatNullBlock (m : ℕ) : IsProbabilityMeasure (fStatNullBlock m) := by
  have : IsProbabilityMeasure (noncentralChiSquaredMeasure 4 0) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) 0
  unfold fStatNullBlock; infer_instance

instance isProbabilityMeasure_fStatSigBlock (m : ℕ) (lam : ℝ≥0) :
    IsProbabilityMeasure (fStatSigBlock m lam) := by
  have : IsProbabilityMeasure (noncentralChiSquaredMeasure 4 lam) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) lam
  unfold fStatSigBlock; infer_instance

/-- Multi-block likelihood ratio `Λ_m(y) = ∏_{r : Fin m} Λ_4(λ; y r)`. -/
def fStatBlockLR (m : ℕ) (lam : ℝ≥0) (y : Fin m → ℝ) : ℝ :=
  ∏ r : Fin m, chiSq4LR lam (y r)

@[fun_prop]
theorem measurable_fStatBlockLR (m : ℕ) (lam : ℝ≥0) : Measurable (fStatBlockLR m lam) :=
  Finset.measurable_prod Finset.univ fun r _ => (measurable_chiSq4LR lam).comp (measurable_pi_apply r)

theorem fStatSigBlock_eq_withDensity (m : ℕ) (lam : ℝ≥0) :
    fStatSigBlock m lam =
      (fStatNullBlock m).withDensity fun y => ENNReal.ofReal (fStatBlockLR m lam y) := by
  have : IsProbabilityMeasure (noncentralChiSquaredMeasure 4 0) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) 0
  have : IsProbabilityMeasure (noncentralChiSquaredMeasure 4 lam) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) lam
  have hfam : (fun _ : Fin m => noncentralChiSquaredMeasure 4 lam) =
      fun _ : Fin m => (noncentralChiSquaredMeasure 4 0).withDensity
        fun y => ENNReal.ofReal (chiSq4LR lam y) :=
    funext fun _ => noncentralChiSquaredMeasure_four_eq_withDensity lam
  have : ∀ _ : Fin m, SigmaFinite ((noncentralChiSquaredMeasure 4 0).withDensity
      fun y => ENNReal.ofReal (chiSq4LR lam y)) := fun _ => by
    rw [← noncentralChiSquaredMeasure_four_eq_withDensity]; infer_instance
  rw [fStatSigBlock, fStatNullBlock, hfam,
    TauCeti.pi_withDensity (fun _ : Fin m => noncentralChiSquaredMeasure 4 0)
      (fun _ => (measurable_chiSq4LR lam).ennreal_ofReal)]
  have hpos_coord : ∀ᵐ y : Fin m → ℝ ∂(Measure.pi fun _ : Fin m => noncentralChiSquaredMeasure 4 0),
      ∀ r : Fin m, 0 ≤ y r := by
    rw [ae_all_iff]
    intro r
    have h1 : ∀ᵐ x ∂(noncentralChiSquaredMeasure 4 0), 0 ≤ x := by
      rw [noncentralChiSquaredMeasure_eq_withDensity (by norm_num) 0,
        ae_withDensity_iff (measurable_noncentralChiSquaredPDF 4 0)]
      refine ae_of_all _ fun x hx => by
        by_contra hlt; exact hx (by simp [noncentralChiSquaredPDF_of_nonpos (not_le.1 hlt).le])
    exact MeasureTheory.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_eval _ r) h1
  refine withDensity_congr_ae ?_
  filter_upwards [hpos_coord] with y hy
  rw [fStatBlockLR, ENNReal.ofReal_prod_of_nonneg fun r _ => chiSq4LR_nonneg_of_nonneg lam (hy r)]

/-- **Stretch A4.2b (`m`-block product second moment):**
`E_{(χ²_4(0))^⊗m}[(∏_{r=1}^m Λ_4(λ; Y r))²] = (₀F₁(; 2; λ² / 4)) ^ m`. -/
theorem lintegral_fStatBlockLR_sq (m : ℕ) (lam : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal ((fStatBlockLR m lam y) ^ 2) ∂(fStatNullBlock m) =
      ENNReal.ofReal ((hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m) := by
  have : IsProbabilityMeasure (noncentralChiSquaredMeasure 4 0) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) 0
  have hprod : (fun y : Fin m → ℝ => ENNReal.ofReal ((fStatBlockLR m lam y) ^ 2)) =
      fun y => ∏ r : Fin m, ENNReal.ofReal ((chiSq4LR lam (y r)) ^ 2) := by
    ext y
    rw [fStatBlockLR, ← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun r _ => sq_nonneg _]
  rw [fStatNullBlock, hprod, TauCeti.lintegral_fintype_prod_eq_prod _ fun _ =>
    ((measurable_chiSq4LR lam).pow_const 2).ennreal_ofReal]
  simp_rw [lintegral_chiSq4LR_sq]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (hyp0F1Two_nonneg (by positivity))]

theorem integrable_fStatBlockLR_sq (m : ℕ) (lam : ℝ≥0) :
    Integrable (fun y => (fStatBlockLR m lam y) ^ 2) (fStatNullBlock m) := by
  refine ⟨((measurable_fStatBlockLR m lam).pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2 ?_⟩
  rw [lintegral_fStatBlockLR_sq]
  exact ENNReal.ofReal_lt_top

theorem integral_fStatBlockLR_sq (m : ℕ) (lam : ℝ≥0) :
    ∫ y, (fStatBlockLR m lam y) ^ 2 ∂(fStatNullBlock m) =
      (hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((measurable_fStatBlockLR m lam).pow_const 2).aestronglyMeasurable,
    lintegral_fStatBlockLR_sq,
    ENNReal.toReal_ofReal (pow_nonneg (hyp0F1Two_nonneg (by positivity)) m)]

theorem integral_fStatBlockLR (m : ℕ) (lam : ℝ≥0) :
    ∫ y, fStatBlockLR m lam y ∂(fStatNullBlock m) = 1 := by
  have : IsProbabilityMeasure (noncentralChiSquaredMeasure 4 0) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) 0
  rw [fStatNullBlock]
  have h := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin m => noncentralChiSquaredMeasure 4 0)
    (fun _ : Fin m => chiSq4LR lam)
  simp only [fStatBlockLR, h, integral_chiSq4LR, Finset.prod_const_one]

/-- Independent-cell null law on `N` cells, each with `m` coherent `χ²_4(0)` blocks. -/
def fStatNullField (N m : ℕ) : Measure (Fin N → Fin m → ℝ) :=
  Measure.pi fun _ : Fin N => fStatNullBlock m

/-- Independent-cell law with signal planted at cell `i₀` (noncentrality `lam` per block). -/
def fStatPlantedCell (N m : ℕ) (lam : ℝ≥0) (i₀ : Fin N) : Measure (Fin N → Fin m → ℝ) :=
  Measure.pi fun i : Fin N => if i = i₀ then fStatSigBlock m lam else fStatNullBlock m

/-- Uniform mixture over the planted cell `i₀ ∈ Fin N`. -/
def fStatCellMixture (N m : ℕ) (lam : ℝ≥0) : Measure (Fin N → Fin m → ℝ) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i₀ : Fin N, fStatPlantedCell N m lam i₀

instance isProbabilityMeasure_fStatNullField (N m : ℕ) :
    IsProbabilityMeasure (fStatNullField N m) := by
  unfold fStatNullField; infer_instance

/-- Likelihood ratio of the `N`-cell mixture: `L̄(Y) = (1/N) ∑_{i : Fin N} max(0, Λ_m(Y i))`. -/
def fStatCellMixtureLR (N m : ℕ) (lam : ℝ≥0) (Y : Fin N → Fin m → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (fStatBlockLR m lam (Y i))

theorem fStatCellMixtureLR_nonneg (N m : ℕ) (lam : ℝ≥0) (Y : Fin N → Fin m → ℝ) :
    0 ≤ fStatCellMixtureLR N m lam Y :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ => le_max_left _ _)

@[fun_prop]
theorem measurable_fStatCellMixtureLR (N m : ℕ) (lam : ℝ≥0) :
    Measurable (fStatCellMixtureLR N m lam) := by
  unfold fStatCellMixtureLR
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    measurable_const.max ((measurable_fStatBlockLR m lam).comp (measurable_pi_apply i)))

private theorem fStatPlantedCell_eq_withDensity (N m : ℕ) (lam : ℝ≥0) (i₀ : Fin N) :
    fStatPlantedCell N m lam i₀ =
      (fStatNullField N m).withDensity fun Y =>
        ENNReal.ofReal (max 0 (fStatBlockLR m lam (Y i₀))) := by
  have hfam : (fun i : Fin N => if i = i₀ then fStatSigBlock m lam else fStatNullBlock m) =
      fun i : Fin N => (fStatNullBlock m).withDensity fun y =>
        if i = i₀ then ENNReal.ofReal (max 0 (fStatBlockLR m lam y)) else 1 := by
    funext i
    split_ifs with h
    · rw [fStatSigBlock_eq_withDensity]
      refine withDensity_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : 0 ≤ fStatBlockLR m lam y
      · simp [max_eq_right hy]
      · simp [max_eq_left (le_of_not_ge hy), ENNReal.ofReal_of_nonpos (le_of_not_ge hy)]
    · simp
  have : ∀ i : Fin N, SigmaFinite ((fStatNullBlock m).withDensity fun y =>
      if i = i₀ then ENNReal.ofReal (max 0 (fStatBlockLR m lam y)) else 1) := fun i => by
    have := congrFun hfam i
    rw [← this]
    split_ifs <;> infer_instance
  rw [fStatPlantedCell, fStatNullField, hfam,
    TauCeti.pi_withDensity (fun _ : Fin N => fStatNullBlock m) fun i => by
      split_ifs
      · exact (measurable_const.max (measurable_fStatBlockLR m lam)).ennreal_ofReal
      · exact measurable_const]
  refine withDensity_congr_ae (ae_of_all _ fun Y => ?_)
  dsimp only
  rw [Finset.prod_ite_eq' Finset.univ i₀]
  simp

theorem fStatCellMixture_eq_withDensity {N : ℕ} (hN : 0 < N) (m : ℕ) (lam : ℝ≥0) :
    fStatCellMixture N m lam =
      (fStatNullField N m).withDensity fun Y => ENNReal.ofReal (fStatCellMixtureLR N m lam Y) := by
  rw [fStatCellMixture]
  simp_rw [fStatPlantedCell_eq_withDensity]
  have hmeas_term (i : Fin N) : Measurable fun Y : Fin N → Fin m → ℝ =>
      ENNReal.ofReal (max 0 (fStatBlockLR m lam (Y i))) :=
    (measurable_const.max ((measurable_fStatBlockLR m lam).comp (measurable_pi_apply i))).ennreal_ofReal
  rw [sum_withDensity (fStatNullField N m) Finset.univ
      (fun i Y => ENNReal.ofReal (max 0 (fStatBlockLR m lam (Y i)))) (fun i _ => hmeas_term i),
    ← withDensity_smul _ (Finset.measurable_sum Finset.univ fun i _ => hmeas_term i)]
  refine withDensity_congr_ae (ae_of_all _ fun Y => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, fStatCellMixtureLR]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg N)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hN), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_left _ _]

private theorem ae_fStatBlockLR_nonneg (m : ℕ) (lam : ℝ≥0) :
    ∀ᵐ y ∂(fStatNullBlock m), 0 ≤ fStatBlockLR m lam y := by
  have : IsProbabilityMeasure (noncentralChiSquaredMeasure 4 0) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) 0
  have hpos : ∀ᵐ y : Fin m → ℝ ∂(fStatNullBlock m), ∀ r : Fin m, 0 ≤ y r := by
    rw [ae_all_iff]
    intro r
    have h1 : ∀ᵐ x ∂(noncentralChiSquaredMeasure 4 0), 0 ≤ x := by
      rw [noncentralChiSquaredMeasure_eq_withDensity (by norm_num) 0,
        ae_withDensity_iff (measurable_noncentralChiSquaredPDF 4 0)]
      refine ae_of_all _ fun x hx => by
        by_contra hlt; exact hx (by simp [noncentralChiSquaredPDF_of_nonpos (not_le.1 hlt).le])
    exact MeasureTheory.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_eval _ r) h1
  filter_upwards [hpos] with y hy
  exact Finset.prod_nonneg fun r _ => chiSq4LR_nonneg_of_nonneg lam (hy r)

private theorem lintegral_eval_max_fStatBlockLR (N m : ℕ) (lam : ℝ≥0) (i : Fin N) :
    ∫⁻ Y, ENNReal.ofReal (max 0 (fStatBlockLR m lam (Y i))) ∂(fStatNullField N m) = 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin N => fStatNullBlock m) i
  have hcomp : ∫⁻ Y, ENNReal.ofReal (max 0 (fStatBlockLR m lam (Y i))) ∂(fStatNullField N m) =
      ∫⁻ y, ENNReal.ofReal (max 0 (fStatBlockLR m lam y)) ∂(fStatNullBlock m) := by
    have h := hmp.lintegral_comp
      (f := fun y => ENNReal.ofReal (max 0 (fStatBlockLR m lam y)))
      (measurable_const.max (measurable_fStatBlockLR m lam)).ennreal_ofReal
    rw [fStatNullField]
    simpa only [Function.comp_def] using h
  rw [hcomp]
  have hint : Integrable (fun y => max 0 (fStatBlockLR m lam y)) (fStatNullBlock m) := by
    refine (integrable_of_integrable_sq (measurable_fStatBlockLR m lam)
      (integrable_fStatBlockLR_sq m lam)).congr ?_
    filter_upwards [ae_fStatBlockLR_nonneg m lam] with y hy
    exact (max_eq_right hy).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => le_max_left _ _)]
  have hcongr : ∫ y, max 0 (fStatBlockLR m lam y) ∂(fStatNullBlock m) = 1 := by
    rw [integral_congr_ae (by filter_upwards [ae_fStatBlockLR_nonneg m lam] with y hy; exact max_eq_right hy),
      integral_fStatBlockLR]
  rw [hcongr, ENNReal.ofReal_one]

private theorem integrable_eval_max_fStatBlockLR (N m : ℕ) (lam : ℝ≥0) (i : Fin N) :
    Integrable (fun Y : Fin N → Fin m → ℝ => max 0 (fStatBlockLR m lam (Y i)))
      (fStatNullField N m) := by
  have hmeas : Measurable fun Y : Fin N → Fin m → ℝ => max (0 : ℝ) (fStatBlockLR m lam (Y i)) :=
    measurable_const.max ((measurable_fStatBlockLR m lam).comp (measurable_pi_apply i))
  refine ⟨hmeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Y => le_max_left (0 : ℝ) _)).2 ?_⟩
  simpa only [Pi.zero_apply] using (lintegral_eval_max_fStatBlockLR N m lam i).trans_lt ENNReal.one_lt_top

private theorem integral_eval_max_fStatBlockLR (N m : ℕ) (lam : ℝ≥0) (i : Fin N) :
    ∫ Y, max 0 (fStatBlockLR m lam (Y i)) ∂(fStatNullField N m) = 1 := by
  have hmeas : Measurable fun Y : Fin N → Fin m → ℝ => max (0 : ℝ) (fStatBlockLR m lam (Y i)) :=
    measurable_const.max ((measurable_fStatBlockLR m lam).comp (measurable_pi_apply i))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun Y => le_max_left (0 : ℝ) _)
    hmeas.aestronglyMeasurable]
  simpa only [Pi.zero_apply] using
    (congrArg ENNReal.toReal (lintegral_eval_max_fStatBlockLR N m lam i)).trans ENNReal.toReal_one

private theorem lintegral_eval_max_mul (N m : ℕ) (lam : ℝ≥0) (i j : Fin N) :
    ∫⁻ Y, ENNReal.ofReal (max 0 (fStatBlockLR m lam (Y i)) * max 0 (fStatBlockLR m lam (Y j)))
        ∂(fStatNullField N m) =
      if i = j then ENNReal.ofReal ((hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m) else 1 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hmp := measurePreserving_eval (fun _ : Fin N => fStatNullBlock m) i
    have hcomp : ∫⁻ Y, ENNReal.ofReal
          (max 0 (fStatBlockLR m lam (Y i)) * max 0 (fStatBlockLR m lam (Y i)))
          ∂(fStatNullField N m) =
        ∫⁻ y, ENNReal.ofReal ((max 0 (fStatBlockLR m lam y)) ^ 2) ∂(fStatNullBlock m) := by
      have h := hmp.lintegral_comp
        (f := fun y => ENNReal.ofReal ((max 0 (fStatBlockLR m lam y)) ^ 2))
        ((measurable_const.max (measurable_fStatBlockLR m lam)).pow_const 2).ennreal_ofReal
      rw [fStatNullField]
      simpa only [Function.comp_def, sq] using h
    rw [hcomp]
    have hcongr : (fun y => ENNReal.ofReal ((max 0 (fStatBlockLR m lam y)) ^ 2)) =ᵐ[fStatNullBlock m]
        fun y => ENNReal.ofReal ((fStatBlockLR m lam y) ^ 2) := by
      filter_upwards [ae_fStatBlockLR_nonneg m lam] with y hy
      rw [max_eq_right hy]
    rw [lintegral_congr_ae hcongr, lintegral_fStatBlockLR_sq]
  · rw [ite_eq_right hij]
    let g : Fin N → (Fin m → ℝ) → ℝ≥0∞ := fun k y =>
      if k = i then ENNReal.ofReal (max 0 (fStatBlockLR m lam y))
      else if k = j then ENNReal.ofReal (max 0 (fStatBlockLR m lam y))
      else 1
    have hprod : (fun Y : Fin N → Fin m → ℝ =>
        ENNReal.ofReal (max 0 (fStatBlockLR m lam (Y i)) * max 0 (fStatBlockLR m lam (Y j)))) =
        fun Y => ∏ k : Fin N, g k (Y k) := by
      ext Y
      rw [ENNReal.ofReal_mul (le_max_left _ _),
        ← Finset.mul_prod_erase Finset.univ (fun k => g k (Y k)) (Finset.mem_univ i)]
      have hgi : g i (Y i) = ENNReal.ofReal (max 0 (fStatBlockLR m lam (Y i))) := by
        simp [g]
      rw [hgi]
      congr 1
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => g k (Y k)) hj_mem]
      have hgj : g j (Y j) = ENNReal.ofReal (max 0 (fStatBlockLR m lam (Y j))) := by
        simp [g, Ne.symm hij]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (Y k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [g, hki, hkj]
      rw [hgj, hrest, mul_one]
    have hg_meas (k : Fin N) : Measurable (g k) := by
      dsimp only [g]
      split_ifs
      · exact (measurable_const.max (measurable_fStatBlockLR m lam)).ennreal_ofReal
      · exact (measurable_const.max (measurable_fStatBlockLR m lam)).ennreal_ofReal
      · exact measurable_const
    rw [fStatNullField, hprod, TauCeti.lintegral_fintype_prod_eq_prod _ hg_meas]
    have hmean1 : ∫⁻ y, ENNReal.ofReal (max 0 (fStatBlockLR m lam y)) ∂(fStatNullBlock m) = 1 := by
      have hint : Integrable (fun y => max 0 (fStatBlockLR m lam y)) (fStatNullBlock m) := by
        refine (integrable_of_integrable_sq (measurable_fStatBlockLR m lam)
          (integrable_fStatBlockLR_sq m lam)).congr ?_
        filter_upwards [ae_fStatBlockLR_nonneg m lam] with y hy
        exact (max_eq_right hy).symm
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => le_max_left _ _)]
      have hcongr : ∫ y, max 0 (fStatBlockLR m lam y) ∂(fStatNullBlock m) = 1 := by
        rw [integral_congr_ae (by filter_upwards [ae_fStatBlockLR_nonneg m lam] with y hy; exact max_eq_right hy),
          integral_fStatBlockLR]
      rw [hcongr, ENNReal.ofReal_one]
    refine Finset.prod_eq_one fun k _ => ?_
    dsimp only [g]
    split_ifs
    · exact hmean1
    · exact hmean1
    · simp

theorem integral_fStatCellMixtureLR {N : ℕ} (hN : 0 < N) (m : ℕ) (lam : ℝ≥0) :
    ∫ Y, fStatCellMixtureLR N m lam Y ∂(fStatNullField N m) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [fStatCellMixtureLR, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_eval_max_fStatBlockLR N m lam i]
  simp only [integral_eval_max_fStatBlockLR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hN0

private theorem integrable_eval_max_mul (N m : ℕ) (lam : ℝ≥0) (i j : Fin N) :
    Integrable (fun Y : Fin N → Fin m → ℝ =>
        max 0 (fStatBlockLR m lam (Y i)) * max 0 (fStatBlockLR m lam (Y j)))
      (fStatNullField N m) := by
  have hmeas : Measurable fun Y : Fin N → Fin m → ℝ =>
      max 0 (fStatBlockLR m lam (Y i)) * max 0 (fStatBlockLR m lam (Y j)) :=
    (measurable_const.max ((measurable_fStatBlockLR m lam).comp (measurable_pi_apply i))).mul
      (measurable_const.max ((measurable_fStatBlockLR m lam).comp (measurable_pi_apply j)))
  refine ⟨hmeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => mul_nonneg (le_max_left _ _) (le_max_left _ _))).2 ?_⟩
  rw [lintegral_eval_max_mul]
  split_ifs
  · exact ENNReal.ofReal_lt_top
  · exact ENNReal.one_lt_top

private theorem integral_eval_max_mul (N m : ℕ) (lam : ℝ≥0) (i j : Fin N) :
    ∫ Y, max 0 (fStatBlockLR m lam (Y i)) * max 0 (fStatBlockLR m lam (Y j)) ∂(fStatNullField N m) =
      if i = j then (hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m else 1 := by
  have hmeas : Measurable fun Y : Fin N → Fin m → ℝ =>
      max 0 (fStatBlockLR m lam (Y i)) * max 0 (fStatBlockLR m lam (Y j)) :=
    (measurable_const.max ((measurable_fStatBlockLR m lam).comp (measurable_pi_apply i))).mul
      (measurable_const.max ((measurable_fStatBlockLR m lam).comp (measurable_pi_apply j)))
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => mul_nonneg (le_max_left _ _) (le_max_left _ _))
    hmeas.aestronglyMeasurable, lintegral_eval_max_mul]
  split_ifs
  · rw [ENNReal.toReal_ofReal (pow_nonneg (hyp0F1Two_nonneg (by positivity)) m)]
  · simp

theorem integrable_fStatCellMixtureLR_sq (N m : ℕ) (lam : ℝ≥0) :
    Integrable (fun Y => (fStatCellMixtureLR N m lam Y) ^ 2) (fStatNullField N m) := by
  have hexp : (fun Y => (fStatCellMixtureLR N m lam Y) ^ 2) =
      fun Y => ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        max 0 (fStatBlockLR m lam (Y i)) * max 0 (fStatBlockLR m lam (Y j)) := by
    ext Y
    rw [fStatCellMixtureLR, mul_pow, inv_pow,
      sq (∑ i : Fin N, max 0 (fStatBlockLR m lam (Y i))), Finset.sum_mul_sum]
  rw [hexp]
  exact (integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => integrable_eval_max_mul N m lam i j).const_mul _

theorem integral_fStatCellMixtureLR_sq {N : ℕ} (hN : 0 < N) (m : ℕ) (lam : ℝ≥0) :
    ∫ Y, (fStatCellMixtureLR N m lam Y) ^ 2 ∂(fStatNullField N m) =
      1 + ((hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m - 1) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hexp : (fun Y => (fStatCellMixtureLR N m lam Y) ^ 2) =
      fun Y => ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        max 0 (fStatBlockLR m lam (Y i)) * max 0 (fStatBlockLR m lam (Y j)) := by
    ext Y
    rw [fStatCellMixtureLR, mul_pow, inv_pow,
      sq (∑ i : Fin N, max 0 (fStatBlockLR m lam (Y i))), Finset.sum_mul_sum]
  rw [hexp, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => integrable_eval_max_mul N m lam i j]
  have hinner (i : Fin N) :
      ∫ Y, (∑ j : Fin N, max 0 (fStatBlockLR m lam (Y i)) * max 0 (fStatBlockLR m lam (Y j)))
          ∂(fStatNullField N m) =
        (hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m + ((N : ℝ) - 1) := by
    rw [integral_finsetSum Finset.univ fun j _ => integrable_eval_max_mul N m lam i j]
    simp_rw [integral_eval_max_mul]
    rw [(Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm, ite_eq_left rfl]
    have hoff : ∑ j ∈ Finset.univ.erase i,
        (if i = j then (hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m else (1 : ℝ)) = (N : ℝ) - 1 := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          (if i = j then (hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m else (1 : ℝ)) = 1 := fun j hj =>
        ite_eq_right (Finset.ne_of_mem_erase hj).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
    rw [hoff]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]
  ring

/-- **Stretch A4.2c (Exact `TV_2nd` bound of F-statistic second-moment ceiling):**
For `N` independent cells and `m` coherent `χ²_4(λ)` blocks per cell,
`statTvDist P̄_F P₀_F ≤ (1/2) √((₀F₁(; 2; λ² / 4)^m - 1) / N)`. -/
theorem statTvDist_fStatCellMixture_le {N : ℕ} (hN : 0 < N) (m : ℕ) (lam : ℝ≥0) :
    statTvDist (fStatCellMixture N m lam) (fStatNullField N m) ≤
      (1 / 2 : ℝ) * Real.sqrt (((hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m - 1) / (N : ℝ)) := by
  rw [fStatCellMixture_eq_withDensity hN m lam]
  have h := statTvDist_withDensity_le_half_sqrt_chiSq (measurable_fStatCellMixtureLR N m lam)
    (fStatCellMixtureLR_nonneg N m lam) (integral_fStatCellMixtureLR hN m lam)
    (integrable_fStatCellMixtureLR_sq N m lam)
  rw [integral_fStatCellMixtureLR_sq hN m lam, add_sub_cancel_left] at h
  exact h

/-- **Stretch A4.2c (F-statistic statistical depth ceiling):**
Any randomized test of level `α` and power `≥ 1 - β` (with `0 ≤ 1 - α - β`) on the `N`-cell,
`m`-block F-statistic model requires `1 + 4 N (1 - α - β)² ≤ ₀F₁(; 2; λ² / 4)^m`. -/
theorem fStat_depth_ceiling {N : ℕ} (hN : 0 < N) (m : ℕ) (lam : ℝ≥0) (α β : ℝ)
    {φ : (Fin N → Fin m → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hlevel : ∫ Y, φ Y ∂(fStatNullField N m) ≤ α)
    (hpower : 1 - β ≤ ∫ Y, φ Y ∂(fStatCellMixture N m lam))
    (hmargin : 0 ≤ 1 - α - β) :
    1 + 4 * (N : ℝ) * (1 - α - β) ^ 2 ≤ (hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have htest := abs_integral_test_sub_le_half_sqrt_chiSq (measurable_fStatCellMixtureLR N m lam)
    (fStatCellMixtureLR_nonneg N m lam) (integral_fStatCellMixtureLR hN m lam)
    (integrable_fStatCellMixtureLR_sq N m lam) hφ
  rw [← fStatCellMixture_eq_withDensity hN m lam, integral_fStatCellMixtureLR_sq hN m lam,
    add_sub_cancel_left] at htest
  have hdiff : 1 - α - β ≤
      (1 / 2 : ℝ) * Real.sqrt (((hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m - 1) / (N : ℝ)) :=
    calc 1 - α - β
        ≤ ∫ Y, φ Y ∂(fStatCellMixture N m lam) - ∫ Y, φ Y ∂(fStatNullField N m) := by linarith
      _ ≤ |∫ Y, φ Y ∂(fStatCellMixture N m lam) - ∫ Y, φ Y ∂(fStatNullField N m)| := le_abs_self _
      _ ≤ (1 / 2 : ℝ) * Real.sqrt (((hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m - 1) / (N : ℝ)) := htest
  have hge1 : 1 ≤ (hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m :=
    one_le_pow₀ (one_le_hyp0F1Two (by positivity))
  have hrad_nonneg : 0 ≤ ((hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m - 1) / (N : ℝ) :=
    div_nonneg (sub_nonneg.2 hge1) hNpos.le
  have hsq : (1 - α - β) ^ 2 ≤
      ((1 / 2 : ℝ) * Real.sqrt (((hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m - 1) / (N : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hmargin hdiff 2
  rw [mul_pow, Real.sq_sqrt hrad_nonneg] at hsq
  have h4 : 4 * (1 - α - β) ^ 2 ≤ ((hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m - 1) / (N : ℝ) := by
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hNpos.le
  rw [mul_div_cancel₀ _ hNpos.ne'] at h5
  linarith

theorem isProbabilityMeasure_fStatCellMixture {N : ℕ} (hN : 0 < N) (m : ℕ) (lam : ℝ≥0) :
    IsProbabilityMeasure (fStatCellMixture N m lam) := by
  rw [fStatCellMixture_eq_withDensity hN m lam]
  exact isProbabilityMeasure_withDensity_ofReal (fStatCellMixtureLR_nonneg N m lam)
    (integrable_of_integrable_sq (measurable_fStatCellMixtureLR N m lam)
      (integrable_fStatCellMixtureLR_sq N m lam))
    (integral_fStatCellMixtureLR hN m lam)

/-- **Stretch A4.2c (test-advantage form):** For every randomized test `φ : (Fin N → Fin m → ℝ) → [0, 1]`,
`|E_{P̄_F}[φ] - E_{P₀_F}[φ]| ≤ (1/2) √((₀F₁(; 2; λ² / 4)^m - 1) / N)`. -/
theorem abs_integral_test_fStatCellMixture_sub_le {N : ℕ} (hN : 0 < N) (m : ℕ) (lam : ℝ≥0)
    {φ : (Fin N → Fin m → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) :
    |∫ Y, φ Y ∂(fStatCellMixture N m lam) - ∫ Y, φ Y ∂(fStatNullField N m)| ≤
      (1 / 2 : ℝ) * Real.sqrt (((hyp0F1Two ((lam : ℝ) ^ 2 / 4)) ^ m - 1) / (N : ℝ)) := by
  rw [fStatCellMixture_eq_withDensity hN m lam]
  have h := abs_integral_test_sub_le_half_sqrt_chiSq (measurable_fStatCellMixtureLR N m lam)
    (fStatCellMixtureLR_nonneg N m lam) (integral_fStatCellMixtureLR hN m lam)
    (integrable_fStatCellMixtureLR_sq N m lam) hφ
  rw [integral_fStatCellMixtureLR_sq hN m lam, add_sub_cancel_left] at h
  exact h

end GWCeiling
