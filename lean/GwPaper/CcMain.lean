-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwPaper.CcLaws
import GwPaper.CcRadial
import GwPaper.CcProj
import GwPaper.CcParseval
import GwPaper.CcPairSeries
import GwPaper.CcTail

/-!
# Cc: radial chaos (Laguerre-Mehler) bound for the pair covariance (frozen interface)

Source: the U5 correlated-field notes, Lemma I2, Lemma I4.
For `U, U'` jointly Gaussian, each `N(0, I₄)`, with cross-covariance `Rcov g` (`‖g‖ ≤ 1`) and radial `h`:
`Cov(h(|U|²), h(|U'|²)) = Σ_{m≥1} c_m |g|^{2m}`, `c_m = (E[h L_m^{(1)}(|U|²/2)])²/(m+1)`; used as the upper bound
with orders `1..M` and the Parseval tail.

## Proof plan (assembly). The statements below were frozen before the proofs;
only the imports and this plan were added afterwards. Inner packages: see the design notes of part Cc.
* `cc_radial_moments`: CcLaws `cc_law_vec hG hmean hcov : Q.map U = eta4`; `integral_map hG.aemeasurable`
  (integrands `h ∘ twoF`, `(h ∘ twoF)^2` are measurable: `hh.comp` of a continuous map) rewrites both integrals as
  `eta4`-integrals; CcRadial `cc_integral_twoF hh` and `cc_integral_twoF (hh.pow_const 2)` give `radMean h`,
  `radSecond h` (`rfl` after `Pi.pow_apply`). `hsq` is not needed.
* `cc_bessel`: CcProj `cc_bessel_sum (H := fun x => h (2 * x)) (hh.comp (measurable_const_mul 2)) hsq M`;
  `Finset.range (M + 1) = insert 0 (Finset.Icc 1 M)` (`Finset.range_eq_Ico`, `Finset.sum_range_succ'`, or
  `Finset.sum_range_eq_add_Ico` + `Nat.Ico_succ_right`); the `m = 0` term is `chaosCoef h 0 = radMean h ^ 2`
  (CcLagBasic `cc_chaosCoef_zero`, `cc_chaosCoef_eq`); `radSecond h` is the right side by `rfl`. `linarith`.
* `cc_pair_cov_le`: CcLaws `cc_law_pair hG hmean hcovU hcovU' hcross hg : Q.map (U, U') = ccPair g`;
  `integral_map hG.aemeasurable` turns `∫ h(|U|²) h(|U'|²) dQ` into `∫ h(|p.1|²) h(|p.2|²) d(ccPair g)`;
  CcPairSeries `cc_pair_series g hg hh hsq` (a `HasSum` with weights `‖g‖^{2m}`), CcParseval
  `cc_parseval_chaos hh hsq` (`HasSum chaosCoef (radSecond h)`), CcTail `cc_tail_bound` with `c = chaosCoef h`,
  `r = ‖g‖` (`norm_nonneg`, `hg`), `cc_chaosCoef_nonneg`; finally rewrite `chaosCoef h 0 = radMean h ^ 2`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- Splitting off the index `0` of a finite sum over `range (M + 1)`. -/
private lemma ccmain_sum_split (f : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), f m = f 0 + ∑ m ∈ Finset.Icc 1 M, f m := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    ring

/-- Measurability of `z ↦ twoF z` on `ℝ⁴`. -/
private lemma ccmain_measurable_twoF : Measurable (fun z : V4 => twoF z) := by
  unfold twoF
  fun_prop

/-- Radial moments of a standard normal vector on `ℝ⁴`. -/
theorem cc_radial_moments {U : Ω' → V4} (hG : HasGaussianLaw U Q) (hmean : ∀ i, ∫ ω, U ω i ∂Q = 0)
    (hcov : ∀ i j, ∫ ω, U ω i * U ω j ∂Q = if i = j then 1 else 0)
    {h : ℝ → ℝ} (hh : Measurable h)
    (hsq : IntegrableOn (fun x => h (2 * x) ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    ∫ ω, h (twoF (U ω)) ∂Q = radMean h ∧ ∫ ω, h (twoF (U ω)) ^ 2 ∂Q = radSecond h := by
  have hlaw : Q.map U = eta4 := cc_law_vec hG hmean hcov
  have hA : ∫ ω, h (twoF (U ω)) ∂Q = ∫ z, h (twoF z) ∂eta4 := by
    rw [← hlaw]
    exact (integral_map (f := fun z : V4 => h (twoF z)) hG.aemeasurable
      (hh.comp ccmain_measurable_twoF).aestronglyMeasurable).symm
  have hB : ∫ ω, h (twoF (U ω)) ^ 2 ∂Q = ∫ z, h (twoF z) ^ 2 ∂eta4 := by
    rw [← hlaw]
    exact (integral_map (f := fun z : V4 => h (twoF z) ^ 2) hG.aemeasurable
      ((hh.comp ccmain_measurable_twoF).pow_const 2).aestronglyMeasurable).symm
  constructor
  · rw [hA]
    exact cc_integral_twoF hh
  · rw [hB]
    exact cc_integral_twoF (Φ := fun y => h y ^ 2) (hh.pow_const 2)

/-- Bessel's inequality for the radial chaos coefficients. -/
theorem cc_bessel {h : ℝ → ℝ} (hh : Measurable h)
    (hsq : IntegrableOn (fun x => h (2 * x) ^ 2 * x * Real.exp (-x)) (Ioi 0)) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, chaosCoef h m ≤ radSecond h - radMean h ^ 2 := by
  have hB : ∑ m ∈ Finset.range (M + 1), chaosCoef h m ≤ radSecond h := by
    have h1 : ∑ m ∈ Finset.range (M + 1), ccCoef (fun x => h (2 * x)) m ^ 2 / ((m : ℝ) + 1)
        ≤ radSecond h :=
      cc_bessel_sum (H := fun x => h (2 * x)) (hh.comp (measurable_const_mul 2)) hsq M
    have h2 : ∑ m ∈ Finset.range (M + 1), chaosCoef h m =
        ∑ m ∈ Finset.range (M + 1), ccCoef (fun x => h (2 * x)) m ^ 2 / ((m : ℝ) + 1) :=
      Finset.sum_congr rfl (fun m _ => cc_chaosCoef_eq h m)
    rw [h2]
    exact h1
  rw [ccmain_sum_split (chaosCoef h) M, cc_chaosCoef_zero] at hB
  linarith

/-- Pair covariance bound (Mehler/Hille-Hardy for the radial part on `ℂ²`). -/
theorem cc_pair_cov_le {U U' : Ω' → V4} (hG : HasGaussianLaw (fun ω => (U ω, U' ω)) Q)
    (hmean : ∀ i, ∫ ω, U ω i ∂Q = 0 ∧ ∫ ω, U' ω i ∂Q = 0)
    (hcovU : ∀ i j, ∫ ω, U ω i * U ω j ∂Q = if i = j then 1 else 0)
    (hcovU' : ∀ i j, ∫ ω, U' ω i * U' ω j ∂Q = if i = j then 1 else 0)
    {g : ℂ} (hcross : ∀ i j, ∫ ω, U ω i * U' ω j ∂Q = Rcov g i j) (hg : ‖g‖ ≤ 1)
    {h : ℝ → ℝ} (hh : Measurable h)
    (hsq : IntegrableOn (fun x => h (2 * x) ^ 2 * x * Real.exp (-x)) (Ioi 0)) (M : ℕ) :
    ∫ ω, h (twoF (U ω)) * h (twoF (U' ω)) ∂Q - radMean h ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 M, chaosCoef h m * ‖g‖ ^ (2 * m) +
        (radSecond h - radMean h ^ 2 - ∑ m ∈ Finset.Icc 1 M, chaosCoef h m) * ‖g‖ ^ (2 * (M + 1)) := by
  have hlaw : Q.map (fun ω => (U ω, U' ω)) = ccPair g := cc_law_pair hG hmean hcovU hcovU' hcross hg
  have hmeasf : Measurable (fun p : V4 × V4 => h (twoF p.1) * h (twoF p.2)) :=
    Measurable.mul ((hh.comp ccmain_measurable_twoF).comp measurable_fst)
      ((hh.comp ccmain_measurable_twoF).comp measurable_snd)
  have hint : ∫ ω, h (twoF (U ω)) * h (twoF (U' ω)) ∂Q =
      ∫ p, h (twoF p.1) * h (twoF p.2) ∂(ccPair g) := by
    rw [← hlaw]
    exact (integral_map (f := fun p : V4 × V4 => h (twoF p.1) * h (twoF p.2)) hG.aemeasurable
      hmeasf.aestronglyMeasurable).symm
  have hB := cc_pair_series g hg hh hsq
  have hS := cc_parseval_chaos hh hsq
  have htail := cc_tail_bound (c := chaosCoef h) (S := radSecond h)
    (B := ∫ p, h (twoF p.1) * h (twoF p.2) ∂(ccPair g))
    (cc_chaosCoef_nonneg h) hS hB (norm_nonneg g) hg M
  rw [cc_chaosCoef_zero] at htail
  rw [hint]
  exact htail

end GwPaper.Cr
