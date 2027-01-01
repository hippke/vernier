-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcGamma

/-!
# CcLagBasic: elementary facts on `lagL`, integrability, `chaosCoef` (package)

Statements (`w(x) = x e^{-x}`, `L_m = lagL m`):
* `L_0 = 1`, `L_m(x) = P_m(-x)` (`ccLagP`), `|L_m(x)| ≤ P_m(|x|)`, `L_m` continuous.
* `L_m L_n w`, `L_m² w`, `L_m² e^{c x} w` (`c < 1`) are integrable on `(0, ∞)`.
* Weighted Cauchy-Schwarz integrability: if `F² w` and `G² w` are integrable then so is `F G w`.
* `chaosCoef h 0 = radMean h ^ 2`, `chaosCoef h m = ccCoef (h (2·)) m ^ 2/(m+1)`, `chaosCoef h m ≥ 0`.

Source: CrDefs (`lagL`, `chaosCoef`), the U5 correlated-field notes, Lemma I4 (normalisation).

## Proof plan
1. `cc_lagL_zero`: `simp [lagL]` (`Finset.range_one`, `Nat.choose_self`).
2. `cc_lagL_eq_lagP`: unfold both; `Finset.sum_congr rfl`; `(-1)^k * x^k = (-x)^k` (`neg_pow`, `mul_comm`); `ring`.
3. `cc_abs_lagL_le`: `Finset.abs_sum_le_sum_abs`, then termwise `abs_mul`, `abs_pow`, `abs_div`, `abs_neg`, choose and
   factorial are nonnegative (`Nat.cast_nonneg`).
4. `cc_continuous_lagL`: `continuity`/`fun_prop` on the finite sum (`continuous_finset_sum`).
5. Integrability of polynomial times weight: expand `L_m L_n` as a double finite sum of monomials
   (`Finset.sum_mul_sum`), use `integrable_finsetSum` and `CcGamma.cc_integrableOn_pow_exp_w` with `c = 0`
   (`Real.exp (0 * x) = 1`) and `IntegrableOn.const_mul`; `IntegrableOn.congr_fun` to match the shape.
   `cc_integrableOn_lag_sq_exp_w` the same with `c < 1`.
6. `cc_integrableOn_mul_of_sq`: pointwise on `Ioi 0` (`w ≥ 0`): `|F G w| ≤ (F² w + G² w)/2` (`two_mul_le_add_sq`,
   `abs_mul_abs_self`); `Integrable.mono'` with dominating function `(F² w + G² w)/2`; AE-strong measurability from
   `hF.mul hG` times the continuous weight.
7. `cc_integrableOn_mul_lag`: step 6 with `G = L_m` and step 5 (`cc_integrableOn_lag_sq_w`).
8. `cc_chaosCoef_zero`: `chaosCoef`, `cc_lagL_zero`, `mul_one`, `radMean`, `div_one` (cast `((0:ℕ):ℝ) + 1 = 1`).
   `cc_chaosCoef_eq` is `rfl`; `cc_chaosCoef_nonneg`: `div_nonneg (sq_nonneg _) (by positivity)`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Finite double sum of monomials times `e^{cx} (x e^{-x})` is integrable on `(0, ∞)` (`c < 1`). -/
theorem cc_lag_int_double {c : ℝ} (hc : c < 1) (m n : ℕ) (a : ℕ → ℕ → ℝ) :
    IntegrableOn (fun x : ℝ => ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      a k j * x ^ (k + j) * Real.exp (c * x) * (x * Real.exp (-x))) (Ioi 0) := by
  refine integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ => ?_))
  have h : IntegrableOn (fun x : ℝ => a k j * (x ^ (k + j) * Real.exp (c * x) * (x * Real.exp (-x))))
      (Ioi 0) := (cc_integrableOn_pow_exp_w (k + j) hc).const_mul (a k j)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  ring

/-- Product of two Laguerre polynomials as a double sum of monomials. -/
theorem cc_lag_mul_key (m n : ℕ) (c x : ℝ) :
    lagL m x * lagL n x * Real.exp (c * x) * (x * Real.exp (-x)) =
    ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) / (k.factorial : ℝ)) *
        ((-1 : ℝ) ^ j * ((n + 1).choose (n - j) : ℝ) / (j.factorial : ℝ)) * x ^ (k + j) *
        Real.exp (c * x) * (x * Real.exp (-x)) := by
  unfold lagL
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem cc_lagL_zero (x : ℝ) : lagL 0 x = 1 := by
  simp [lagL]

theorem cc_lagL_eq_lagP (m : ℕ) (x : ℝ) : lagL m x = ccLagP m (-x) := by
  unfold lagL ccLagP
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [neg_pow x k]
  ring

theorem cc_abs_lagL_le (m : ℕ) (x : ℝ) : |lagL m x| ≤ ccLagP m |x| := by
  unfold lagL ccLagP
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [abs_div, abs_mul, abs_pow]

theorem cc_continuous_lagL (m : ℕ) : Continuous (lagL m) := by
  unfold lagL
  exact continuous_finsetSum _ (fun k _ => by fun_prop)

theorem cc_integrableOn_lag_mul_lag_w (m n : ℕ) :
    IntegrableOn (fun x => lagL m x * lagL n x * x * Real.exp (-x)) (Ioi 0) := by
  have hint := cc_lag_int_double (c := 0) (by norm_num) m n
    (fun k j => ((-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) / (k.factorial : ℝ)) *
      ((-1 : ℝ) ^ j * ((n + 1).choose (n - j) : ℝ) / (j.factorial : ℝ)))
  refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
  have h := cc_lag_mul_key m n 0 x
  simp only [zero_mul, Real.exp_zero, mul_one] at h ⊢
  linear_combination (-1 : ℝ) * h

theorem cc_integrableOn_lag_sq_w (m : ℕ) :
    IntegrableOn (fun x => lagL m x ^ 2 * x * Real.exp (-x)) (Ioi 0) := by
  refine (cc_integrableOn_lag_mul_lag_w m m).congr_fun (fun x _ => ?_) measurableSet_Ioi
  ring

theorem cc_integrableOn_lag_sq_exp_w (m : ℕ) {c : ℝ} (hc : c < 1) :
    IntegrableOn (fun x => lagL m x ^ 2 * Real.exp (c * x) * (x * Real.exp (-x))) (Ioi 0) := by
  refine (cc_lag_int_double hc m m
    (fun k j => ((-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) / (k.factorial : ℝ)) *
      ((-1 : ℝ) ^ j * ((m + 1).choose (m - j) : ℝ) / (j.factorial : ℝ)))).congr_fun
    (fun x _ => ?_) measurableSet_Ioi
  have h := cc_lag_mul_key m m c x
  linear_combination (-1 : ℝ) * h

theorem cc_integrableOn_mul_of_sq {F G : ℝ → ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))))
    (hG : AEStronglyMeasurable G (volume.restrict (Ioi (0 : ℝ))))
    (hF2 : IntegrableOn (fun x => F x ^ 2 * x * Real.exp (-x)) (Ioi 0))
    (hG2 : IntegrableOn (fun x => G x ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    IntegrableOn (fun x => F x * G x * x * Real.exp (-x)) (Ioi 0) := by
  refine Integrable.mono' ((Integrable.add hF2 hG2).div_const 2) ?_ ?_
  · have hx : AEStronglyMeasurable (fun x : ℝ => x) (volume.restrict (Ioi (0 : ℝ))) :=
      (continuous_id).aestronglyMeasurable
    have he : AEStronglyMeasurable (fun x : ℝ => Real.exp (-x)) (volume.restrict (Ioi (0 : ℝ))) :=
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).aestronglyMeasurable
    exact ((hF.mul hG).mul hx).mul he
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (0 : ℝ) < x := hx
    have hw : 0 ≤ x * Real.exp (-x) := mul_nonneg hx'.le (Real.exp_pos _).le
    have h1 : |F x| * |G x| ≤ (F x ^ 2 + G x ^ 2) / 2 := by
      nlinarith [sq_abs (F x), sq_abs (G x), sq_nonneg (|F x| - |G x|)]
    rw [Real.norm_eq_abs]
    simp only [abs_mul, abs_of_pos hx', abs_of_pos (Real.exp_pos (-x))]
    calc |F x| * |G x| * x * Real.exp (-x) = |F x| * |G x| * (x * Real.exp (-x)) := by ring
      _ ≤ (F x ^ 2 + G x ^ 2) / 2 * (x * Real.exp (-x)) := mul_le_mul_of_nonneg_right h1 hw
      _ = (F x ^ 2 * x * Real.exp (-x) + G x ^ 2 * x * Real.exp (-x)) / 2 := by ring

theorem cc_integrableOn_mul_lag {F : ℝ → ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))))
    (hF2 : IntegrableOn (fun x => F x ^ 2 * x * Real.exp (-x)) (Ioi 0)) (m : ℕ) :
    IntegrableOn (fun x => F x * lagL m x * x * Real.exp (-x)) (Ioi 0) := by
  exact cc_integrableOn_mul_of_sq hF (cc_continuous_lagL m).aestronglyMeasurable hF2
    (cc_integrableOn_lag_sq_w m)

theorem cc_chaosCoef_zero (h : ℝ → ℝ) : chaosCoef h 0 = radMean h ^ 2 := by
  unfold chaosCoef radMean
  simp [cc_lagL_zero]

theorem cc_chaosCoef_eq (h : ℝ → ℝ) (m : ℕ) :
    chaosCoef h m = ccCoef (fun x => h (2 * x)) m ^ 2 / ((m : ℝ) + 1) := by
  rfl

theorem cc_chaosCoef_nonneg (h : ℝ → ℝ) (m : ℕ) : 0 ≤ chaosCoef h m := by
  unfold chaosCoef
  exact div_nonneg (sq_nonneg _) (by positivity)

end GwPaper.Cr
