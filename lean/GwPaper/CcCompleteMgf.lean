-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcLagBasic
import GwPaper.CcLagSpan

/-!
# CcCompleteMgf: orthogonality to all `L_m` kills the weighted mgf near 0 (package)

Let `f` be a.e.-strongly measurable on `(0,∞)` with `∫ f² w < ∞` (`w = x e^{-x}`).
* `cc_integrableOn_abs_exp`: `|f| e^{|t| x} w` is integrable on `(0,∞)` for `|t| < 1/2`.
* `cc_moments_vanish`: if `∫ f L_m w = 0` for all `m`, then `∫ f x^k w = 0` for all `k`.
* `cc_mgf_vanish`: if all moments `∫ f x^k w` vanish, then `∫ f e^{t x} w = 0` for `|t| < 1/2`.

Source: standard completeness proof of the Laguerre system (the design notes of part Cc "Completeness").

## Proof plan
1. `cc_integrableOn_abs_exp`: on `Ioi 0`, `|f| e^{|t|x} ≤ (f² + e^{2|t|x})/2` (`two_mul_le_add_sq` with
   `|f| * e^{|t|x}`; `Real.exp_add`/`← Real.exp_natCast_mul`: `(e^{|t|x})² = e^{2|t|x}`); multiply by `w ≥ 0`;
   `Integrable.mono'` with dominating `(f² w + e^{2|t| x} w)/2`, integrable by the hypothesis and
   `CcGamma.cc_integrableOn_pow_exp_w 0 (c := 2|t|)` (`2|t| < 1`).
2. `cc_moments_vanish`: `CcLagSpan.cc_pow_mem_lag_span k` gives `x^k = Σ_{m ≤ k} β_m L_m(x)`; rewrite the integrand,
   `Finset.mul_sum`, `integral_finset_sum` (integrability: CcLagBasic `cc_integrableOn_mul_lag`), every term `0`.
3. `cc_mgf_vanish`: `e^{t x} = Σ_k (t x)^k / k!` (`Real.exp_eq_exp_ℝ`, `NormedSpace.exp_eq_tsum_div` or
   `Real.hasSum_exp`... search `hasSum_pow_div_factorial`); so `f e^{tx} w = Σ_k t^k/k! · f x^k w` pointwise.
   `integral_tsum` (or `hasSum_integral_of_dominated_convergence` with bound `|t|^k/k! |f| x^k w`, whose sum is
   `|f| e^{|t| x} w`, integrable by step 1): `∫ f e^{tx} w = Σ_k t^k/k! ∫ f x^k w = 0`.
   Each `f x^k w` is integrable: `|f| x^k ≤ k! |t|^{-k} |f| e^{|t|x}` is awkward at `t = 0`; instead use
   `cc_integrableOn_mul_of_sq` with `G = x^k` (`x^{2k} w` integrable, CcGamma).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_integrableOn_abs_exp {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hf2 : IntegrableOn (fun x => f x ^ 2 * x * Real.exp (-x)) (Ioi 0)) {t : ℝ} (ht : |t| < 1 / 2) :
    IntegrableOn (fun x => |f x| * Real.exp (|t| * x) * (x * Real.exp (-x))) (Ioi 0) := by
  have hE : IntegrableOn (fun x : ℝ => x ^ 0 * Real.exp (2 * |t| * x) * (x * Real.exp (-x))) (Ioi 0) :=
    cc_integrableOn_pow_exp_w 0 (by linarith)
  refine Integrable.mono' ((Integrable.add hf2 hE).div_const 2) ?_ ?_
  · have he : AEStronglyMeasurable (fun x : ℝ => Real.exp (|t| * x) * (x * Real.exp (-x)))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (by fun_prop : Continuous fun x : ℝ => Real.exp (|t| * x) * (x * Real.exp (-x))).aestronglyMeasurable
    exact (hf.norm.mul he).congr (Eventually.of_forall (fun x => by simp only [Pi.mul_apply, Real.norm_eq_abs]; ring))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (0 : ℝ) < x := hx
    have hw : 0 ≤ x * Real.exp (-x) := mul_nonneg hx'.le (Real.exp_pos _).le
    have hsq : Real.exp (|t| * x) ^ 2 = Real.exp (2 * |t| * x) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h1 : |f x| * Real.exp (|t| * x) ≤ (f x ^ 2 + Real.exp (2 * |t| * x)) / 2 := by
      nlinarith [sq_abs (f x), sq_nonneg (|f x| - Real.exp (|t| * x)), hsq]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc |f x| * Real.exp (|t| * x) * (x * Real.exp (-x))
        ≤ (f x ^ 2 + Real.exp (2 * |t| * x)) / 2 * (x * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_right h1 hw
      _ = _ := by simp only [pow_zero, one_mul, Pi.add_apply]; ring

theorem cc_moments_vanish {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hf2 : IntegrableOn (fun x => f x ^ 2 * x * Real.exp (-x)) (Ioi 0))
    (horth : ∀ m : ℕ, ∫ x in Ioi (0 : ℝ), f x * lagL m x * x * Real.exp (-x) = 0) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), f x * x ^ k * x * Real.exp (-x) = 0 := by
  obtain ⟨β, hβ⟩ := cc_pow_mem_lag_span k
  have hrw : ∀ x : ℝ, f x * x ^ k * x * Real.exp (-x) =
      ∑ m ∈ Finset.range (k + 1), β m * (f x * lagL m x * x * Real.exp (-x)) := by
    intro x
    rw [hβ x, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ => by ring)
  simp_rw [hrw]
  rw [integral_finsetSum _ (fun m _ => (cc_integrableOn_mul_lag hf hf2 m).const_mul (β m))]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  rw [integral_const_mul, horth m, mul_zero]

theorem cc_mgf_vanish {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hf2 : IntegrableOn (fun x => f x ^ 2 * x * Real.exp (-x)) (Ioi 0))
    (hmom : ∀ k : ℕ, ∫ x in Ioi (0 : ℝ), f x * x ^ k * x * Real.exp (-x) = 0) {t : ℝ} (ht : |t| < 1 / 2) :
    ∫ x in Ioi (0 : ℝ), f x * Real.exp (t * x) * x * Real.exp (-x) = 0 := by
  have hint := cc_integrableOn_abs_exp hf hf2 ht
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x : ℝ => t ^ n / (n.factorial : ℝ) * (f x * x ^ n * x * Real.exp (-x)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    intro n
    have : AEStronglyMeasurable (fun x : ℝ => x ^ n * x * Real.exp (-x))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (by fun_prop : Continuous fun x : ℝ => x ^ n * x * Real.exp (-x)).aestronglyMeasurable
    have h2 := (hf.mul this).const_mul (t ^ n / (n.factorial : ℝ))
    refine h2.congr (Eventually.of_forall (fun x => ?_))
    simp only [Pi.mul_apply]; ring
  have hbd : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖t ^ n / (n.factorial : ℝ) * (f x * x ^ n * x * Real.exp (-x))‖ ≤
        |t| ^ n / (n.factorial : ℝ) * (|f x| * x ^ n * (x * Real.exp (-x))) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (0 : ℝ) < x := hx
    rw [Real.norm_eq_abs]
    simp only [abs_mul, abs_div, abs_pow, abs_of_pos hx', abs_of_pos (Real.exp_pos (-x)),
      Nat.abs_cast]
    apply le_of_eq; ring
  have hsum : ∀ x : ℝ, HasSum (fun n : ℕ => |t| ^ n / (n.factorial : ℝ) *
      (|f x| * x ^ n * (x * Real.exp (-x)))) (|f x| * Real.exp (|t| * x) * (x * Real.exp (-x))) := by
    intro x
    have h0 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (|t| * x)
    rw [← Real.exp_eq_exp_ℝ] at h0
    have h1 := h0.mul_left (|f x| * (x * Real.exp (-x)))
    convert h1 using 1
    · funext n; rw [mul_pow]; ring
    · ring
  have hlim := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (n : ℕ) (x : ℝ) => t ^ n / (n.factorial : ℝ) * (f x * x ^ n * x * Real.exp (-x)))
    (f := fun x => f x * Real.exp (t * x) * x * Real.exp (-x))
    (fun n x => |t| ^ n / (n.factorial : ℝ) * (|f x| * x ^ n * (x * Real.exp (-x))))
    hmeas hbd
    (Eventually.of_forall (fun x => (hsum x).summable))
    (by
      refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
      exact ((hsum x).tsum_eq).symm)
    (by
      refine Eventually.of_forall (fun x => ?_)
      have h0 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t * x)
      rw [← Real.exp_eq_exp_ℝ] at h0
      have h1 := h0.mul_left (f x * x * Real.exp (-x))
      convert h1 using 1
      · funext n; rw [mul_pow]; ring
      · ring)
  have hz : (fun n : ℕ => ∫ x in Ioi (0 : ℝ), t ^ n / (n.factorial : ℝ) *
      (f x * x ^ n * x * Real.exp (-x))) = fun _ => 0 := by
    funext n
    rw [integral_const_mul, hmom n, mul_zero]
  rw [hz] at hlim
  exact hlim.unique hasSum_zero

end GwPaper.Cr
