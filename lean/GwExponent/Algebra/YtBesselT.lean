-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtBessel
import GwExponent.Algebra.YtPhiInt

/-!
# Part Yt, package `YtBesselT`: Bessel bound for the synthesis functions at rate `B`

Source: THEOREM.md sect. 2 (contraction of the synthesis map).

Statements. For `B > 0`, lattice times `t j = t₀ + m j / B` with `m` injective and any `c`:
* `yt_bessel_integrable`: `t ↦ ‖∑ⱼ cⱼ φⱼ(t)‖²` is integrable;
* `yt_bessel`: `∫ ‖∑ⱼ cⱼ φⱼ(t)‖² dt ≤ ∑ⱼ ‖cⱼ‖²`;
* `yt_bessel_lintegral`: the same as a lintegral of `‖·‖ₑ²` against `ofReal`.

Plan.
* `yt_bessel_integrable`: the sum is in `L²` (`memLp_finsetSum` with `(ytPhi_memLp hB _).const_mul (c j)`),
  then `MemLp.integrable_norm_pow` (`p = 2`).
* `yt_bessel`: by `ytPhi_lattice` (unfold `ytTimes`), `∑ⱼ cⱼ φⱼ(t) = √B · G(B (t - t₀))` with
  `G s = ∑ⱼ cⱼ w(s - mⱼ)` (`Finset.mul_sum`, ring). So `‖·‖² = B ‖G(B(t - t₀))‖²` (`norm_mul`,
  `Complex.norm_real`, `Real.sq_sqrt hB.le`). Then `integral_const_mul`, translation
  `integral_sub_right_eq_self (fun x => ‖G (B * x)‖ ^ 2) t₀`, scaling `Measure.integral_comp_mul_left
  (fun y => ‖G y‖ ^ 2) B : ∫ x, g (B * x) = |B⁻¹| • ∫ y, g y`, `abs_inv`, `abs_of_pos hB`, `B * B⁻¹ = 1`,
  and finally `yt_bessel_unit c m hm`.
* `yt_bessel_lintegral`: `‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2)` (`ofReal_norm`, `ENNReal.ofReal_pow`),
  `← ofReal_integral_eq_lintegral_ofReal yt_bessel_integrable (ae_of_all _ (fun _ => by positivity))`,
  `ENNReal.ofReal_le_ofReal yt_bessel`.
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

theorem yt_bessel_integrable {n : ℕ} {B : ℝ} (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ) (c : Fin n → ℂ) :
    Integrable (fun t : ℝ => ‖∑ j, c j * ytPhi B (ytTimes t₀ B m j) t‖ ^ 2) := by
  have hmem : MemLp (fun t : ℝ => ∑ j, c j * ytPhi B (ytTimes t₀ B m j) t) 2 := by
    refine memLp_finsetSum _ (fun j _ => ?_)
    exact (ytPhi_memLp hB _).const_mul (c j)
  have := hmem.integrable_norm_pow (p := 2) (by norm_num)
  simpa using this

/-- The sum of translated synthesis functions as `√B · G (B (t - t₀))`. -/
private lemma yt_sum_eq {n : ℕ} {B : ℝ} (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ) (c : Fin n → ℂ)
    (t : ℝ) :
    ∑ j, c j * ytPhi B (ytTimes t₀ B m j) t =
      (Real.sqrt B : ℂ) * ∑ j, c j * ytW (B * (t - t₀) - m j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show ytTimes t₀ B m j = t₀ + (m j : ℝ) / B from rfl, ytPhi_lattice hB.ne' t₀ (m j) t]
  ring

theorem yt_bessel {n : ℕ} {B : ℝ} (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ)
    (hm : Function.Injective m) (c : Fin n → ℂ) :
    ∫ t : ℝ, ‖∑ j, c j * ytPhi B (ytTimes t₀ B m j) t‖ ^ 2 ≤ ∑ j, ‖c j‖ ^ 2 := by
  set G : ℝ → ℂ := fun s => ∑ j, c j * ytW (s - m j) with hG
  have h1 : ∀ t : ℝ, ‖∑ j, c j * ytPhi B (ytTimes t₀ B m j) t‖ ^ 2 = B * ‖G (B * (t - t₀))‖ ^ 2 := by
    intro t
    rw [yt_sum_eq hB t₀ m c t, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hB.le]
  simp_rw [h1]
  rw [integral_const_mul]
  have h2 : ∫ t : ℝ, ‖G (B * (t - t₀))‖ ^ 2 = ∫ t : ℝ, ‖G (B * t)‖ ^ 2 :=
    integral_sub_right_eq_self (fun x => ‖G (B * x)‖ ^ 2) t₀
  rw [h2, Measure.integral_comp_mul_left (fun y => ‖G y‖ ^ 2) B, abs_inv, abs_of_pos hB,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  exact yt_bessel_unit c m hm

theorem yt_bessel_lintegral {n : ℕ} {B : ℝ} (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ)
    (hm : Function.Injective m) (c : Fin n → ℂ) :
    ∫⁻ t : ℝ, ‖∑ j, c j * ytPhi B (ytTimes t₀ B m j) t‖ₑ ^ 2 ≤
      ENNReal.ofReal (∑ j, ‖c j‖ ^ 2) := by
  have h1 : ∀ t : ℝ, ‖∑ j, c j * ytPhi B (ytTimes t₀ B m j) t‖ₑ ^ 2 =
      ENNReal.ofReal (‖∑ j, c j * ytPhi B (ytTimes t₀ B m j) t‖ ^ 2) := by
    intro t
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (yt_bessel_integrable hB t₀ m c)
    (ae_of_all _ (fun _ => by positivity))]
  exact ENNReal.ofReal_le_ofReal (yt_bessel hB t₀ m hm c)

end GwExponent.Algebra
