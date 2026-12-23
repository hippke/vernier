-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtFourier
import GwExponent.Algebra.YtOrtho

/-!
# Part Yt, package `YtBessel`: integer translates of `w` form a Bessel family with bound one

Source: THEOREM.md sect. 2 ("The synthesis map sending unit vector j to √B w(B(t - t_j)) is a contraction by
Parseval on one period"); EXTENSION.md sect. D (same).

Statement. `yt_bessel_unit`: for distinct integers `m j` and any `c : Fin n → ℂ`,
`∫ |∑ⱼ cⱼ w(s - mⱼ)|² ds ≤ ∑ⱼ |cⱼ|²`.

Proof plan (Plancherel + periodic Parseval).
1. Put `g : 𝓢(ℝ, ℂ) := ∑ j, c j • SchwartzMap.compSubConstCLM ℂ (m j : ℝ) ytW`
   (`SchwartzMap.compSubConstCLM_apply : f.compSubConstCLM 𝕜 a x = f (x - a)`). Show
   `hg : ∀ s, g s = ∑ j, c j * ytW (s - m j)` (`simp [g, SchwartzMap.sum_apply, SchwartzMap.smul_apply]`;
   if `sum_apply` is missing use `Finset.induction_on` with `SchwartzMap.add_apply`).
2. Plancherel: `SchwartzMap.integral_norm_sq_fourier g : ∫ ξ, ‖𝓕 g ξ‖ ^ 2 = ∫ x, ‖g x‖ ^ 2`.
3. Fourier transform of `g`: `𝓕 g ξ = (∑ j, c j * e(-mⱼ ξ)) * ytBumpC ξ` with
   `e(-mξ) = Complex.exp (-(2π I ((m:ℝ) * ξ)))`. Use `SchwartzMap.fourier_coe`, `Real.fourier_real_eq`
   (`𝓕 f w = ∫ v, 𝐞 (-(v * w)) • f v`), `hg`, `integral_finset_sum` (each term integrable: translate of a Schwartz
   function times a bounded continuous character), `integral_const_mul`; for one translate substitute
   `v = s + m` (`integral_add_right_eq_self` / `integral_sub_right_eq_self`), split `𝐞 (-(s+m) ξ)` with
   `Real.fourierChar_apply`/`Circle.smul_def`, `Complex.exp_add`, and recognise `fourier_ytW ξ`.
4. Pointwise: `‖𝓕 g ξ‖ ^ 2 ≤ Set.indicator (Set.Icc (-(1/2)) (1/2)) (fun ξ => ‖P ξ‖ ^ 2) ξ` where `P` is the
   trigonometric sum: inside use `norm_mul`, `norm_ytBumpC_le_one`, `mul_le_of_le_one_right`; outside
   (`1/2 < |ξ|`) `ytBumpC_eq_zero`.
5. Integrate: `integral_mono` (LHS integrable: `((𝓕 g).memLp 2).integrable_norm_pow two_ne_zero`; RHS:
   `(ContinuousOn.integrableOn_Icc ...).integrable_indicator measurableSet_Icc`), then
   `integral_indicator measurableSet_Icc`, `integral_Icc_eq_integral_Ioc`, `← intervalIntegral.integral_of_le`
   and `yt_parseval_period c m hm`.
Combine 2, 4, 5 with `hg` (`integral_congr_ae`/`funext`).
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal

namespace GwExponent.Algebra

/-- Fourier transform of one weighted integer translate of `w`. -/
private theorem yt_fourier_translate (a : ℂ) (r ξ : ℝ) :
    𝓕 (fun s : ℝ => a * ytW (s - r)) ξ =
      a * Complex.exp (-(2 * Real.pi * Complex.I * ((r * ξ : ℝ) : ℂ))) * ytBumpC ξ := by
  rw [Real.fourier_real_eq, ← integral_add_right_eq_self _ r]
  simp only [add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul, Circle.smul_def,
    Circle.coe_mul]
  have h := fourier_ytW ξ
  rw [Real.fourier_real_eq] at h
  simp only [Circle.smul_def, smul_eq_mul] at h
  calc _ = ∫ s : ℝ, (a * (𝐞 (-(r * ξ)) : ℂ)) * ((𝐞 (-(s * ξ)) : ℂ) * ytW s) := by
          congr 1; funext s; ring
    _ = _ := by
      rw [integral_const_mul, h, Real.fourierChar_apply]
      congr 3; push_cast; ring

/-- Fourier transform of a finite combination of translates of `w`. -/
private theorem yt_fourier_sum {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) (ξ : ℝ) :
    𝓕 (fun s : ℝ => ∑ j, c j * ytW (s - r j)) ξ =
      (∑ j, c j * Complex.exp (-(2 * Real.pi * Complex.I * ((r j * ξ : ℝ) : ℂ)))) * ytBumpC ξ := by
  have hint : ∀ j, Integrable (fun v : ℝ => 𝐞 (-(v * ξ)) • (c j * ytW (v - r j))) := by
    intro j
    have hf : Integrable (fun v : ℝ => c j * ytW (v - r j)) :=
      (ytW_integrable.comp_sub_right (r j)).const_mul (c j)
    simpa [mul_comm] using
      (Real.fourierIntegral_convergent_iff (V := ℝ) (μ := volume) ξ).2 hf
  rw [Real.fourier_real_eq]
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ (fun j _ => hint j), Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← yt_fourier_translate, Real.fourier_real_eq]

/-- Continuity of the squared modulus of a trigonometric polynomial. -/
private theorem yt_trig_continuous {n : ℕ} (c : Fin n → ℂ) (m : Fin n → ℤ) :
    Continuous (fun ξ : ℝ =>
      ‖∑ j, c j * Complex.exp (-(2 * Real.pi * Complex.I * (((m j : ℝ) * ξ : ℝ) : ℂ)))‖ ^ 2) := by
  fun_prop

theorem yt_bessel_unit {n : ℕ} (c : Fin n → ℂ) (m : Fin n → ℤ) (hm : Function.Injective m) :
    ∫ s : ℝ, ‖∑ j, c j * ytW (s - m j)‖ ^ 2 ≤ ∑ j, ‖c j‖ ^ 2 := by
  set P : ℝ → ℂ := fun ξ =>
    ∑ j, c j * Complex.exp (-(2 * Real.pi * Complex.I * (((m j : ℝ) * ξ : ℝ) : ℂ))) with hP
  let g : 𝓢(ℝ, ℂ) := ∑ j, c j • SchwartzMap.compSubConstCLM ℂ (m j : ℝ) ytW
  have hg : (g : ℝ → ℂ) = fun s => ∑ j, c j * ytW (s - m j) := by
    funext s; simp [g, compSubConstCLM_apply]
  have hFg : ∀ ξ, 𝓕 g ξ = P ξ * ytBumpC ξ := by
    intro ξ; rw [SchwartzMap.fourier_coe, hg, yt_fourier_sum]
  have hpl := SchwartzMap.integral_norm_sq_fourier g
  rw [hg] at hpl
  rw [← hpl]
  set I : Set ℝ := Set.Icc (-(1 / 2)) (1 / 2)
  have hpt : ∀ ξ, ‖𝓕 g ξ‖ ^ 2 ≤ I.indicator (fun ξ => ‖P ξ‖ ^ 2) ξ := by
    intro ξ
    rw [hFg, norm_mul, mul_pow]
    by_cases hξ : ξ ∈ I
    · rw [Set.indicator_of_mem hξ]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (norm_ytBumpC_le_one ξ))
    · rw [Set.indicator_of_notMem hξ]
      have h2 : 1 / 2 ≤ |ξ| := by
        simp only [I, Set.mem_Icc, not_and_or, not_le] at hξ
        rcases hξ with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [ytBumpC_eq_zero h2]; simp
  have hcont : Continuous (fun ξ => ‖P ξ‖ ^ 2) := yt_trig_continuous c m
  have hL : Integrable (fun ξ => ‖𝓕 g ξ‖ ^ 2) :=
    ((𝓕 g).memLp 2).integrable_norm_pow two_ne_zero
  have hR : Integrable (I.indicator (fun ξ => ‖P ξ‖ ^ 2)) :=
    (hcont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  calc ∫ ξ, ‖𝓕 g ξ‖ ^ 2 ≤ ∫ ξ, I.indicator (fun ξ => ‖P ξ‖ ^ 2) ξ := integral_mono hL hR hpt
    _ = ∫ ξ in I, ‖P ξ‖ ^ 2 := integral_indicator measurableSet_Icc
    _ = ∫ ξ in (-(1 / 2) : ℝ)..(1 / 2), ‖P ξ‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
    _ = ∑ j, ‖c j‖ ^ 2 := yt_parseval_period c m hm

end GwExponent.Algebra
