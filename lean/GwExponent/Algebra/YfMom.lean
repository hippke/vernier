-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfBasic

/-!
# Part Yf, package `YfMom`: one-dimensional `L¹` integrals of the synthesis functions

Source: EXTENSION.md sect. D (the tail of `φ_j` outside `[-(T+1), T+1]`: Schwartz decay of `w`). We use the single
weight `(t - τ)²`: on `|t - τ| ≥ 1` it is `≥ 1`, and `∫ (t - τ)² |φ_τ(t)| dt = B^{-1/2} m₂ / B²`.

Statements (`B > 0`):
* `yf_phi_sq_integrable`: `t ↦ (t - τ)² ‖φ_τ(t)‖` is integrable.
* `yf_phi_norm_integral`: `∫ ‖φ_τ‖ = B^{-1/2} m₀`.
* `yf_phi_sq_integral`: `∫ (t - τ)² ‖φ_τ(t)‖ dt = B^{-1/2} (m₂ / B²)`.
(`φ_τ = ytPhi B τ`, `m_k = ytMom k = ∫ |s|^k ‖w s‖`.)

Plan. `‖ytPhi B τ t‖ = √B ‖w (B (t - τ))‖` (`ytPhi`, `norm_mul`, `Complex.norm_real`, `Real.norm_eq_abs`,
`abs_of_nonneg (Real.sqrt_nonneg B)`).
* Integrability: `g s := |s|^2 ‖w s‖` is integrable (`ytMom_integrable 2`); `x ↦ g (B x)` integrable
  (`Integrable.comp_mul_left' _ hB.ne'`), then `.comp_sub_right τ`, `.const_mul (√B / B²)`, and
  `(t - τ)² √B ‖w(B(t-τ))‖ = (√B / B²) · |B (t - τ)|² ‖w (B (t - τ))‖` (`sq_abs`, `mul_pow`, `field_simp`);
  `Integrable.congr`/`funext`.
* Integrals: translation `integral_sub_right_eq_self (fun x => G x) τ` (`∫ G (t - τ) dt = ∫ G`), scaling
  `Measure.integral_comp_mul_left (fun y => H y) B : ∫ x, H (B * x) = |B⁻¹| • ∫ y, H y` with
  `H y = (y / B)² √B ‖w y‖` resp. `H y = √B ‖w y‖` (`mul_div_cancel_left₀ _ hB.ne'`), `integral_const_mul`,
  `abs_inv`, `abs_of_pos hB`, `smul_eq_mul`, unfold `ytMom` (`pow_zero`, `one_mul`, `sq_abs`), and
  `B⁻¹ √B = (√B)⁻¹` (`Real.sqrt_eq_iff`, or `field_simp` with `Real.sq_sqrt hB.le`, `Real.sqrt_pos.2 hB`).
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

/-- Pointwise norm of `ytPhi`. -/
private lemma norm_ytPhi_eq (B τ t : ℝ) :
    ‖ytPhi B τ t‖ = Real.sqrt B * ‖ytW (B * (t - τ))‖ := by
  unfold ytPhi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg B)]

/-- Rewriting the weighted integrand as a rescaled translate of `|s|^2 ‖w s‖`. -/
private lemma sq_mul_norm_ytPhi {B : ℝ} (hB : 0 < B) (τ t : ℝ) :
    (t - τ) ^ 2 * ‖ytPhi B τ t‖ =
      (Real.sqrt B / B ^ 2) * (|B * (t - τ)| ^ 2 * ‖ytW (B * (t - τ))‖) := by
  rw [norm_ytPhi_eq, sq_abs, mul_pow]
  field_simp

theorem yf_phi_sq_integrable {B : ℝ} (hB : 0 < B) (τ : ℝ) :
    Integrable (fun t : ℝ => (t - τ) ^ 2 * ‖ytPhi B τ t‖) := by
  have h1 : Integrable (fun x : ℝ => |B * x| ^ 2 * ‖ytW (B * x)‖) :=
    (ytMom_integrable 2).comp_mul_left' hB.ne'
  have h2 := (h1.comp_sub_right τ).const_mul (Real.sqrt B / B ^ 2)
  refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [sq_mul_norm_ytPhi hB]

theorem yf_phi_norm_integral {B : ℝ} (hB : 0 < B) (τ : ℝ) :
    ∫ t : ℝ, ‖ytPhi B τ t‖ = (Real.sqrt B)⁻¹ * ytMom 0 := by
  have hs : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hB).ne'
  have h : ∀ t : ℝ, ‖ytPhi B τ t‖ = (fun y : ℝ => Real.sqrt B * ‖ytW y‖) (B * (t - τ)) :=
    fun t => norm_ytPhi_eq B τ t
  simp_rw [h]
  have e1 := integral_sub_right_eq_self (μ := volume)
    (fun x : ℝ => (fun y : ℝ => Real.sqrt B * ‖ytW y‖) (B * x)) τ
  rw [e1, Measure.integral_comp_mul_left (fun y : ℝ => Real.sqrt B * ‖ytW y‖) B,
    integral_const_mul, abs_inv, abs_of_pos hB, smul_eq_mul]
  unfold ytMom
  simp only [pow_zero, one_mul]
  have : (Real.sqrt B)⁻¹ = B⁻¹ * Real.sqrt B := by
    field_simp
    exact (Real.sq_sqrt hB.le).symm
  rw [this]
  ring

theorem yf_phi_sq_integral {B : ℝ} (hB : 0 < B) (τ : ℝ) :
    ∫ t : ℝ, (t - τ) ^ 2 * ‖ytPhi B τ t‖ = (Real.sqrt B)⁻¹ * (ytMom 2 / B ^ 2) := by
  have hs : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hB).ne'
  have h : ∀ t : ℝ, (t - τ) ^ 2 * ‖ytPhi B τ t‖ =
      (fun y : ℝ => (Real.sqrt B / B ^ 2) * (|y| ^ 2 * ‖ytW y‖)) (B * (t - τ)) := by
    intro t
    exact sq_mul_norm_ytPhi hB τ t
  simp_rw [h]
  have e1 := integral_sub_right_eq_self (μ := volume)
    (fun x : ℝ => (fun y : ℝ => (Real.sqrt B / B ^ 2) * (|y| ^ 2 * ‖ytW y‖)) (B * x)) τ
  rw [e1, Measure.integral_comp_mul_left
    (fun y : ℝ => (Real.sqrt B / B ^ 2) * (|y| ^ 2 * ‖ytW y‖)) B,
    integral_const_mul, abs_inv, abs_of_pos hB, smul_eq_mul]
  unfold ytMom
  have : (Real.sqrt B)⁻¹ = B⁻¹ * Real.sqrt B := by
    field_simp
    exact (Real.sq_sqrt hB.le).symm
  rw [this]
  ring

end GwExponent.Algebra
