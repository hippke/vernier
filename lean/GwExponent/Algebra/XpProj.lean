-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: coordinates of a standard Gaussian along an orthonormal family (package `XpProj`)

Source: `TREESHARED.md` Lemma TIL proof ("the y_q = P_(V_q) X are independent N(P_(V_q) mu, I_(R_q))").

* `xp_map_coords`: for orthonormal `u : K → Sp d`, the law of `(⟪u k, Z⟫)ₖ` under `Z ∼ γ d` is `N(0, I_K)`.
  Plan: (a) on `EuclideanSpace ℝ K`: `(γ d).map (fun x => WithLp.toLp 2 (xpCoords u x)) = stdGaussian _` by
  `Measure.ext_of_charFun`, copying `GwExponent.GaussDet.map_proj_stdGaussian` (Stability/GaussDet.lean):
  `charFun_apply`, `integral_map`, `⟪toLp (coords x), t⟫ = ⟪x, ∑ₖ tₖ • u k⟫`, `charFun_stdGaussian` on both sides,
  and `‖∑ₖ tₖ • u k‖² = ‖t‖²` by orthonormality (`Orthonormal.inner_left_fintype`/`hu.inner_sum`, or expand with
  `inner_sum`, `sum_inner`, `orthonormal_iff_ite`). (b) `ProbabilityTheory.map_pi_eq_stdGaussian`:
  `(xpStdPi K).map (toLp 2) = stdGaussian (EuclideanSpace ℝ K)`. (c) apply `Measure.map (WithLp.ofLp)` to both
  (`Measure.map_map`, `WithLp.ofLp_toLp`, measurability: `PiLp.continuous_ofLp`/`measurable` by `fun_prop`).
  Needs `[DecidableEq K]`? (not in the statement: use `classical` in the proof).
* `xp_integral_coords_shift`: `∫ G(coords u (x + s)) dγ = ∫ G(y + coords u s) dN(0, I)`.
  Plan: `coords u (x + s) = coords u x + coords u s` (`inner_add_right`, `funext`), then `← integral_map` with
  `xp_map_coords` (`xpCoords u` is continuous: `continuous_pi`, `continuous_const.inner continuous_id`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

open GwExponent

/-- The coordinate map into `EuclideanSpace ℝ K`. -/
private noncomputable def coordsL2 {d : ℕ} {K : Type*} [Fintype K] (u : K → Sp d) :
    Sp d → EuclideanSpace ℝ K :=
  fun x => WithLp.toLp 2 (xpCoords u x)

private lemma continuous_coordsL2 {d : ℕ} {K : Type*} [Fintype K] (u : K → Sp d) :
    Continuous (coordsL2 u) := by
  unfold coordsL2 xpCoords
  fun_prop

/-- Step (a): the coordinates, as a vector of `EuclideanSpace ℝ K`, are standard Gaussian. -/
private lemma map_coordsL2 {d : ℕ} {K : Type*} [Fintype K] (u : K → Sp d)
    (hu : Orthonormal ℝ u) :
    (γ d).map (coordsL2 u) = stdGaussian (EuclideanSpace ℝ K) := by
  classical
  apply Measure.ext_of_charFun
  funext t
  set w : Sp d := ∑ k, t k • u k with hw
  have key : ∀ x : Sp d, inner ℝ (coordsL2 u x) t = inner ℝ x w := by
    intro x
    simp only [coordsL2, xpCoords, PiLp.inner_apply, hw, inner_sum, RCLike.inner_apply,
      conj_trivial, inner_smul_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hL : charFun ((γ d).map (coordsL2 u)) t = charFun (γ d) w := by
    rw [charFun_apply, integral_map (continuous_coordsL2 u).aemeasurable, charFun_apply]
    · simp only [key]
    · apply Continuous.aestronglyMeasurable
      fun_prop
  have hw2 : ‖w‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hw]
    simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp hu, EuclideanSpace.real_norm_sq_eq]
    simp [sq, mul_comm]
  rw [hL, charFun_stdGaussian, charFun_stdGaussian]
  congr 3
  exact_mod_cast hw2

theorem xp_map_coords {d : ℕ} {K : Type*} [Fintype K] (u : K → Sp d) (hu : Orthonormal ℝ u) :
    (γ d).map (xpCoords u) = xpStdPi K := by
  have h1 : xpCoords u = (WithLp.ofLp : EuclideanSpace ℝ K → (K → ℝ)) ∘ coordsL2 u := by
    funext x; simp [coordsL2]
  have h2 : xpStdPi K = (stdGaussian (EuclideanSpace ℝ K)).map WithLp.ofLp := by
    rw [← map_pi_eq_stdGaussian (ι := K), Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      (PiLp.continuous_toLp 2 _).measurable]
    simp [xpStdPi, Function.comp_def]
  rw [h1, h2, ← map_coordsL2 u hu, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
    (continuous_coordsL2 u).measurable]

theorem xp_integral_coords_shift {d : ℕ} {K : Type*} [Fintype K] (u : K → Sp d)
    (hu : Orthonormal ℝ u) (G : (K → ℝ) → ℝ) (hG : Measurable G) (s : Sp d) :
    ∫ x, G (xpCoords u (x + s)) ∂(γ d) = ∫ y, G (y + xpCoords u s) ∂(xpStdPi K) := by
  have hc : Continuous (xpCoords u) := by
    unfold xpCoords
    fun_prop
  have hadd : ∀ x, xpCoords u (x + s) = xpCoords u x + xpCoords u s := by
    intro x
    funext k
    simp [xpCoords, inner_add_right]
  simp_rw [hadd]
  rw [← xp_map_coords u hu, integral_map hc.aemeasurable]
  exact (hG.comp (measurable_id.add_const _)).aestronglyMeasurable

end GwExponent.Algebra
