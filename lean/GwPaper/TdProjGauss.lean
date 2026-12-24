-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdDefs

/-!
# TdProjGauss: coordinates of a standard Gaussian vector along an orthonormal family are standard Gaussian

For an orthonormal family `e : Fin k → ℝ^M` and `P = tdProj e` (`P z = (⟨e_j, z⟩)_j`):
* `td_tdProj_continuous`: `P` is continuous;
* `td_tdProj_add`: `P (z + s) = P z + P s`;
* `td_inner_tdProj`: `⟪P z, t⟫ = ⟪z, Σ_j t_j e_j⟫` (`P* t = Σ_j t_j e_j`);
* `td_norm_comb`: `‖Σ_j t_j e_j‖² = ‖t‖²` (orthonormality);
* `td_proj_stdGaussian`: `(stdGaussian ℝ^M).map P = stdGaussian ℝ^k`.

Proof plan.
* `td_tdProj_continuous`: `unfold tdProj`; `(PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
  continuous_const.inner continuous_id)` (or `fun_prop`; `WithLp.toLp` is continuous linear: `PiLp.continuous_toLp`).
* `td_tdProj_add`: `unfold tdProj`; `ext j`; `simp [inner_add_right]` (`PiLp.add_apply`, `WithLp.toLp`/`ofLp` simp lemmas).
* `td_inner_tdProj`: `PiLp.inner_apply` (`⟪x, y⟫ = Σ_j ⟪x j, y j⟫`), on `ℝ`: `real_inner_eq_re_inner`/`inner` on `ℝ` is
  `y * x` (`real_inner_comm`, `RCLike.inner_apply`, `conj_trivial`); right side: `inner_sum`, `real_inner_smul_right`,
  `real_inner_comm`; `Finset.sum_congr rfl` and `ring`.
* `td_norm_comb`: `← real_inner_self_eq_norm_sq` on both sides; left: `he.inner_sum (fun j => t j) (fun j => t j) univ`
  (`Orthonormal.inner_sum`: `⟪Σ l₁ i • v i, Σ l₂ i • v i⟫ = Σ conj (l₁ i) * l₂ i`), `conj_trivial`; right:
  `EuclideanSpace.real_norm_sq_eq` / `PiLp.inner_apply`, `sq`.
* `td_proj_stdGaussian` (checked in a scratch file up to the last cast):
  `have hc := td_tdProj_continuous e`; `apply Measure.ext_of_charFun` (the map is a probability measure by the
  instance for `Measure.map`); `funext t`; `rw [charFun_apply, integral_map hc.aemeasurable (by fun_prop)]`;
  `simp_rw [td_inner_tdProj]`; `rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian]`; the goal is
  `cexp (-↑‖Σ t_j e_j‖ ^ 2 / 2) = cexp (-↑‖t‖ ^ 2 / 2)`: `← Complex.ofReal_pow` on both sides, then `td_norm_comb e he t`.
  Scratch hints for the helpers: `td_inner_tdProj`: `simp only [tdProj, PiLp.inner_apply, inner_sum]`, then per `j`
  `simp [mul_comm]` leaves `t j * Σ_x z x * e j x = Σ_x z x * (t j * e j x)`: `Finset.mul_sum` and `ring`.
  `td_norm_comb`: `rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, he.inner_sum]`, `simp` leaves
  `Σ_x t x * t x = ‖t‖ ^ 2`: `EuclideanSpace.real_norm_sq_eq`, `sq`. `td_tdProj_continuous`: `unfold tdProj; fun_prop`.
-/

open MeasureTheory Real Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_tdProj_continuous {M k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin M)) :
    Continuous (tdProj e) := by
  unfold tdProj; fun_prop

theorem td_tdProj_add {M k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin M)) (z s : EuclideanSpace ℝ (Fin M)) :
    tdProj e (z + s) = tdProj e z + tdProj e s := by
  unfold tdProj; ext j; simp [inner_add_right]

theorem td_inner_tdProj {M k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin M)) (z : EuclideanSpace ℝ (Fin M))
    (t : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (tdProj e z) t = inner ℝ z (∑ j, t j • e j) := by
  simp only [tdProj, PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem td_norm_comb {M k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin M)) (he : Orthonormal ℝ e)
    (t : EuclideanSpace ℝ (Fin k)) :
    ‖∑ j, t j • e j‖ ^ 2 = ‖t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, he.inner_sum]
  simp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sq]

theorem td_proj_stdGaussian {M k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin M)) (he : Orthonormal ℝ e) :
    (stdGaussian (EuclideanSpace ℝ (Fin M))).map (tdProj e) = stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  have hc := td_tdProj_continuous e
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map hc.aemeasurable (by fun_prop)]
  simp_rw [td_inner_tdProj]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, td_norm_comb e he t]

end GwPaper.Ct
