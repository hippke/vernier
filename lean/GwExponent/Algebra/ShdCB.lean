-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdThmD
import GwExponent.Algebra.SpkDeff
import GwExponent.Algebra.ShdMoment

/-!
# Cauchy-Binet corollaries

Statements.
* `cb_diag_eq`, `linDetFn_diag`: `det(U D_x Vᵀ)` (inner dimension `|κ|`, fully shared data) is the rank-one-letter
  determinant with `u_l, v_l` the columns of `U, V` and `M0 = 0`; so Cor D1 (`thmD_homog_r1`) applies to it.
* `cb_pointwise`: for the composition `det(M1(x) M2(x))` with rank-one letters on disjoint classes `κ₁, κ₂`:
  `|u(θ)| ≤ ‖P(μ_θ)‖^j`, `P(μ) = E_1(μ) E_2(μ)` the degree-2 lift `wliftM (cbCoef …)`.
* `cb_deff_le`: `d_eff,2 ≤ j`.
* `cb_mass8` (Thm CB, any inner dimension `R`): with `FrameBound μ 8 K`, `sd_0² = nullVar > 0`, `κ_2 = σ_2^j / sd_0`:
  `Pr_θ[|u| > τ sd_0] ≤ K d_eff,2 (κ_2/τ)^{8/j}` (the notes' form; uses `wlift_tail8`, `k = 2`).

The bound is independent of `R`, with `d_eff,2 ≤ j`; constant `K` in place of the notes' `C_0 h^16 / N`.
The notes' Thm CB also allows row- or column-coloured factors (multilinear minors); only rank-one letters are formalised.

Proof plan (about 120 lines).
* `cb_diag_eq`: `ext i k`; `linLift`, `r1Mat`, `vecMulVec_apply`, `Matrix.mul_apply`, `diagonal_apply`,
  `Finset.sum_apply`, `Matrix.smul_apply`; `Finset.sum_comm`, `Finset.sum_ite_eq`, `ring`.
  `linDetFn_diag`: `funext`, `linDetFn`, `zero_add`, `cb_diag_eq`.
* `cb_pointwise`: `shift_cbdet hj`, `abs_det_le_specNorm_pow`, `cmat_cb`.
* `cb_deff_le`: `deff_le_card` and `min_self`, `Fintype.card_fin`.
* `cb_mass8`: as `thmD_homog`: `x := τ √nullVar`, `shd_rpow_threshold` gives `s` with `(s√σ²)^j = x`; inclusion
  `x < |u θ| → s √σ² ≤ ‖P(μ_θ)‖` from `cb_pointwise` and `pow_le_pow_left₀` (contrapositive);
  `shd_labelFrac_mono`; `wlift_tail8 μ 2 hK (by simpa using hF) (cbCoef …) hσ hs` (`4 * 2 = 8`); rewrite with
  `shd_rpow_threshold8`.
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {Θ : Type*} [Fintype Θ]

/-- `∑_l y_l u_l v_lᵀ` with `u_l, v_l` the columns of `Um, Vm`, written as `Um D_y Vmᵀ`. -/
theorem cb_diag_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ} (Um Vm : Matrix (Fin d) κ ℝ) (y : κ → ℝ) :
    linLift (r1Mat (fun l i => Um i l) (fun l i => Vm i l)) y = Um * diagonal y * Vmᵀ := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, linLift, r1Mat, vecMulVec_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The rank-one determinant of the diagonal family `U D_x Vᵀ` (inner dimension `κ`). -/
theorem linDetFn_diag {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ} (Um Vm : Matrix (Fin d) κ ℝ) :
    linDetFn 0 (r1Mat (fun l i => Um i l) (fun l i => Vm i l)) =
      fun x => (Um * diagonal (fun l => sgn (x l)) * Vmᵀ).det := by
  funext x
  unfold linDetFn
  rw [zero_add, cb_diag_eq]

variable {κ₁ κ₂ R : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂] [Fintype R]

theorem cb_pointwise {j : ℕ} (hj : 1 ≤ j) (a : κ₁ → Fin j → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ)
    (e : κ₂ → Fin j → ℝ) (μ : Θ → κ₁ ⊕ κ₂ → ℝ) (θ : Θ) :
    |shift μ (cbDetFn a b c e) θ| ≤ specNorm (wliftM (cbCoef a b c e) (μ θ)) ^ j := by
  rw [shift_cbdet hj]
  have h := abs_det_le_specNorm_pow (cbM1 a b (μ θ) * cbM2 c e (μ θ))
  rw [cmat_cb] at h
  exact h

omit [DecidableEq κ₁] [DecidableEq κ₂] in
theorem cb_deff_le {j : ℕ} (a : κ₁ → Fin j → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ) (e : κ₂ → Fin j → ℝ)
    (hσ : 0 < sigmaSq (cbCoef a b c e)) : deff (cbCoef a b c e) ≤ j := by
  have h := deff_le_card (cbCoef a b c e) hσ
  rw [min_self, Fintype.card_fin] at h
  exact h

theorem cb_mass8 (μ : Θ → κ₁ ⊕ κ₂ → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K) {j : ℕ} (hj : 1 ≤ j)
    (a : κ₁ → Fin j → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ) (e : κ₂ → Fin j → ℝ)
    (hσ : 0 < sigmaSq (cbCoef a b c e)) {τ : ℝ} (hτ : 0 < τ) (hv : 0 < nullVar (cbDetFn a b c e)) :
    labelFrac (fun θ => τ * Real.sqrt (nullVar (cbDetFn a b c e)) < |shift μ (cbDetFn a b c e) θ|) ≤
      K * deff (cbCoef a b c e) *
        (Real.sqrt (sigmaSq (cbCoef a b c e)) ^ j / (τ * Real.sqrt (nullVar (cbDetFn a b c e)))) ^
          ((8 : ℝ) / j) := by
  have hx : 0 < τ * Real.sqrt (nullVar (cbDetFn a b c e)) := mul_pos hτ (Real.sqrt_pos.mpr hv)
  have hσ' : 0 < Real.sqrt (sigmaSq (cbCoef a b c e)) := Real.sqrt_pos.mpr hσ
  obtain ⟨hs, -, -⟩ := shd_rpow_threshold hσ' hx hj 0
  -- the threshold `s σ'` with `(s σ')^j = x`: a large deviation of `u` forces a large `‖P(μ_θ)‖`
  have hpt : ∀ θ, τ * Real.sqrt (nullVar (cbDetFn a b c e)) < |shift μ (cbDetFn a b c e) θ| →
      (τ * Real.sqrt (nullVar (cbDetFn a b c e))) ^ ((1 : ℝ) / j) / Real.sqrt (sigmaSq (cbCoef a b c e)) *
          Real.sqrt (sigmaSq (cbCoef a b c e)) ≤
        specNorm (wliftM (cbCoef a b c e) (μ θ)) := by
    intro θ hθ
    by_contra hcon
    push Not at hcon
    have hP := cb_pointwise hj a b c e μ θ
    have hpow : specNorm (wliftM (cbCoef a b c e) (μ θ)) ^ j <
        ((τ * Real.sqrt (nullVar (cbDetFn a b c e))) ^ ((1 : ℝ) / j) / Real.sqrt (sigmaSq (cbCoef a b c e)) *
          Real.sqrt (sigmaSq (cbCoef a b c e))) ^ j :=
      pow_lt_pow_left₀ hcon (specNorm_nonneg _) (by omega)
    rw [div_mul_cancel₀ _ hσ'.ne', one_div, Real.rpow_inv_natCast_pow hx.le (by omega)] at hpow
    linarith
  calc labelFrac (fun θ => τ * Real.sqrt (nullVar (cbDetFn a b c e)) < |shift μ (cbDetFn a b c e) θ|)
      ≤ labelFrac (fun θ => (τ * Real.sqrt (nullVar (cbDetFn a b c e))) ^ ((1 : ℝ) / j) /
            Real.sqrt (sigmaSq (cbCoef a b c e)) * Real.sqrt (sigmaSq (cbCoef a b c e)) ≤
          specNorm (wliftM (cbCoef a b c e) (μ θ))) := shd_labelFrac_mono hpt
    _ ≤ K * deff (cbCoef a b c e) / ((τ * Real.sqrt (nullVar (cbDetFn a b c e))) ^ ((1 : ℝ) / j) /
            Real.sqrt (sigmaSq (cbCoef a b c e))) ^ 8 :=
          wlift_tail8 μ 2 hK (by simpa using hF) (cbCoef a b c e) hσ hs
    _ = _ := shd_rpow_threshold8 hσ' hx hj (K * deff (cbCoef a b c e))

end GwExponent.Algebra
