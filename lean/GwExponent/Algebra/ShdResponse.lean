-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdMlEval
import GwExponent.Algebra.ShdR1Affine

/-!
# exact sign-model responses of multilinear determinants (Thm D, hypothesis (Rep) case (S))

Statements.
* `mlExt_linDet`, `shift_linDet`: if `y ↦ det(M0 + ∑ y_l A_l)` is `AffineEach` (the determinant is multilinear in the
  data), then `E_y det = det(M0 + E(y))` and the response is `det(M0 + E(μ_θ)) - det M0` exactly.
* `shift_r1det`: the rank-one-letter instance (no hypothesis).
* `mlExt_cbdet`, `shift_cbdet`: the Cauchy-Binet composition: response `det(E_1(μ_θ) E_2(μ_θ))` (for `j ≥ 1`).

Proof plan (about 80 lines).
* `mlExt_linDet`: `linDetFn` unfolds to `fun x => F (fun l => sgn (x l))` with `F y = det (M0 + linLift A y)`;
  `mlExt_eval_of_affineEach hML`.
* `shift_linDet`: unfold `shift`; `mlExt_linDet` twice; `linLift A 0 = 0` (`linLift`, `Pi.zero_apply`, `zero_smul`,
  `Finset.sum_const_zero`), `add_zero`.
* `shift_r1det`: `shift_linDet` with `affineEach_r1det`.
* `mlExt_cbdet`: unfold `cbDetFn`; `mlExt_eval_of_affineEach (affineEach_cbdet …)`.
* `shift_cbdet`: `cbM1 a b 0 = 0` (sum of zero smuls), `zero_mul`, `Matrix.det_zero` (needs `Nonempty (Fin j)` from
  `1 ≤ j`: `⟨⟨0, hj⟩⟩`), `sub_zero`.
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*} [Fintype Θ]

theorem mlExt_linDet {n : Type*} [Fintype n] [DecidableEq n] (M0 : Matrix n n ℝ) (A : κ → Matrix n n ℝ)
    (hML : AffineEach (fun y => (M0 + linLift A y).det)) (y : κ → ℝ) :
    mlExt (linDetFn M0 A) y = (M0 + linLift A y).det := by
  exact mlExt_eval_of_affineEach hML y

omit [DecidableEq κ] in
/-- `linLift` vanishes at the zero coefficient vector. -/
private lemma linLift_zero {n : Type*} [Fintype n] [DecidableEq n] (A : κ → Matrix n n ℝ) :
    linLift A (0 : κ → ℝ) = 0 := by
  simp [linLift]

theorem shift_linDet {n : Type*} [Fintype n] [DecidableEq n] (M0 : Matrix n n ℝ) (A : κ → Matrix n n ℝ)
    (hML : AffineEach (fun y => (M0 + linLift A y).det)) (μ : Θ → κ → ℝ) (θ : Θ) :
    shift μ (linDetFn M0 A) θ = (M0 + linLift A (μ θ)).det - M0.det := by
  unfold shift
  rw [mlExt_linDet M0 A hML (μ θ), mlExt_linDet M0 A hML 0, linLift_zero, add_zero]

theorem shift_r1det {n : Type*} [Fintype n] [DecidableEq n] (M0 : Matrix n n ℝ) (U V : κ → n → ℝ)
    (μ : Θ → κ → ℝ) (θ : Θ) :
    shift μ (linDetFn M0 (r1Mat U V)) θ = (M0 + linLift (r1Mat U V) (μ θ)).det - M0.det := by
  exact shift_linDet M0 (r1Mat U V) (affineEach_r1det M0 U V) μ θ

theorem mlExt_cbdet {κ₁ κ₂ R : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
    [Fintype R] {j : ℕ} (a : κ₁ → Fin j → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ) (e : κ₂ → Fin j → ℝ)
    (y : κ₁ ⊕ κ₂ → ℝ) :
    mlExt (cbDetFn a b c e) y = (cbM1 a b y * cbM2 c e y).det := by
  exact mlExt_eval_of_affineEach (affineEach_cbdet a b c e) y

theorem shift_cbdet {κ₁ κ₂ R : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
    [Fintype R] {j : ℕ} (hj : 1 ≤ j) (a : κ₁ → Fin j → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ)
    (e : κ₂ → Fin j → ℝ) (μ : Θ → κ₁ ⊕ κ₂ → ℝ) (θ : Θ) :
    shift μ (cbDetFn a b c e) θ = (cbM1 a b (μ θ) * cbM2 c e (μ θ)).det := by
  have hne : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  have h0 : cbM1 a b (0 : κ₁ ⊕ κ₂ → ℝ) * cbM2 c e (0 : κ₁ ⊕ κ₂ → ℝ) = 0 := by
    simp [cbM1]
  unfold shift
  rw [mlExt_cbdet a b c e (μ θ), mlExt_cbdet a b c e 0, h0, Matrix.det_zero, sub_zero]

end GwExponent.Algebra
