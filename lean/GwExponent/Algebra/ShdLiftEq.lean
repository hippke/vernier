-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdDefs

/-!
# lift identities (degree-k lifts as linear lifts over words; real lifts; products as degree-2 lifts)

Statements.
* `wliftM_wordMean`: `wliftM B (μ θ) = rliftM B (wordMean μ k θ)` (a degree-k lift is the linear lift over words).
* `cmat_linLift`: `cmat (linLift A y) = rliftM (linCoef A) y`.
* `cmat_cb`: `cmat (cbM1 a b y * cbM2 c e y) = wliftM (cbCoef a b c e) y` (SHARED.md Thm CB:
  `P(mu) = E_1(mu) E_2(mu) = ∑_{l ∈ X_1, l' ∈ X_2} mu_l mu_l' A^1_l A^2_l'`).

Proof plan (about 120 lines).
* `wliftM_wordMean`: `rfl` after unfolding `wliftM`, `rliftM`, `wordMean`.
* `cmat_linLift`: `cmat` is additive and real-homogeneous: `Matrix.map_sum`-style
  (`ext i j; simp [cmat, linLift, rliftM, Matrix.sum_apply, Complex.ofReal_sum]`).
* `cmat_cb`: left side: `Finset.sum_mul_sum`, `smul_mul_smul_comm`, `cmat` of a sum (`ext`, `Matrix.sum_apply`,
  `Complex.ofReal_sum`, `Complex.ofReal_mul`). Right side: reindex words `Fin 2 → X` by `X × X` with
  `Equiv.sum_comp (piFinTwoEquiv fun _ => X).symm` (`∏ t : Fin 2, y (w t) = y (w 0) * y (w 1)` by `Fin.prod_univ_two`),
  then `Fintype.sum_prod_type` and `Fintype.sum_sum_type` twice: only `(inl l, inr l')` survives (`cbCoef` is `0`
  on the other three cases; `smul_zero`).
-/

open Finset Matrix

namespace GwExponent.Algebra

/-- `cmat` commutes with finite sums. -/
private theorem cmat_sum_lift {m n ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℝ) :
    cmat (∑ i ∈ s, f i) = ∑ i ∈ s, cmat (f i) := by
  ext i j
  simp [cmat, Matrix.sum_apply, Complex.ofReal_sum]

/-- `cmat` commutes with real scalar multiplication. -/
private theorem cmat_smul_lift {m n : Type*} (r : ℝ) (X : Matrix m n ℝ) :
    cmat (r • X) = (r : ℂ) • cmat X := by
  ext i j
  simp [cmat]

variable {κ : Type*} [Fintype κ] {Θ : Type*} [Fintype Θ]

theorem wliftM_wordMean {r c : Type*} {k : ℕ} (B : (Fin k → κ) → Matrix r c ℂ) (μ : Θ → κ → ℝ) (θ : Θ) :
    wliftM B (μ θ) = rliftM B (wordMean μ k θ) := by
  unfold wliftM rliftM wordMean
  rfl

theorem cmat_linLift {n : Type*} (A : κ → Matrix n n ℝ) (y : κ → ℝ) :
    cmat (linLift A y) = rliftM (linCoef A) y := by
  unfold linLift rliftM linCoef
  rw [cmat_sum_lift]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [cmat_smul_lift]

theorem cmat_cb {κ₁ κ₂ m R : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype R] (a : κ₁ → m → ℝ) (b : κ₁ → R → ℝ)
    (c : κ₂ → R → ℝ) (e : κ₂ → m → ℝ) (y : κ₁ ⊕ κ₂ → ℝ) :
    cmat (cbM1 a b y * cbM2 c e y) = wliftM (cbCoef a b c e) y := by
  have hL : cmat (cbM1 a b y * cbM2 c e y) =
      ∑ l : κ₁, ∑ l' : κ₂, (((y (Sum.inl l) * y (Sum.inr l') : ℝ)) : ℂ) •
        cmat (vecMulVec (a l) (b l) * vecMulVec (c l') (e l')) := by
    unfold cbM1 cbM2
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, cmat_sum_lift,
      cmat_smul_lift, Complex.ofReal_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
    rw [mul_comm]
  rw [hL]
  unfold wliftM
  rw [← Equiv.sum_comp (piFinTwoEquiv fun _ => κ₁ ⊕ κ₂).symm]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_sum_type]
  simp [cbCoef, Fin.prod_univ_two, piFinTwoEquiv]

end GwExponent.Algebra
