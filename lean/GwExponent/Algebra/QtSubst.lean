-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtLinBasic

/-!
# Working modulo a linear form: the substitution `qtSubst` on linear forms and terms (part `Qt`)

Source: QTERM.md sect. 1, proof of Lemma E3 (b) ("Substitute x := -(l - c_x x)/c_x").

Plan.
* `qtSubst_X_self`, `qtSubst_X_ne`: `aeval_X`, `if_pos rfl` / `if_neg`.
* `qtSubst_lin`: `qtLin v = ∑ y, C (v y) * X y`; `map_sum`, `map_mul`, `aeval_C` (`algebraMap_eq`), `aeval_X`. The sum becomes
  `∑ y, C (v y) * X y + C (v x) * (- C (u x)⁻¹ * qtLin u)` (split off the `x` summand: `Finset.sum_ite_eq'` or
  `Finset.add_sum_erase`); compare with `qtLin_sub`, `qtLin_smul`: `qtLin (v - (v x / u x) • u) = qtLin v - C (v x / u x) * qtLin u`;
  close with `div_eq_mul_inv`, `map_mul` (`C_mul`), `ring`.
* `qtSubst_self`: `qtSubst_lin` with `v = u`: `u - (u x / u x) • u = u - 1 • u = 0` (`div_self hux`, `one_smul`, `sub_self`), `qtLin_zero`.
* `qtSubst_lin_of_eq_zero`: `qtSubst_lin`, `hvx`, `zero_div`, `zero_smul`, `sub_zero`.
* `qtSubst_prod`: `qtProd`, `map_prod`, `qtSubst_lin`.
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

/-- Pointwise substitution: `qtSubst u x` sends the monomial `C c * X y` to `C c * X y`
for `y ≠ x`, and `C c * X x` to `C c * X x - C c * (C (u x)⁻¹ * qtLin u)`. -/
private lemma qtSubst_mul_X (u v : σ → k) (x y : σ) :
    qtSubst u x (C (v y) * X y)
      = C (v y) * X y - if y = x then C (v x) * (C (u x)⁻¹ * qtLin u) else 0 := by
  by_cases h : y = x
  · subst h
    simp [qtSubst, mul_sub]
  · simp [qtSubst, h]

/-- Substitution on a linear form, before the coefficient `v x` is simplified. -/
private lemma qtSubst_qtLin_eq (u v : σ → k) (x : σ) :
    qtSubst u x (qtLin v) = qtLin v - C (v x) * (C (u x)⁻¹ * qtLin u) := by
  have hsum : qtSubst u x (qtLin v) = ∑ y, qtSubst u x (C (v y) * X y) := by
    unfold qtLin
    exact map_sum _ _ _
  rw [hsum]
  simp only [qtSubst_mul_X, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem qtSubst_lin {u : σ → k} {x : σ} (hux : u x ≠ 0) (v : σ → k) :
    qtSubst u x (qtLin v) = qtLin (v - (v x / u x) • u) := by
  rw [qtSubst_qtLin_eq, qtLin_sub, qtLin_smul, div_eq_mul_inv, C_mul]
  ring

theorem qtSubst_self {u : σ → k} {x : σ} (hux : u x ≠ 0) : qtSubst u x (qtLin u) = 0 := by
  rw [qtSubst_lin hux u, div_self hux, one_smul, sub_self, qtLin_zero]

theorem qtSubst_lin_of_eq_zero {u v : σ → k} {x : σ} (hux : u x ≠ 0) (hvx : v x = 0) :
    qtSubst u x (qtLin v) = qtLin v := by
  rw [qtSubst_lin hux v, hvx, zero_div, zero_smul, sub_zero]

theorem qtSubst_prod {u : σ → k} {x : σ} (hux : u x ≠ 0) {m : ℕ} (w : Fin m → σ → k) :
    qtSubst u x (qtProd w) = qtProd (fun i => w i - (w i x / u x) • u) := by
  unfold qtProd
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => qtSubst_lin hux (w i)

end GwExponent.Algebra
