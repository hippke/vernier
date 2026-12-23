-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.NegInj

/-!
# Part `Neg`, package 8: Prop C1, every Boolean function is a threshold of a polynomial in ONE linear form

Source: `FORMULA.md` sect. 4, Prop C1. For every `g : {±1}^n → {0,1}` there are `c` (here `c_l = 3^l`) and a univariate
polynomial `H` with `H(⟨c, x⟩) = g(x) - 1/2` on the cube; hence `1[H(⟨c,x⟩) ≥ 0] = g(x)`.
(The notes' second half, "the Kalorkoti measure t_Y(F) ≤ 1", needs a Kalorkoti/transcendence-degree definition that does not exist in the
project; DROPPED.)

Plan.
* `neg_interp`: `classical`; `H := Lagrange.interpolate Finset.univ φ v`; for each `a`,
  `Lagrange.eval_interpolate_at_node v (hφ.injOn) (Finset.mem_univ a)` (signature: `(r) (hvs : Set.InjOn v s) (hi : i ∈ s)`;
  check the argument order in `Mathlib/LinearAlgebra/Lagrange.lean` line 318: the linear map is applied to `r = v`).
* `neg_threshold_rep`: `c l := 3 ^ (l : ℕ)`; `neg_interp` with `φ x := ∑ l, c l * sgn (x l)`, injective by `neg_pow3_inj n`,
  and `v x := if g x then 1/2 else -1/2`.
* `neg_threshold_sign`: from `neg_threshold_rep`; `cases g x <;> simp <;> norm_num`.
-/

open GwExponent.Streaming Polynomial

namespace GwExponent.Algebra

/-- Lagrange interpolation at injective nodes: for distinct nodes `φ a` there is a polynomial
`H = interpolate univ φ v` with `H.eval (φ a) = v a` for every `a`. -/
theorem neg_interp {α : Type*} [Fintype α] [DecidableEq α] (φ : α → ℝ) (hφ : Function.Injective φ) (v : α → ℝ) :
    ∃ H : Polynomial ℝ, ∀ a, H.eval (φ a) = v a := by
  classical
  refine ⟨Lagrange.interpolate Finset.univ φ v, fun a => ?_⟩
  exact Lagrange.eval_interpolate_at_node v (hφ.injOn) (Finset.mem_univ a)

/-- Prop C1, values form: every Boolean function `g` on `n` bits is represented by a polynomial
`H` that takes the value `±1/2` on the points `∑ 3^l sgn (x l)`, which are pairwise distinct by `neg_pow3_inj`. -/
theorem neg_threshold_rep (n : ℕ) (g : (Fin n → Bool) → Bool) :
    ∃ H : Polynomial ℝ, ∀ x : Fin n → Bool,
      H.eval (∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * sgn (x l)) = if g x then 1 / 2 else -1 / 2 := by
  obtain ⟨H, hH⟩ := neg_interp (fun x : Fin n → Bool => ∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * sgn (x l))
    (neg_pow3_inj n) (fun x => if g x then 1 / 2 else -1 / 2)
  exact ⟨H, hH⟩

/-- Prop C1, sign form: the sign of `H` at the point of `x` equals `g x`. -/
theorem neg_threshold_sign (n : ℕ) (g : (Fin n → Bool) → Bool) :
    ∃ H : Polynomial ℝ, ∀ x : Fin n → Bool,
      (0 ≤ H.eval (∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * sgn (x l)) ↔ g x = true) := by
  obtain ⟨H, hH⟩ := neg_threshold_rep n g
  refine ⟨H, fun x => ?_⟩
  rw [hH x]
  by_cases hg : g x = true
  · simp [hg]
  · simp only [hg]
    norm_num

end GwExponent.Algebra
