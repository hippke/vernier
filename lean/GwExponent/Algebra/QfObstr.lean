-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NegInj

/-!
# Obstruction: every function on the cube is a function of one linear form (package `QfObstr`)

Source: `SIGNTIL.md` (obstruction: for generic coefficients `x ↦ ⟨v, x⟩` is injective on the cube,
so "a function of one form" can be any function of `x`). Here `v l = 3^l` and the cube is `Fin n → Bool` read through `sgn`.

Proof plan: let `F x = ∑ l, 3^l * sgn (x l)`; `hinj := neg_pow3_inj n`. Take `v := fun l => (3 : ℝ) ^ (l : ℕ)` and
`g := f ∘ Function.invFun F` (the cube is `Nonempty`: `⟨fun _ => true⟩`, or `inferInstance`).
Then `g (F x) = f (Function.invFun F (F x)) = f x` by `Function.leftInverse_invFun hinj x`. About 15 lines.
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

/-- There is one linear form `v` such that every function on the cube factors through `x ↦ ⟨v, sgn x⟩`. -/
theorem qf_obstruction (n : ℕ) :
    ∃ v : Fin n → ℝ, ∀ f : (Fin n → Bool) → ℝ, ∃ g : ℝ → ℝ,
      ∀ x : Fin n → Bool, f x = g (∑ l : Fin n, v l * sgn (x l)) := by
  classical
  have : Nonempty (Fin n → Bool) := ⟨fun _ => true⟩
  refine ⟨fun l => (3 : ℝ) ^ (l : ℕ), fun f => ⟨f ∘ Function.invFun
    (fun x : Fin n → Bool => ∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * sgn (x l)), fun x => ?_⟩⟩
  -- `invFun` recovers `x` from its image under the injective map `F`
  have h := Function.leftInverse_invFun (neg_pow3_inj n) x
  exact congrArg f h.symm

end GwExponent.Algebra
