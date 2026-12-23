-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeDefs
import GwExponent.Algebra.CircCube

/-!
# The transfer: a lower bound for all detecting circuits is a lower bound for every fixed detector (package `XeTransfer`)

Statements (generic: finite letters `ι`, finite labels `Θ`, means `μ`, constants `c, K`, bound `B`).
* `spreadLB_transfer`: if `f0` is a non-constant `(c, K)`-spread detector and `SpreadLB μ c K B`, then every circuit
  whose cube function is `f0` has more than `B` gates.
* `spreadLB_transfer_poly`: the same for every circuit whose formal polynomial is `p`, where `p` evaluated on the cube is a
  non-constant `(c, K)`-spread detector (polynomial-identity version; `cubeFn_eq_eval`).
* `spreadLB_imp_str`: `SpreadLB → StrSpreadLB` (the structured statement is the special case).
* `spreadLB_mono`: `B' ≤ B → SpreadLB μ c K B → SpreadLB μ c K B'`.
* `not_spreadLB_of_circuit`: a non-constant `(c, K)`-spread circuit of size `≤ B` refutes `SpreadLB μ c K B`.
* `spreadLB_div_iff`: for `K > 0`, `SpreadLB μ c K (X / K) ↔ ∀ C, 0 < nullVar → IsSpread → X < K · size`
  (the form of `ccs_two_sided`/`str_lower_asymp` without the hypothesis `Structured`).

Source: RESPFORM.md sect. 4, Prop B (first bullet); the content is the definitions, the proofs are one line each.

Proof plan.
* `spreadLB_transfer`: `intro C hC; rw [← hC] at hσ hsp; exact hLB C hσ hsp` (or `subst`).
* `spreadLB_transfer_poly`: `intro C hC`; `cubeFn C = fun x => eval (sgn ∘ x) p` (`funext x`, `cubeFn_eq_eval`, `hC`);
  then `spreadLB_transfer`.
* `spreadLB_imp_str`: `fun h C _ _ hσ hsp => h C hσ hsp`.
* `spreadLB_mono`: `fun h C hσ hsp => lt_of_le_of_lt hB (h C hσ hsp)`.
* `not_spreadLB_of_circuit`: `fun h => absurd (h C hσ hsp) (not_lt.2 hB)`.
* `spreadLB_div_iff`: both directions pointwise with `div_lt_iff₀ hK` (`B < s ↔ X < s K`; `mul_comm`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem spreadLB_transfer (μ : Θ → ι → ℝ) {c K B : ℝ} (f0 : (ι → Bool) → ℝ) (hσ : 0 < nullVar f0)
    (hsp : IsSpread μ f0 c K) (hLB : SpreadLB μ c K B) :
    ∀ C : Circuit ι, cubeFn C = f0 → B < (C.size : ℝ) := by
  intro C hC
  subst hC
  exact hLB C hσ hsp

theorem spreadLB_transfer_poly (μ : Θ → ι → ℝ) {c K B : ℝ} (p : MvPolynomial ι ℝ)
    (hσ : 0 < nullVar (fun x : ι → Bool => MvPolynomial.eval (fun i => sgn (x i)) p))
    (hsp : IsSpread μ (fun x : ι → Bool => MvPolynomial.eval (fun i => sgn (x i)) p) c K)
    (hLB : SpreadLB μ c K B) :
    ∀ C : Circuit ι, toPoly C = p → B < (C.size : ℝ) := by
  intro C hC
  refine spreadLB_transfer μ _ hσ hsp hLB C ?_
  funext x
  rw [cubeFn_eq_eval, hC]

theorem spreadLB_imp_str (μ : Θ → ι → ℝ) {c K B : ℝ} (h : SpreadLB μ c K B) : StrSpreadLB μ c K B := by
  intro C _ _ hσ hsp
  exact h C hσ hsp

theorem spreadLB_mono (μ : Θ → ι → ℝ) {c K B B' : ℝ} (hB : B' ≤ B) (h : SpreadLB μ c K B) :
    SpreadLB μ c K B' := by
  intro C hσ hsp
  exact lt_of_le_of_lt hB (h C hσ hsp)

theorem not_spreadLB_of_circuit (μ : Θ → ι → ℝ) {c K B : ℝ} (C : Circuit ι) (hσ : 0 < nullVar (cubeFn C))
    (hsp : IsSpread μ (cubeFn C) c K) (hB : (C.size : ℝ) ≤ B) : ¬ SpreadLB μ c K B := by
  intro h
  exact absurd (h C hσ hsp) (not_lt.2 hB)

theorem spreadLB_div_iff (μ : Θ → ι → ℝ) {c K X : ℝ} (hK : 0 < K) :
    SpreadLB μ c K (X / K) ↔
      ∀ C : Circuit ι, 0 < nullVar (cubeFn C) → IsSpread μ (cubeFn C) c K → X < K * (C.size : ℝ) := by
  constructor
  · intro h C hσ hsp
    have := h C hσ hsp
    rw [div_lt_iff₀ hK] at this
    linarith [mul_comm (C.size : ℝ) K]
  · intro h C hσ hsp
    rw [div_lt_iff₀ hK]
    have := h C hσ hsp
    linarith [mul_comm (C.size : ℝ) K]

end GwExponent.Algebra
