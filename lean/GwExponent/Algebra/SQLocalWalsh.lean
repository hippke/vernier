-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs
import GwExponent.Algebra.Walsh

/-!
# Unary queries: local Walsh expansion (package `SQLocalWalsh`)

Source: SQ.md sect. 2.2, proof of Corollary 2.1: "ψ_l = c_l + a_{l,1} s_1 + a_{l,2} s_2 + b_l s_1 s_2, so
Δ = <a, μ> + ∑_l b_l μ_{l,1} μ_{l,2} and sd² = ‖a‖² + ‖b‖²" (unscaled: `uShiftSum`, `uSdSum`).

Statements.
* `mlExt_two_sub`: for `ψ : (Fin 2 → Bool) → ℝ`, `F(y) - F(0) = ψ̂{0} y₀ + ψ̂{1} y₁ + ψ̂{0,1} y₀ y₁`.
* `nullVar_two`: `nullVar ψ = ψ̂{0}² + ψ̂{1}² + ψ̂{0,1}²`.
* `uShiftSum_eq`: `uShiftSum μ₀ φ = ∑_i aCoef φ i · μ₀ i + ∑_l bCoef φ l · (μ₀(l,0) μ₀(l,1))`.
* `uSdSum_eq`: `uSdSum φ = ∑_i aCoef φ i² + ∑_l bCoef φ l²`.

Proof plan.
* The four subsets of `Fin 2`: `(univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ}` by `decide`; then
  `Finset.sum_insert` (membership by `decide`) or `simp [Finset.sum_insert]`.
* `mlExt_two_sub`: `mlExt_eq_walsh` (Walsh.lean) at `y` and at `0`; the `∅` terms cancel, the others have
  `∏ i ∈ S, 0 = 0` (`Finset.prod_eq_zero`); `Fin.prod_univ_two` for `univ`.
* `nullVar_two`: `nullVar_eq_sum_walsh`; the filter `S.Nonempty` over the four sets is `{{0}, {1}, univ}` (`decide`).
* `uShiftSum_eq`: unfold, `mlExt_two_sub` per `l` (note `(0 : L × Fin 2 → ℝ)` restricted is `0`: `rfl`/`funext`),
  `Finset.sum_add_distrib`, and `∑_{i : L × Fin 2} = ∑_l ∑_{b : Fin 2}` (`Fintype.sum_prod_type`, `Fin.sum_univ_two`).
* `uSdSum_eq`: `nullVar_two` per `l`, same regrouping.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem mlExt_two_sub (ψ : (Fin 2 → Bool) → ℝ) (y : Fin 2 → ℝ) :
    mlExt ψ y - mlExt ψ 0 = walsh ψ {0} * y 0 + walsh ψ {1} * y 1 + walsh ψ univ * (y 0 * y 1) := by
  have hS : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ} := by decide
  rw [mlExt_eq_walsh, mlExt_eq_walsh, hS]
  simp [Finset.sum_insert, Fin.prod_univ_two]
  ring

theorem nullVar_two (ψ : (Fin 2 → Bool) → ℝ) :
    nullVar ψ = walsh ψ {0} ^ 2 + walsh ψ {1} ^ 2 + walsh ψ univ ^ 2 := by
  have hF : (univ : Finset (Finset (Fin 2))).filter (fun S => S.Nonempty) = {{0}, {1}, univ} := by
    decide
  rw [nullVar_eq_sum_walsh, hF]
  simp [Finset.sum_insert]
  ring

variable {L : Type*} [Fintype L]

theorem uShiftSum_eq (μ0 : L × Fin 2 → ℝ) (φ : L → (Fin 2 → Bool) → ℝ) :
    uShiftSum μ0 φ = ∑ i, aCoef φ i * μ0 i + ∑ l, bCoef φ l * (μ0 (l, 0) * μ0 (l, 1)) := by
  unfold uShiftSum
  simp only [mlExt_two_sub, aCoef, bCoef]
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Fin.sum_univ_two]

theorem uSdSum_eq (φ : L → (Fin 2 → Bool) → ℝ) :
    uSdSum φ = ∑ i, aCoef φ i ^ 2 + ∑ l, bCoef φ l ^ 2 := by
  unfold uSdSum
  simp only [nullVar_two, aCoef, bCoef]
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Fin.sum_univ_two]

end GwExponent.Algebra
