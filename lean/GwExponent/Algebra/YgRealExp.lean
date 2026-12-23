-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDefs

/-!
# Yg package: real multilinear expansion of `Tm(Uw, …, Uw)` in the real basis `eⱼ, i eⱼ`

Statements:
* `yg_U_expand`: `U w = ∑_{(j, τ)} ygRe τ (w j) • U (ygBasis n τ j)` (`w = ∑ⱼ Re wⱼ eⱼ + Im wⱼ (i eⱼ)`, `U` real-linear).
* `yg_multilin_expand`: `Tm(Uw, …, Uw) = ∑_{r : Fin l → Fin n × Bool} (∏ᵢ ygRe (r i).2 (w (r i).1)) · Tm(U b_{r 1}, …, U b_{r l})`.
Source:, plan item 4 (as `U_apply_eq` in `Footprint/Discrete.lean`). Difficulty: easy-medium.

Proof plan.
* `yg_U_expand`: first `w = ∑ p : Fin n × Bool, ygRe p.2 (w p.1) • ygBasis n p.2 p.1` in `Fin n → ℂ`:
  `funext k`; `Fintype.sum_prod_type`, `Fintype.sum_bool`; `ygRe`, `ygBasis`, `Pi.single_apply`, `Finset.sum_apply`,
  `Complex.real_smul`, `Finset.sum_ite_eq'`; `Complex.re_add_im` (as `U_apply_eq` in Footprint/Discrete.lean,
  `simp [..., Complex.re_add_im]`). Then `conv_lhs => rw [this]` and `map_sum`, `map_smul` (`LinearMap.map_smul`).
* `yg_multilin_expand`: `rw [yg_U_expand U w]`; `Tm.map_sum` (`ContinuousMultilinearMap.map_sum`: `Tm (fun i => ∑ j, g i j)
  = ∑ r, Tm (fun i => g i (r i))` with `g i p = ygRe p.2 (w p.1) • U (ygBasis n p.2 p.1)`); termwise
  `Tm.map_smul_univ` (`Tm (fun i => c i • m i) = (∏ i, c i) • Tm m`), `smul_eq_mul`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- `U w` in the real basis `eⱼ`, `i eⱼ` of `ℂⁿ`. -/
theorem yg_U_expand {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (w : Fin n → ℂ) :
    U w = ∑ p : Fin n × Bool, ygRe p.2 (w p.1) • U (ygBasis n p.2 p.1) := by
  have hw : w = ∑ p : Fin n × Bool, ygRe p.2 (w p.1) • ygBasis n p.2 p.1 := by
    funext k
    simp [Fintype.sum_prod_type, ygRe, ygBasis, Pi.single_apply,
      Finset.sum_apply, Complex.real_smul, Finset.sum_add_distrib, Complex.re_add_im]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul]

/-- The real multilinear expansion of `Tm(Uw, …, Uw)`. -/
theorem yg_multilin_expand {n d l : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (Tm : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ) (w : Fin n → ℂ) :
    Tm (fun _ => U w) = ∑ r : Fin l → Fin n × Bool,
      (∏ i, ygRe (r i).2 (w (r i).1)) * Tm (fun i => U (ygBasis n (r i).2 (r i).1)) := by
  have h : (fun _ : Fin l => U w) = fun _ => ∑ p : Fin n × Bool,
      ygRe p.2 (w p.1) • U (ygBasis n p.2 p.1) := by
    funext _; exact yg_U_expand U w
  rw [h, Tm.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Tm.map_smul_univ, smul_eq_mul]

end GwExponent.Algebra
