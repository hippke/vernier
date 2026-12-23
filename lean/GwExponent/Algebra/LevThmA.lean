-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevCore
import GwExponent.Algebra.LevExpand
import GwExponent.Algebra.LevNullT

/-!
# Thm A: shared sums of products reduce to a level-set property of the A-side span

Source: LEVELSET.md sect. 2, Thm A.

Statement (`thmA`). `A`, `B` disjoint; `v : Fin R → _` null-orthonormal in `L²₀(A)` (a basis of `V`);
`W` a submodule of `L²₀(B)` with frame bound `Γ` (`SubFrame μ W Γ`); `T = ∑_{k < M} a_k b_k` with
`a_k ∈ span v`, `b_k ∈ W` (any `M`, any sharing, any coefficients). If `σ_T > 0`, `c > 0` and `T` is
`(c, K)`-spread, then `Γ > 0` and every label set `E` with `P(E) ≤ 1/(4K)` has
  `E_θ[1_{E^c} ‖α_V(θ)‖²] ≥ c² / (4Γ)`.

Plan.
1. `lev_expand`: `w'_r ∈ W` with `T = ∑_r v_r w'_r` pointwise (`funext` to rewrite `T`).
2. `w'_r ∈ L²₀(B)` from `hWB`. `lev_T_shift`: `u_T = ∑_r u_{v_r} u_{w'_r}`; `lev_T_nullVar`: `σ_T² = ∑_r E₀ w'_r²`.
3. `X := alphaSq μ v`, `Y θ := ∑_r u_{w'_r}(θ)²`, `σ := √(nullVar T)`. Cauchy-Schwarz
   (`Finset.sum_mul_sq_le_sq_mul_sq`, then `Real.sqrt_le_sqrt`, `Real.sqrt_sq_eq_abs`): `|u_T| ≤ √X √Y`.
4. `E Y = ∑_r E u_{w'_r}² ≤ ∑_r Γ E₀ w'_r² = Γ σ²` (`lev_eθ_sum`, `SubFrame` per `r`, `Finset.mul_sum`,
   `Real.sq_sqrt`).
5. `IsSpread` is `c σ ≤ gap = E u_T` and `E u_T² ≤ K gap²` (`gap = eθ (shift μ T)` by `rfl`);
   apply `core_thmA`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem thmA (μ : Θ → ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B) {R : ℕ}
    (v : Fin R → (ι → Bool) → ℝ) (hvA : ∀ r, InL20 A (v r)) (hv : NullOrthonormal v)
    (W : Submodule ℝ ((ι → Bool) → ℝ)) (hWB : ∀ w ∈ W, InL20 B w) {Γ : ℝ} (hΓ : SubFrame μ W Γ)
    {M : ℕ} (a b : Fin M → (ι → Bool) → ℝ) (ha : ∀ k, a k ∈ Submodule.span ℝ (Set.range v))
    (hb : ∀ k, b k ∈ W) {c K : ℝ} (hc : 0 < c) (hσ : 0 < nullVar (fun x => ∑ k, a k x * b k x))
    (hsp : IsSpread μ (fun x => ∑ k, a k x * b k x) c K) :
    0 < Γ ∧ ∀ E : Finset Θ, lmass E ≤ 1 / (4 * K) → c ^ 2 / (4 * Γ) ≤ offE E (alphaSq μ v) := by
  -- Step 1: expand `T` as `∑_r v_r w'_r` with `w'_r ∈ W`.
  obtain ⟨w', hw'W, hT⟩ := lev_expand v W a b ha hb
  have hTfun : (fun x => ∑ k, a k x * b k x) = fun x => ∑ r, v r x * w' r x := funext hT
  have hσ' : 0 < nullVar (fun x => ∑ r, v r x * w' r x) := hTfun ▸ hσ
  have hsp' : IsSpread μ (fun x => ∑ r, v r x * w' r x) c K := hTfun ▸ hsp
  have hw'B : ∀ r, InL20 B (w' r) := fun r => hWB _ (hw'W r)
  -- Step 2: null variance of `T` is `∑_r E₀ w'_r²`.
  have hvar : nullVar (fun x => ∑ r, v r x * w' r x) = ∑ r, mlExt (fun x => w' r x ^ 2) 0 :=
    lev_T_nullVar hAB hvA hv hw'B
  have hS0 : 0 ≤ nullVar (fun x => ∑ r, v r x * w' r x) := hσ'.le
  have hσpos : 0 < Real.sqrt (nullVar (fun x => ∑ r, v r x * w' r x)) := Real.sqrt_pos.mpr hσ'
  -- Step 3: Cauchy-Schwarz, `|u_T| ≤ √X √Y` with `X = ‖α_V‖²`, `Y = ∑_r u_{w'_r}²`.
  have hX : ∀ θ, 0 ≤ alphaSq μ v θ := fun θ => Finset.sum_nonneg fun r _ => sq_nonneg _
  have hY : ∀ θ, 0 ≤ ∑ r, shift μ (w' r) θ ^ 2 := fun θ => Finset.sum_nonneg fun r _ => sq_nonneg _
  have huXY : ∀ θ, |shift μ (fun x => ∑ r, v r x * w' r x) θ|
      ≤ Real.sqrt (alphaSq μ v θ) * Real.sqrt (∑ r, shift μ (w' r) θ ^ 2) := by
    intro θ
    rw [lev_T_shift μ hAB hvA hw'B θ, ← Real.sqrt_mul (hX θ), ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun r => shift μ (v r) θ) (fun r => shift μ (w' r) θ)
  -- Step 4: `E_θ Y ≤ Γ E₀ T²` by the frame bound on each `w'_r`.
  have hYΓ : eθ (fun θ => ∑ r, shift μ (w' r) θ ^ 2)
      ≤ Γ * Real.sqrt (nullVar (fun x => ∑ r, v r x * w' r x)) ^ 2 := by
    rw [Real.sq_sqrt hS0, hvar, Finset.mul_sum]
    rw [show eθ (fun θ => ∑ r, shift μ (w' r) θ ^ 2)
        = ∑ r, eθ (fun θ => shift μ (w' r) θ ^ 2) from
          lev_eθ_sum (univ : Finset (Fin R)) (fun r θ => shift μ (w' r) θ ^ 2)]
    exact Finset.sum_le_sum fun r _ => hΓ (w' r) (hw'W r)
  -- Step 5: apply the abstract core.
  have h1 : c * Real.sqrt (nullVar (fun x => ∑ r, v r x * w' r x))
      ≤ eθ (shift μ (fun x => ∑ r, v r x * w' r x)) := hsp'.1
  have h2 : eθ (fun θ => shift μ (fun x => ∑ r, v r x * w' r x) θ ^ 2)
      ≤ K * eθ (shift μ (fun x => ∑ r, v r x * w' r x)) ^ 2 := hsp'.2
  exact core_thmA (u := shift μ (fun x => ∑ r, v r x * w' r x)) (X := alphaSq μ v)
    (Y := fun θ => ∑ r, shift μ (w' r) θ ^ 2) hX hY huXY hYΓ hc hσpos h1 h2

end GwExponent.Algebra
