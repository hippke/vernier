-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs

/-!
# Cauchy-Schwarz over the transcript values (package `CellDropCS`)

Source: CELL.md Thm 5.1 proof, bullets 4-6 (`Σ_{i,λ} ∏_c ‖φ_c‖₂ ≤ √(|I| N₂) (Σ_{i,λ} E₀[L_B² 1_{R^i} …])^{1/2}`,
and the leaves and atoms partition the space, so the inner sum is `E₀ L_B²`).

`cell_drop_cs`: if every value of `H` lies in the finite set `S`, then for any `L`
  `Σ_{t∈S} (E₀[L² 1[H = t]])^{1/2} ≤ √|S| · (E₀ L²)^{1/2}`.

Proof plan. Cauchy-Schwarz `Σ_{t∈S} √a_t ≤ √|S| √(Σ_{t∈S} a_t)` (square both sides; `inner_mul_le_norm_mul_norm` or
`Finset.sum_mul_sq_le_sq_mul_sq` with `f = 1`, `g = √a`; `Real.sq_sqrt`, `Real.sqrt_le_sqrt`), and
`Σ_{t∈S} E₀[L² 1[H=t]] = E₀[L² Σ_{t∈S} 1[H=t]] = E₀ L²` (`Finset.sum_comm`, `Finset.sum_ite_eq` with `hS x`).
Nonnegativity of each `a_t`: `nullLaw ≥ 0` (`nullLaw_isProb` in PipeTV or `prodLaw` with zero means).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The fair law has nonnegative weights (local copy, the one in `ProdLR` is private). -/
private lemma cds_nullLaw_nonneg (x : ι → Bool) : 0 ≤ nullLaw x := by
  unfold nullLaw prodLaw
  exact Finset.prod_nonneg fun j _ => by norm_num

theorem cell_drop_cs {T : Type*} [DecidableEq T] (H : (ι → Bool) → T) (S : Finset T) (hS : ∀ x, H x ∈ S)
    (L : (ι → Bool) → ℝ) :
    ∑ t ∈ S, Real.sqrt (expect nullLaw (fun x => L x ^ 2 * (if H x = t then 1 else 0))) ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt (expect nullLaw (fun x => L x ^ 2)) := by
  -- the masses `a t = E₀[L² 1[H = t]]` are nonnegative
  have ha_nonneg : ∀ t : T, 0 ≤ expect nullLaw (fun x => L x ^ 2 * (if H x = t then 1 else 0)) := by
    intro t
    refine Finset.sum_nonneg fun x _ => mul_nonneg (cds_nullLaw_nonneg x) ?_
    refine mul_nonneg (sq_nonneg _) ?_
    split_ifs <;> norm_num
  -- the masses add up to `E₀ L²`, since `H` takes its values in `S`
  have hsum : ∑ t ∈ S, expect nullLaw (fun x => L x ^ 2 * (if H x = t then 1 else 0)) =
      expect nullLaw (fun x => L x ^ 2) := by
    simp only [GwExponent.Streaming.expect]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq, if_pos (hS x), mul_one]
  -- Cauchy-Schwarz: `(∑ √a_t)² ≤ |S| ∑ a_t`
  have hCS : (∑ t ∈ S, Real.sqrt (expect nullLaw (fun x => L x ^ 2 * (if H x = t then 1 else 0)))) ^ 2 ≤
      (S.card : ℝ) * ∑ t ∈ S, expect nullLaw (fun x => L x ^ 2 * (if H x = t then 1 else 0)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ : T => (1 : ℝ))
      (fun t => Real.sqrt (expect nullLaw (fun x => L x ^ 2 * (if H x = t then 1 else 0))))
    have hsq : ∀ t ∈ S, Real.sqrt (expect nullLaw (fun x => L x ^ 2 * (if H x = t then 1 else 0))) ^ 2 =
        expect nullLaw (fun x => L x ^ 2 * (if H x = t then 1 else 0)) :=
      fun t _ => Real.sq_sqrt (ha_nonneg t)
    rw [Finset.sum_congr rfl hsq] at h
    simpa using h
  rw [hsum] at hCS
  calc ∑ t ∈ S, Real.sqrt (expect nullLaw (fun x => L x ^ 2 * (if H x = t then 1 else 0)))
      ≤ |∑ t ∈ S, Real.sqrt (expect nullLaw (fun x => L x ^ 2 * (if H x = t then 1 else 0)))| :=
        le_abs_self _
    _ ≤ Real.sqrt ((S.card : ℝ) * expect nullLaw (fun x => L x ^ 2)) := Real.abs_le_sqrt hCS
    _ = Real.sqrt (S.card : ℝ) * Real.sqrt (expect nullLaw (fun x => L x ^ 2)) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _

end GwExponent.Algebra
