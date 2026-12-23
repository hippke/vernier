-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeDefs

/-!
# Prop. 2.7: per-stage decoupling does not chain under reuse (package `PipeNoChain`)

Source: COMPOSE.md Prop. 2.7. The notes use the chirp (`M1 = (X_{l,1} ⊕ X_{l,2})_l`, `M2 = (X_{l,2} ⊕ X_{l+1,1})_l`,
`η(M1), η(M2) ≤ h²/√n`, `η(M1, M2) ≥ c` via the sign-invariant scan statistic). **Deviation:** the scan-statistic lower
bound is an asymptotic detection result that is not formalised; we formalise the logical content with an exact
three-bit instance of the same construction (two one-pass, one-bit XOR stages that re-read the shared bit):
data `(y₁, y₂, y₃)` independent with means `(β, 0, β)` (planted, one label) versus fair (null),
`M1 = y₁ ⊕ y₂`, `M2 = y₂ ⊕ y₃`. Then `η(M1) = η(M2) = 0` **exactly**, but `η(M1, M2) = β²/2` (`= 1/2` at `β = 1`).
So no rule `η(M1, M2) ≤ Φ(η(M1), η(M2))` with `Φ(0, 0) < 1/2` holds. (Values checked numerically.)

Proof plan. `Fintype.sum_prod_type`, `Fintype.sum_bool`, `Prod.forall`; unfold `decoupDist`, `tvFin`,
`jointPlanted`, `jointNull`, `pushLaw`, `ncLaw`, `sgn`; the sums over `Unit × Bool` resp. `Unit × (Bool × Bool)` and over
`Bool × Bool × Bool` are explicit (`Finset.sum_filter`, `decide`, `simp`), then `norm_num`/`ring_nf`; the absolute
values are `|0| = 0` resp. `|± β²/4| = β²/4` (`abs_neg`, `abs_of_nonneg (sq_nonneg β)` after `ring_nf`).
`no_chain`: rewrite with the three equalities at `β = 1` and `linarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Planted law of the three bits: means `(β, 0, β)`. -/
noncomputable def ncLaw (β : ℝ) (y : Bool × Bool × Bool) : ℝ :=
  (1 + β * sgn y.1) / 2 * (1 / 2) * ((1 + β * sgn y.2.2) / 2)

/-- Null law: fair bits. -/
noncomputable def ncNull (_y : Bool × Bool × Bool) : ℝ := 1 / 8

/-- First stage: `y₁ ⊕ y₂`. -/
def ncF1 (y : Bool × Bool × Bool) : Bool := xor y.1 y.2.1

/-- Second stage, re-reading `y₂`: `y₂ ⊕ y₃`. -/
def ncF2 (y : Bool × Bool × Bool) : Bool := xor y.2.1 y.2.2

theorem nc_isProb {β : ℝ} (hβ : |β| ≤ 1) : IsProb (ncLaw β) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hβ
  refine ⟨fun y => ?_, ?_⟩
  · rcases y with ⟨a, b, c⟩
    cases a <;> cases c <;> simp only [ncLaw, sgn, Bool.false_eq_true, ite_true, ite_false] <;> nlinarith
  · simp only [ncLaw, sgn, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    ring

theorem nc_null_isProb : IsProb ncNull := by
  refine ⟨fun y => ?_, ?_⟩
  · norm_num [ncNull]
  · norm_num [ncNull, Fintype.sum_prod_type, Fintype.sum_bool]

theorem nc_stage1 (β : ℝ) : decoupDist (fun _ : Unit => (1 : ℝ)) (fun _ => ncLaw β) ncNull ncF1 = 0 := by
  unfold decoupDist tvFin jointPlanted jointNull pushLaw
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
  simp only [ncF1, ncF2, ncLaw, ncNull, sgn, Bool.xor_true, Bool.xor_self, Bool.xor_comm, Bool.xor_assoc,
    ite_true, ite_false, Bool.false_eq_true, one_mul, Prod.mk.injEq, and_true, and_false, true_and, false_and]
  norm_num
  ring_nf

theorem nc_stage2 (β : ℝ) : decoupDist (fun _ : Unit => (1 : ℝ)) (fun _ => ncLaw β) ncNull ncF2 = 0 := by
  unfold decoupDist tvFin jointPlanted jointNull pushLaw
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
  simp only [ncF1, ncF2, ncLaw, ncNull, sgn, Bool.xor_true, Bool.xor_self, Bool.xor_comm, Bool.xor_assoc,
    ite_true, ite_false, Bool.false_eq_true, one_mul, Prod.mk.injEq, and_true, and_false, true_and, false_and]
  norm_num
  ring_nf
  simp

theorem nc_joint (β : ℝ) :
    decoupDist (fun _ : Unit => (1 : ℝ)) (fun _ => ncLaw β) ncNull (fun y => (ncF1 y, ncF2 y)) =
      β ^ 2 / 2 := by
  unfold decoupDist tvFin jointPlanted jointNull pushLaw
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
  simp only [ncF1, ncF2, ncLaw, ncNull, sgn, Bool.xor_true, Bool.xor_self, Bool.xor_comm, Bool.xor_assoc,
    ite_true, ite_false, Bool.false_eq_true, one_mul, Prod.mk.injEq, and_true, and_false, true_and, false_and]
  norm_num
  ring_nf
  have h1 : |β ^ 2 * (1 / 4)| = β ^ 2 / 4 := by
    rw [abs_of_nonneg (by positivity)]; ring
  have h2 : |β ^ 2 * (-1 / 4)| = β ^ 2 / 4 := by
    rw [abs_of_nonpos (by nlinarith [sq_nonneg β])]; ring
  rw [h1, h2]; ring

/-- **COMPOSE Prop. 2.7** (finite form): no composition rule for decoupling distances under reuse. -/
theorem no_chain (Φ : ℝ → ℝ → ℝ) (hΦ : Φ 0 0 < 1 / 2) :
    ¬ (decoupDist (fun _ : Unit => (1 : ℝ)) (fun _ => ncLaw 1) ncNull (fun y => (ncF1 y, ncF2 y)) ≤
        Φ (decoupDist (fun _ : Unit => (1 : ℝ)) (fun _ => ncLaw 1) ncNull ncF1)
          (decoupDist (fun _ : Unit => (1 : ℝ)) (fun _ => ncLaw 1) ncNull ncF2)) := by
  rw [nc_joint, nc_stage1, nc_stage2]
  intro h
  norm_num at h
  linarith

end GwExponent.Algebra
