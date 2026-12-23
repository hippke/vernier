-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrCpExpand
import GwExponent.Algebra.ValWalshOrth

/-!
# Walsh tensors of a colour-product sum (package `FrCpWalsh`)

Source: BLOCKSYS.md sect. 3, Prop 3 (b): `P = ∑_θ ∏_c l_{θ,c}` has only the degree-`m` part, supported on colour
transversals, "Other P_j vanish".

Statements.
* `cpFun_eq_ofCoef`: `cpFun col m a = ofCoef (fun S => ∑ θ, cpCoef col 0 m (a θ) S)`.
* `walshT_cpFun`: `walshT (cpFun col m a) j = ∑ θ, cpTen col (a θ) 0 m j` for every `j` (in particular `0` for
  `j ≠ m`, since `cpTen … 0 m j = 0` then).

Proof plan.
* `cpFun_eq_ofCoef`: `funext x`; `unfold cpFun ofCoef`; `range m = Ico 0 m` (`Finset.range_eq_Ico`); per `θ`,
  `cp_prod_sum_eq col (fun i => a θ i * sgn (x i)) (Nat.zero_le m)`; `Finset.prod_mul_distrib` turns
  `∏_{i∈S} a θ i * sgn (x i)` into `(∏ a θ) * chi S x` (`chi` = `∏_{i∈S} sgn (x i)`). Then
  `∑_{S transversal} = ∑_{S} if IsTransv then … else 0` (`Finset.sum_filter`), `Finset.sum_comm` (θ and S),
  `Finset.sum_mul`, and `unfold cpCoef; split_ifs`.
* `walshT_cpFun`: `funext w`; `unfold walshT`; `Finset.sum_apply`; `split_ifs with hw`: injective case
  `rw [cpFun_eq_ofCoef, walsh_ofCoef]` and `unfold cpTen; simp [hw]`; non-injective case both sides `0`
  (`cpTen` is `0` off injective words: `simp [cpTen, hw]`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- For one `θ`, the colour product expands over colour transversals of `[0, m)` (`cp_prod_sum_eq`),
and each transversal term is the Walsh-side coefficient times the character `chi S`. -/
private theorem cpFun_term (col : ι → ℕ) (m : ℕ) (a : ι → ℝ) (x : ι → Bool) :
    ∏ c ∈ range m, ∑ i ∈ univ.filter (fun i => col i = c), a i * sgn (x i)
      = ∑ S : Finset ι, cpCoef col 0 m a S * chi S x := by
  have h := cp_prod_sum_eq col (fun i => a i * sgn (x i)) (Nat.zero_le m)
  rw [Finset.range_eq_Ico]
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold cpCoef chi
  split_ifs with hS
  · rw [Finset.prod_mul_distrib]
  · simp

theorem cpFun_eq_ofCoef (col : ι → ℕ) (m : ℕ) (a : Θ → ι → ℝ) :
    cpFun col m a = ofCoef (fun S => ∑ θ, cpCoef col 0 m (a θ) S) := by
  funext x
  unfold cpFun ofCoef
  simp_rw [cpFun_term col m _ x]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_mul]

theorem walshT_cpFun (col : ι → ℕ) (m : ℕ) (a : Θ → ι → ℝ) (j : ℕ) :
    walshT (cpFun col m a) j = ∑ θ, cpTen col (a θ) 0 m j := by
  funext w
  rw [Finset.sum_apply]
  unfold walshT
  split_ifs with hw
  · rw [cpFun_eq_ofCoef, walsh_ofCoef]
    simp [cpTen, hw]
  · simp [cpTen, hw]

end GwExponent.Algebra
