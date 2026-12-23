-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulDefs
import GwExponent.Algebra.NuSymT
import GwExponent.Algebra.NuSymPos
import GwExponent.Algebra.CutDefs

/-!
# Tensor products of blocks on `j = k + l` rows (package `EulTprod`)

Source: CONJS.md Thm 1' (iii)-(iv) (the tensors `t^π_σ = M y_σ ⊗ Z_π` and their costs).

Statements.
* `eul_tNormSq_tprod`, `eul_tNorm_tprod`: `‖u ⊗ v‖ = ‖u‖ ‖v‖`.
* `eul_tprod_add_left`, `eul_tprod_smul_left`, `eul_tprod_finsum_left`: linearity in the first block.
* `eul_rowsDep_tail`: a function of `tailW hkl z` depends only on the rows outside `iseg j k`.

Proof plan.
* `tNormSq`: `subst hkl`; `Fin.cast rfl = id` (`Fin.cast_eq_self`); split the sum over words `Fin (k+l) → ι` as
  `Fin.append u v` (`nsp_sum_append_split` from `NuSymPos`, or `Fin.consEquiv`-style `Fin.appendEquiv`); then
  `Fin.append_left`, `Fin.append_right`, `mul_pow`, `Fintype.sum_mul_sum`. `tNorm` = `Real.sqrt_mul` (both `≥ 0`).
* linearity: `funext`, unfold `tprod`, `add_mul`, `mul_assoc`, `Finset.sum_mul`.
* `eul_rowsDep_tail`: unfold `RowsDep`, `tailW`; the row `Fin.cast hkl (Fin.natAdd k i)` has value `k + i ≥ k`, so it is
  not in `iseg j k` (`iseg`, `Finset.mem_filter`, `Finset.mem_compl`, `omega`); `congrArg`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared coefficient norm of `u ⊗ v` is the product of the squared norms. -/
theorem eul_tNormSq_tprod {j k l : ℕ} (hkl : k + l = j) (u : (Fin k → ι) → ℝ) (v : (Fin l → ι) → ℝ) :
    tNormSq (tprod hkl u v) = tNormSq u * tNormSq v := by
  subst hkl
  unfold tNormSq tprod headW tailW
  simp only [Fin.cast_eq_self, mul_pow]
  rw [nsp_sum_append_split]
  simp only [Fin.append_left, Fin.append_right]
  rw [Finset.sum_mul_sum]

/-- The coefficient norm is multiplicative on `u ⊗ v`. -/
theorem eul_tNorm_tprod {j k l : ℕ} (hkl : k + l = j) (u : (Fin k → ι) → ℝ) (v : (Fin l → ι) → ℝ) :
    tNorm (tprod hkl u v) = tNorm u * tNorm v := by
  unfold tNorm
  rw [eul_tNormSq_tprod hkl, Real.sqrt_mul]
  exact Finset.sum_nonneg (fun w _ => sq_nonneg _)

/-- Linearity of `u ⊗ v` in the first block (addition). -/
theorem eul_tprod_add_left {j k l : ℕ} (hkl : k + l = j) (u u' : (Fin k → ι) → ℝ) (v : (Fin l → ι) → ℝ) :
    tprod hkl (fun x => u x + u' x) v = fun z => tprod hkl u v z + tprod hkl u' v z := by
  funext z
  simp only [tprod, add_mul]

/-- Linearity of `u ⊗ v` in the first block (scalar multiples). -/
theorem eul_tprod_smul_left {j k l : ℕ} (hkl : k + l = j) (a : ℝ) (u : (Fin k → ι) → ℝ) (v : (Fin l → ι) → ℝ) :
    tprod hkl (fun x => a * u x) v = fun z => a * tprod hkl u v z := by
  funext z
  simp only [tprod]
  ring

/-- Linearity of `u ⊗ v` in the first block (finite sums). -/
theorem eul_tprod_finsum_left {j k l : ℕ} (hkl : k + l = j) {α : Type*} (s : Finset α)
    (u : α → (Fin k → ι) → ℝ) (v : (Fin l → ι) → ℝ) :
    tprod hkl (fun x => ∑ a ∈ s, u a x) v = fun z => ∑ a ∈ s, tprod hkl (u a) v z := by
  funext z
  simp only [tprod, Finset.sum_mul]

/-- A function of the last `l` letters depends only on the rows outside `iseg j k`. -/
theorem eul_rowsDep_tail {j k l : ℕ} (hkl : k + l = j) (G : (Fin l → ι) → ℝ) :
    RowsDep (iseg j k)ᶜ (fun z : Fin j → ι => G (tailW hkl z)) := by
  intro w w' h
  have key : tailW hkl w = tailW hkl w' := by
    funext i
    unfold tailW
    apply h
    simp [iseg, Fin.val_natAdd]
  show G (tailW hkl w) = G (tailW hkl w')
  rw [key]

end GwExponent.Algebra
