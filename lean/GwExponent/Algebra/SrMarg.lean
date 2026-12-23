-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeProj
import GwExponent.Algebra.SpineONZ

/-!
# A tensor lies in the product of its marginal spaces (package `SrMarg`)

Source: BLOCKSYS.md sect. 2, Thm 2 proof, "Target spaces: a tensor `y ∈ H_F' ⊗ H_K1 ⊗ H_K2` lies in
`H_F' ⊗ Marg_K1(y) ⊗ Marg_K2(y)`", in the form needed for `IsSplit2`: for a fixed free word, a matrix whose
columns lie in `span G1` and whose rows lie in `span G2` lies in `span G1 ⊗ span G2` (the families may be linearly
dependent).

Statement. `Mx : (Fin k1 → ι) → (Fin k2 → ι) → ℝ` with every column `v1 ↦ Mx v1 v2` in `span G1` and every row
`v2 ↦ Mx v1 v2` in `span G2` ⇒ `∃ c, Mx v1 v2 = ∑_{g1} ∑_{g2} c g1 g2 G1 g1 v1 G2 g2 v2`.

Proof plan. `obtain ⟨ψ, hψ, ⟨A, hA⟩, ⟨B, hB⟩⟩ := onz_exists G2` (SpineONZ). Rows lie in `span ψ`
(`inSpanG_trans` (TreeProj) with `G2 g ∈ span ψ` from `hA`). `onz_expand hψ` (TreeProj):
`Mx v1 v2 = ∑_a wInner (ψ a) (Mx v1 ·) * ψ a v2`. The coefficient `v1 ↦ wInner (ψ a) (Mx v1 ·) =
∑_{v2} ψ a v2 * Mx v1 v2` is a linear combination of columns, hence in `span G1`: with column coefficients
`d v2 g1` (`choose d hd using h1`), it equals `∑_{g1} (∑_{v2} ψ a v2 * d v2 g1) * G1 g1 v1`
(`unfold wInner`, `Finset.mul_sum`, `Finset.sum_comm`). Substitute `ψ a v2 = ∑_{g2} B a g2 * G2 g2 v2` (`hB`) and
take `c g1 g2 := ∑_a (∑_{v2} ψ a v2 * d v2 g1) * B a g2`; `Finset.sum_comm`, `Finset.mul_sum`, `ring_nf`.
(`wInner` is `SpineDefs`' `∑_w x w * y w`; check its argument order when unfolding.)
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exchange of the outer summation index with the two inner ones (used to reorder `∑ a ∑ g1 ∑ g2`). -/
private lemma sr_sum_swap {s : ℕ} (f : Fin s → Fin s → Fin s → ℝ) :
    ∑ a, ∑ g1, ∑ g2, f a g1 g2 = ∑ g1, ∑ g2, ∑ a, f a g1 g2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g1 _ => Finset.sum_comm

theorem sr_inSpan2_of_slices {s k1 k2 : ℕ} (G1 : Fin s → (Fin k1 → ι) → ℝ) (G2 : Fin s → (Fin k2 → ι) → ℝ)
    (Mx : (Fin k1 → ι) → (Fin k2 → ι) → ℝ) (h1 : ∀ v2, InSpanG G1 (fun v1 => Mx v1 v2))
    (h2 : ∀ v1, InSpanG G2 (fun v2 => Mx v1 v2)) :
    ∃ c : Fin s → Fin s → ℝ, ∀ v1 v2, Mx v1 v2 = ∑ g1, ∑ g2, c g1 g2 * G1 g1 v1 * G2 g2 v2 := by
  obtain ⟨ψ, hψ, ⟨A, hA⟩, ⟨B, hB⟩⟩ := onz_exists G2
  have hGψ : ∀ g, InSpanG ψ (G2 g) := fun g => ⟨A g, hA g⟩
  choose d hd using h1
  -- coefficient of the column-span expansion: `e a g1 = ∑_{v2} ψ a v2 * d v2 g1`
  refine ⟨fun g1 g2 => ∑ a, (∑ v2, ψ a v2 * d v2 g1) * B a g2, fun v1 v2 => ?_⟩
  have hrow : Mx v1 v2 = ∑ a, wInner (ψ a) (fun w => Mx v1 w) * ψ a v2 :=
    onz_expand hψ (inSpanG_trans hGψ (h2 v1)) v2
  have hcol : ∀ a, wInner (ψ a) (fun w => Mx v1 w)
      = ∑ g1, (∑ w, ψ a w * d w g1) * G1 g1 v1 := by
    intro a
    unfold wInner
    calc ∑ w, ψ a w * Mx v1 w = ∑ w, ψ a w * ∑ g1, d w g1 * G1 g1 v1 :=
          Finset.sum_congr rfl fun w _ => by rw [show Mx v1 w = ∑ g1, d w g1 * G1 g1 v1 from hd w v1]
      _ = ∑ g1, (∑ w, ψ a w * d w g1) * G1 g1 v1 := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun w _ => by ring
  have hpsi : ∀ a, ψ a v2 = ∑ g2, B a g2 * G2 g2 v2 := fun a => hB a v2
  rw [hrow]
  simp only [hcol, hpsi]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine (sr_sum_swap _).trans ?_
  refine (Finset.sum_comm).trans ?_
  refine Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  ring

end GwExponent.Algebra
