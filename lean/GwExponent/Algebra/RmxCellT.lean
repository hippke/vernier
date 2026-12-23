-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxEquiv4
import GwExponent.Algebra.RmxCell4

/-!
# Rmx: the cell inequality in the mode model (package 10)

Source: `RECMIX.md` sect. 3, Thm 2T proof step (i): for a product `f` along `A`, a product `g` along `B`, and a cell
`c` of the common refinement, there is a unit direction `a` with `‖f - P_c^a f‖² ≤ ‖f - g‖²` (the "tail" of `f`
across the cell is at most the distance `δ`).

## Proof plan
* `e` from `rmx_equiv4 A B hAB c`; put `Z, W1, W2` the three subtype index blocks, `Cc := V c`.
* From `hf`: `f = rmxProdAlong A φ`. Define `H (v : V c) (z : ∀ j : Z, V j.1) := φ (A c) (fun j => if h : j.1 = c then
  h ▸ v else z ⟨j.1, j.2, h⟩)` and `F (w1, w2) := ∏_{p ≠ A c} φ p (fun j => [read j from w1 if B j.1 = B c, else w2])`
  (for `p ≠ A c`, `j : {j // A j = p}` lies in `W1` or `W2`). Then `f (e.symm (v, z, w1, w2)) = H v z * F w1 w2`
  (`Fintype.prod_eq_mul_prod_compl (A c)`). Similarly from `hg`, `g (e.symm (v, z, w1, w2)) = U v w1 * V' z w2`.
* `f (update x c v')` corresponds to replacing the first block by `v'` (the `e`-formula and `Function.update_of_ne`),
  so `(f - rmxMode c a f) (e.symm (v,z,w1,w2)) = (H v z - a v * ∑ v', a v' * H v' z) * F w1 w2`.
* Rewrite `rmxN2` as a sum over the product type with `Fintype.sum_equiv e` (`Fintype.sum_prod_type` three times) and
  apply `rmx_cell4 H F U V'` (with `Nonempty (V c)`).
This is the hardest package of the part (dependent-type bookkeeping only; no new mathematics).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem rmx_cell_tail [∀ c, Nonempty (V c)] (A : ι → α) (B : ι → β) (hAB : Function.Injective fun j => (A j, B j))
    (f g : (∀ j, V j) → ℝ) (hf : RmxIsProdAlong A f) (hg : RmxIsProdAlong B g) (c : ι) :
    ∃ a : V c → ℝ, RmxUnit a ∧ rmxN2 (f - rmxMode c a f) ≤ rmxN2 (f - g) := by
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨ψ, rfl⟩ := hg
  obtain ⟨e, he⟩ := rmx_equiv4 (V := V) A B hAB c
  -- Coordinates of `e.symm p` in the four blocks.
  have hc : ∀ p, (e.symm p) c = p.1 := by
    intro p
    have := congrArg Prod.fst (e.apply_symm_apply p)
    rw [he] at this
    simpa using this
  have hZ : ∀ p (j : {j // A j = A c ∧ j ≠ c}), (e.symm p) j.1 = p.2.1 j := by
    intro p j
    have := congrArg (fun q => q.2.1 j) (e.apply_symm_apply p)
    rw [he] at this
    simpa using this
  have hW1 : ∀ p (j : {j // B j = B c ∧ j ≠ c}), (e.symm p) j.1 = p.2.2.1 j := by
    intro p j
    have := congrArg (fun q => q.2.2.1 j) (e.apply_symm_apply p)
    rw [he] at this
    simpa using this
  have hW2 : ∀ p (j : {j // A j ≠ A c ∧ B j ≠ B c}), (e.symm p) j.1 = p.2.2.2 j := by
    intro p j
    have := congrArg (fun q => q.2.2.2 j) (e.apply_symm_apply p)
    rw [he] at this
    simpa using this
  -- Replacing the mode-`c` value of `e.symm (v, z, w1, w2)` moves only the first block.
  have hupd : ∀ (v v' : V c) z w1 w2, Function.update (e.symm (v, z, w1, w2)) c v' = e.symm (v', z, w1, w2) := by
    intro v v' z w1 w2
    apply e.injective
    rw [e.apply_symm_apply, he]
    simp only [Prod.mk.injEq]
    refine ⟨by simp, funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
    · rw [Function.update_of_ne j.2.2]
      exact hZ _ j
    · rw [Function.update_of_ne j.2.2]
      exact hW1 _ j
    · rw [Function.update_of_ne (fun h : j.1 = c => j.2.1 (congrArg A h))]
      exact hW2 _ j
  -- A base point, used only to make the block factors functions of the right variables.
  obtain ⟨x₀⟩ : Nonempty (∀ j, V j) := inferInstance
  -- `f` factorises across the `A`-block of `c` (depends on `v, z`) and the rest (depends on `w1, w2`).
  have hfac : ∃ (H : V c → (∀ j : {j // A j = A c ∧ j ≠ c}, V j.1) → ℝ)
      (F : (∀ j : {j // B j = B c ∧ j ≠ c}, V j.1) → (∀ j : {j // A j ≠ A c ∧ B j ≠ B c}, V j.1) → ℝ),
      ∀ v z w1 w2, rmxProdAlong A φ (e.symm (v, z, w1, w2)) = H v z * F w1 w2 := by
    refine ⟨fun v z => φ (A c) (fun j => (e.symm (v, z, (e x₀).2.2.1, (e x₀).2.2.2)) j.1),
      fun w1 w2 => ∏ p ∈ {A c}ᶜ, φ p (fun j => (e.symm ((e x₀).1, (e x₀).2.1, w1, w2)) j.1), ?_⟩
    intro v z w1 w2
    unfold rmxProdAlong
    rw [Fintype.prod_eq_mul_prod_compl (A c)]
    congr 1
    · congr 1
      funext j
      obtain ⟨j, hj⟩ := j
      dsimp only
      by_cases h : j = c
      · subst h
        simp only [hc]
      · exact (hZ (v, z, w1, w2) ⟨j, hj, h⟩).trans
          (hZ (v, z, (e x₀).2.2.1, (e x₀).2.2.2) ⟨j, hj, h⟩).symm
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp' : p ≠ A c := by simpa using hp
      congr 1
      funext j
      obtain ⟨j, hj⟩ := j
      dsimp only
      have hjc : j ≠ c := fun h => hp' (by rw [← hj, h])
      by_cases hB : B j = B c
      · exact (hW1 (v, z, w1, w2) ⟨j, hB, hjc⟩).trans
          (hW1 ((e x₀).1, (e x₀).2.1, w1, w2) ⟨j, hB, hjc⟩).symm
      · have hA : A j ≠ A c := by rw [hj]; exact hp'
        exact (hW2 (v, z, w1, w2) ⟨j, hA, hB⟩).trans
          (hW2 ((e x₀).1, (e x₀).2.1, w1, w2) ⟨j, hA, hB⟩).symm
  -- `g` factorises across the `B`-block of `c` (depends on `v, w1`) and the rest (depends on `z, w2`).
  have hgfac : ∃ (U : V c → (∀ j : {j // B j = B c ∧ j ≠ c}, V j.1) → ℝ)
      (V' : (∀ j : {j // A j = A c ∧ j ≠ c}, V j.1) → (∀ j : {j // A j ≠ A c ∧ B j ≠ B c}, V j.1) → ℝ),
      ∀ v z w1 w2, rmxProdAlong B ψ (e.symm (v, z, w1, w2)) = U v w1 * V' z w2 := by
    refine ⟨fun v w1 => ψ (B c) (fun j => (e.symm (v, (e x₀).2.1, w1, (e x₀).2.2.2)) j.1),
      fun z w2 => ∏ p ∈ {B c}ᶜ, ψ p (fun j => (e.symm ((e x₀).1, z, (e x₀).2.2.1, w2)) j.1), ?_⟩
    intro v z w1 w2
    unfold rmxProdAlong
    rw [Fintype.prod_eq_mul_prod_compl (B c)]
    congr 1
    · congr 1
      funext j
      obtain ⟨j, hj⟩ := j
      dsimp only
      by_cases h : j = c
      · subst h
        simp only [hc]
      · exact (hW1 (v, z, w1, w2) ⟨j, hj, h⟩).trans
          (hW1 (v, (e x₀).2.1, w1, (e x₀).2.2.2) ⟨j, hj, h⟩).symm
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp' : p ≠ B c := by simpa using hp
      congr 1
      funext j
      obtain ⟨j, hj⟩ := j
      dsimp only
      have hjc : j ≠ c := fun h => hp' (by rw [← hj, h])
      by_cases hA : A j = A c
      · exact (hZ (v, z, w1, w2) ⟨j, hA, hjc⟩).trans
          (hZ ((e x₀).1, z, (e x₀).2.2.1, w2) ⟨j, hA, hjc⟩).symm
      · have hB : B j ≠ B c := by rw [hj]; exact hp'
        exact (hW2 (v, z, w1, w2) ⟨j, hA, hB⟩).trans
          (hW2 ((e x₀).1, z, (e x₀).2.2.1, w2) ⟨j, hA, hB⟩).symm
  -- Sum over the four blocks.
  have hN : ∀ T : (∀ j, V j) → ℝ, rmxN2 T = ∑ v, ∑ z, ∑ w1, ∑ w2, T (e.symm (v, z, w1, w2)) ^ 2 := by
    intro T
    unfold rmxN2
    refine Eq.trans (Equiv.sum_comp e.symm (fun x => T x ^ 2)).symm ?_
    simp only [Fintype.sum_prod_type]
  obtain ⟨H, F, hfH⟩ := hfac
  obtain ⟨U, V', hgH⟩ := hgfac
  obtain ⟨a, ha, hle⟩ := rmx_cell4 H F U V'
  refine ⟨a, ha, ?_⟩
  have hmode : ∀ v z w1 w2, rmxMode c a (rmxProdAlong A φ) (e.symm (v, z, w1, w2))
      = a v * ∑ v', a v' * (H v' z * F w1 w2) := by
    intro v z w1 w2
    simp only [rmxMode, hc, hupd, hfH]
  have hsum : ∀ z w1 w2, ∑ v', a v' * (H v' z * F w1 w2) = (∑ v', a v' * H v' z) * F w1 w2 := by
    intro z w1 w2
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hLpt : ∀ v z w1 w2, (rmxProdAlong A φ - rmxMode c a (rmxProdAlong A φ)) (e.symm (v, z, w1, w2))
      = (H v z - a v * ∑ v', a v' * H v' z) * F w1 w2 := by
    intro v z w1 w2
    rw [Pi.sub_apply, hmode, hfH, hsum]
    ring
  have hRpt : ∀ v z w1 w2, (rmxProdAlong A φ - rmxProdAlong B ψ) (e.symm (v, z, w1, w2))
      = H v z * F w1 w2 - U v w1 * V' z w2 := by
    intro v z w1 w2
    rw [Pi.sub_apply, hfH, hgH]
  rw [hN, hN]
  simp only [hLpt, hRpt]
  exact hle

end GwExponent.Algebra
