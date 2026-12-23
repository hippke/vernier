-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs

/-!
# Cell rectangles as products of cell-local indicators (package `CellRectProd`)

Source: CELL.md sect. 1 (cell-rectangle = `∏_c R_c`) and Thm 5.1 proof (atom `i = ∏_c R_c^i`, leaf `∏_c F_c`).

* `cell_rect_indicator`: for a cell-rectangle partition `H` of `B` and a value `t`, the indicator of `{H = t}` is
  `∏_c ψ_c` with `ψ_c ∈ {0, 1}` reading only the cell `D_c = cellSet B col c`.
* `cell_rect_merge`: `RectTranscript col H → RectTranscript col (H ∘ merge C z)` (a section of a rectangle is a rectangle).
* `cell_rect_pair`, `cell_rect_const`: pairs of rectangle transcripts and constants are rectangle transcripts.
* `cell_partition_pair`: the pair of two cell-rectangle partitions of `B` is one.

Proof plan. `cell_rect_indicator`: if the fibre is empty take `ψ_{c₀} = 0` for some `c₀` (`[Nonempty κ]`) and `ψ_c = 1`
otherwise. Else fix `x₀` with `H x₀ = t` and put `ψ_c x = 1[H (fun j => if col j = c then x j else x₀ j) = t]`.
`ψ_c` reads only `cellSet B col c`: `H` reads only `B` (`hH.1`), and the modified input agrees with `x₀` off column `c`.
Product identity: (⇒) if `H x = t` every factor is `1` by `hH.2 x₀ x c` (one swap of `x`'s column into `x₀`).
(⇐) if all factors are `1`, `H x = t` by the swap-closure argument of the private `fibre_of_blocks`
(Streaming/RectFactor.lean lines 150-179, copy it: induction over `Finset κ` adding one column at a time).
If `H x ≠ t`, some factor is `0` (contrapositive of (⇐)); `Finset.prod_eq_zero`, `Finset.prod_eq_one`.
`cell_rect_merge`: `merge C z (swap_b x y) = swap_b (merge C z x) (merge C z y)` pointwise (`funext`, `split_ifs`).
`cell_rect_pair`: `Prod.ext_iff`. Compare `NuSketchRect.nus_rect_seq` (same statements in other forms).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Swap closure (a copy of the private `fibre_of_blocks` of `Streaming/RectFactor.lean`): if `x0` lies in the fibre
`{H = t}` and every block `b` of `x` is attained by a fibre point agreeing with `x` on `b`, then `x` lies in the
fibre. Proved by induction over finite sets of blocks, adding one block at a time. -/
private lemma cellRect_fibre_of_blocks {κ T : Type*} [Fintype κ] [DecidableEq κ] (blk : ι → κ)
    (H : (ι → Bool) → T) (hH : RectTranscript blk H) (t : T) (x0 x : ι → Bool) (hx0 : H x0 = t)
    (hb : ∀ b : κ, ∃ y, H y = t ∧ ∀ j, blk j = b → y j = x j) : H x = t := by
  have key : ∀ S : Finset κ, ∃ z, H z = t ∧ ∀ j, blk j ∈ S → z j = x j := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨x0, hx0, fun j hj => by simp at hj⟩
    | @insert b S hbS ih =>
      obtain ⟨z, hz, hzx⟩ := ih
      obtain ⟨y, hy, hyx⟩ := hb b
      refine ⟨fun j => if blk j = b then y j else z j, ?_, ?_⟩
      · rw [hH z y b (hz.trans hy.symm)]
        exact hz
      · intro j hj
        by_cases hjb : blk j = b
        · simp [hjb, hyx j hjb]
        · show (if blk j = b then y j else z j) = x j
          rw [if_neg hjb]
          refine hzx j ?_
          rcases Finset.mem_insert.1 hj with h | h
          · exact absurd h hjb
          · exact h
  obtain ⟨z, hz, hzx⟩ := key Finset.univ
  have hzx' : z = x := funext fun j => hzx j (Finset.mem_univ _)
  rw [← hzx']
  exact hz

/-- Cell-rectangle indicators: if `H` is a cell-rectangle partition of `B`, the indicator of `{H = t}` is a product
of indicators `ψ_c` that read only the cells `D_c`. -/
theorem cell_rect_indicator [Nonempty κ] (B : Finset ι) (col : ι → κ) {T : Type*} [DecidableEq T]
    (H : (ι → Bool) → T) (hH : CellPartition B col H) (t : T) :
    ∃ ψ : κ → (ι → Bool) → ℝ, (∀ c, CellDep (cellSet B col c) (ψ c)) ∧ (∀ c x, ψ c x = 0 ∨ ψ c x = 1) ∧
      ∀ x, (if H x = t then (1 : ℝ) else 0) = ∏ c, ψ c x := by
  classical
  obtain ⟨hB, hR⟩ := hH
  by_cases hne : ∃ x₀, H x₀ = t
  · obtain ⟨x₀, hx₀⟩ := hne
    -- `ψ c x` is the indicator that the point with column `c` taken from `x` and the rest from `x₀` lies in the fibre
    refine ⟨fun c x => if H (fun j => if col j = c then x j else x₀ j) = t then (1 : ℝ) else 0, ?_, ?_, ?_⟩
    · intro c x y hxy
      have hBdep : ∀ u v : ι → Bool, (∀ j ∈ B, u j = v j) → H u = H v := hB
      have hHeq : H (fun j => if col j = c then x j else x₀ j) = H (fun j => if col j = c then y j else x₀ j) := by
        apply hBdep
        intro j hj
        by_cases hcj : col j = c
        · have hmem : j ∈ cellSet B col c := Finset.mem_filter.2 ⟨hj, hcj⟩
          simp [hcj, hxy j hmem]
        · simp [hcj]
      simp only [hHeq]
    · intro c x
      dsimp only
      split_ifs <;> simp
    · intro x
      by_cases hx : H x = t
      · rw [if_pos hx]
        symm
        apply Finset.prod_eq_one
        intro c _
        dsimp only
        have hswap := hR x₀ x c (hx₀.trans hx.symm)
        rw [if_pos (hswap.trans hx₀)]
      · rw [if_neg hx]
        symm
        have hzero : ∃ c, H (fun j => if col j = c then x j else x₀ j) ≠ t := by
          by_contra hall
          push_neg at hall
          exact hx (cellRect_fibre_of_blocks col H hR t x₀ x hx₀
            (fun b => ⟨fun j => if col j = b then x j else x₀ j, hall b, fun j hj => by simp [hj]⟩))
        obtain ⟨c, hc⟩ := hzero
        apply Finset.prod_eq_zero (Finset.mem_univ c)
        simp [hc]
  · push_neg at hne
    obtain ⟨c₀⟩ := ‹Nonempty κ›
    refine ⟨fun c _ => if c = c₀ then (0 : ℝ) else 1, ?_, ?_, ?_⟩
    · intro c x y _
      rfl
    · intro c x
      dsimp only
      split_ifs <;> simp
    · intro x
      rw [if_neg (hne x)]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ c₀)
      simp

/-- Merging (overwriting) the bits on `C` keeps a rectangle transcript a rectangle: a section of a rectangle is a
rectangle. -/
theorem cell_rect_merge (col : ι → κ) {T : Type*} (H : (ι → Bool) → T) (hH : RectTranscript col H)
    (C : Finset ι) (z : ι → Bool) : RectTranscript col (fun x => H (OMachine.merge C z x)) := by
  intro x y b hxy
  have hxy' : H (OMachine.merge C z x) = H (OMachine.merge C z y) := hxy
  have hm : OMachine.merge C z (fun j => if col j = b then y j else x j) =
      (fun j => if col j = b then OMachine.merge C z y j else OMachine.merge C z x j) := by
    funext j
    by_cases hj : j ∈ C <;> by_cases hcb : col j = b <;> simp [OMachine.merge, hj, hcb]
  show H (OMachine.merge C z (fun j => if col j = b then y j else x j)) = H (OMachine.merge C z x)
  rw [hm]
  exact hH (OMachine.merge C z x) (OMachine.merge C z y) b hxy'

/-- Pairs of rectangle transcripts are rectangle transcripts. -/
theorem cell_rect_pair (col : ι → κ) {T₁ T₂ : Type*} (H₁ : (ι → Bool) → T₁) (H₂ : (ι → Bool) → T₂)
    (h₁ : RectTranscript col H₁) (h₂ : RectTranscript col H₂) :
    RectTranscript col (fun x => (H₁ x, H₂ x)) := by
  intro x y b hxy
  have e1 : H₁ x = H₁ y := congrArg Prod.fst hxy
  have e2 : H₂ x = H₂ y := congrArg Prod.snd hxy
  exact Prod.ext (h₁ x y b e1) (h₂ x y b e2)

/-- Constant transcripts are rectangle transcripts. -/
theorem cell_rect_const (col : ι → κ) {T : Type*} (t : T) : RectTranscript col (fun _ : ι → Bool => t) := by
  intro x y b _
  rfl

/-- The pair of two cell-rectangle partitions of `B` is a cell-rectangle partition of `B`. -/
theorem cell_partition_pair (B : Finset ι) (col : ι → κ) {T₁ T₂ : Type*} (H₁ : (ι → Bool) → T₁)
    (H₂ : (ι → Bool) → T₂) (h₁ : CellPartition B col H₁) (h₂ : CellPartition B col H₂) :
    CellPartition B col (fun x => (H₁ x, H₂ x)) := by
  obtain ⟨hB1, hR1⟩ := h₁
  obtain ⟨hB2, hR2⟩ := h₂
  unfold CellPartition
  refine ⟨?_, cell_rect_pair col H₁ H₂ hR1 hR2⟩
  intro x y hxy
  have e1 : H₁ x = H₁ y := hB1 x y hxy
  have e2 : H₂ x = H₂ y := hB2 x y hxy
  show (H₁ x, H₂ x) = (H₁ y, H₂ y)
  rw [e1, e2]

end GwExponent.Algebra
