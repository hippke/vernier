-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellHybBasic
import GwExponent.Algebra.CellSplit

/-!
# Hybrid boards: locality (package `CellHybLocal`)

Source: CELL.md Thm 6.1 proof ("condition on x_{-b} … the replaced rows' values before b are fixed … everything after is
a column protocol over the cells D_bc … because the later row messages are determined by g_b"). Here `condIn (rowSet j) z x`
fixes every bit outside row `j` to `z`.

* `cell_rowSet_disjoint`: different rows are disjoint.
* `cell_hybStage_condIn`: the board before row `j` (any hybrid index `i`) is fixed by the bits outside row `j`.
* `cell_hybForce_condIn`: the forced run with row `j` forced is fixed by the bits outside row `j`.
* `cell_msg_condIn`, `cell_part_condIn`: row `j`'s message and partition only see row `j`.

Proof plan. Induction on `n`; rows `b ≠ j` read only `rowSet b`, disjoint from `rowSet j`, so `cell_condIn_of_out`
(`T.row` is a function, `cell_rowSet_disjoint`). Row `j` itself is forced (in `hybForce`) or not yet reached
(`n ≤ j` in `hybStage_condIn`). `msg`/`part`: `cell_condIn_of_dep` with `hT.1`, `hpart`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α Ι Lf : Type*} [DecidableEq α] {K : ℕ}

namespace TwoLayer

/-- Different rows have disjoint coordinate sets: a coordinate has one value of `T.row`. -/
theorem cell_rowSet_disjoint (T : TwoLayer ι κ α Lf K) (b b' : Fin K) (h : b ≠ b') :
    Disjoint (T.rowSet b) (T.rowSet b') := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
  exact h (Option.some_injective _ (hj.symm.trans hj'))

/-- The message of a row `b ≠ j` depends only on its own bits, which lie outside `rowSet j`. -/
private lemma cell_msg_condIn_ne (T : TwoLayer ι κ α Lf K) (hT : T.WF) (j b : Fin K) (h : b ≠ j)
    (σ : Fin K → Option α) (z x : ι → Bool) : T.msg b σ (condIn (T.rowSet j) z x) = T.msg b σ z :=
  cell_condIn_of_out (T.rowSet j) (T.rowSet b) (T.cell_rowSet_disjoint b j h) (T.msg b σ) (hT.1 b σ) z x

/-- The partition of a row `b ≠ j` depends only on the bits of `rowSet b`, which lie outside `rowSet j`. -/
private lemma cell_part_condIn_ne (T : TwoLayer ι κ α Lf K)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (hpart : ∀ b σ, CellDep (T.rowSet b) (part b σ))
    (j b : Fin K) (h : b ≠ j) (σ : Fin K → Option α) (z x : ι → Bool) :
    part b σ (condIn (T.rowSet j) z x) = part b σ z :=
  cell_condIn_of_out (T.rowSet j) (T.rowSet b) (T.cell_rowSet_disjoint b j h) (part b σ) (hpart b σ) z x

/-- Board before row `j` is fixed by the bits outside row `j`: every row `< j` reads only its own bits. -/
theorem cell_hybStage_condIn (T : TwoLayer ι κ α Lf K) (hT : T.WF)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (hpart : ∀ b σ, CellDep (T.rowSet b) (part b σ))
    (i : ℕ) (j : Fin K) (u : Fin K → (Fin K → Option α) → Ι → α) (z x : ι → Bool) (n : ℕ) (hn : n ≤ j) :
    T.hybStage part i u (condIn (T.rowSet j) z x) n = T.hybStage part i u z n := by
  induction n with
  | zero => simp only [TwoLayer.hybStage]
  | succ n ih =>
    have ih' := ih (by omega)
    by_cases h : n < K
    · have hr : (⟨n, h⟩ : Fin K) ≠ j := by
        intro e
        have e' : n = (j : ℕ) := congrArg Fin.val e
        omega
      simp only [TwoLayer.hybStage, dif_pos h, ih', cell_msg_condIn_ne T hT j _ hr,
        cell_part_condIn_ne T part hpart j _ hr]
    · simp only [TwoLayer.hybStage, dif_neg h, ih']

/-- The forced run is fixed by the bits outside row `j`: row `j` itself is overwritten by `a` (or by its coin). -/
theorem cell_hybForce_condIn (T : TwoLayer ι κ α Lf K) (hT : T.WF)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (hpart : ∀ b σ, CellDep (T.rowSet b) (part b σ))
    (j : Fin K) (a : α) (u : Fin K → (Fin K → Option α) → Ι → α) (z x : ι → Bool) (n : ℕ) :
    T.hybForce part j a u (condIn (T.rowSet j) z x) n = T.hybForce part j a u z n := by
  induction n with
  | zero => simp only [TwoLayer.hybForce]
  | succ n ih =>
    by_cases h : n < K
    · simp only [TwoLayer.hybForce, dif_pos h, ih]
      split_ifs with h1 h2
      · have hr : (⟨n, h⟩ : Fin K) ≠ j := by
          intro e
          have e' : n = (j : ℕ) := congrArg Fin.val e
          omega
        rw [cell_part_condIn_ne T part hpart j _ hr]
      · rfl
      · have hr : (⟨n, h⟩ : Fin K) ≠ j := by
          intro e
          have e' : n = (j : ℕ) := congrArg Fin.val e
          exact h2 e'
        rw [cell_msg_condIn_ne T hT j _ hr]
    · simp only [TwoLayer.hybForce, dif_neg h, ih]

/-- The message of row `j` depends only on the bits of row `j`. -/
theorem cell_msg_condIn (T : TwoLayer ι κ α Lf K) (hT : T.WF) (j : Fin K) (σ : Fin K → Option α)
    (z x : ι → Bool) : T.msg j σ (condIn (T.rowSet j) z x) = T.msg j σ x := by
  exact cell_condIn_of_dep (T.rowSet j) (T.msg j σ) (hT.1 j σ) z x

/-- The partition of row `j` depends only on the bits of row `j`. -/
theorem cell_part_condIn (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellDep (T.rowSet b) (part b σ)) (j : Fin K) (σ : Fin K → Option α) (z x : ι → Bool) :
    part j σ (condIn (T.rowSet j) z x) = part j σ x := by
  exact cell_condIn_of_dep (T.rowSet j) (part j σ) (hpart j σ) z x

end TwoLayer

end GwExponent.Algebra
