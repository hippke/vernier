-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcLadderBasic

/-!
# Part Lc: shared evaluation — the work bounds the number of tests (package `LcWork`)

Statement (`lc_cost_le_work`): if every template lies in its own block (`v ∈ blk k v`: the FFT / FDMT / zoom grid
that computes `v` at stage `k`), the number of evaluated tests is at most twice the shared work:
`#(L.lcEvalGates x) ≤ 2 · L.lcWork blk x`. (A block is paid once, at one unit per template it contains, whenever an
evaluated template lies in it; the factor `2` counts the early-alarm test next to the stage test. Vernier's
collective transforms cost a few operations per lattice point and tree level, so its operation count is at least
`L.lcWork blk x`.)

Proof plan.
* `#(L.lcEvalGates x) ≤ ∑_{k ≤ K} 2 · #(L.lcEval k x)`: `L.lcEvalGates x ⊆ (Finset.range (K+1)).biUnion
  (fun k => (L.lcEval k x).image (fun v => (lcGi k v false : LcIdx K V)) ∪ (L.lcEval k x).image (fun v => (lcGi k v true : LcIdx K V)))`
  (for `i = (k', v, b)`: `k = (k' : ℕ)`, `lcGi k v b = i` by `lc_lcFin_val`/`Fin.ext`; `lc_mem_evalGates`);
  `Finset.card_le_card`, `Finset.card_biUnion_le`, `Finset.card_union_le`, `Finset.card_image_le`.
* `#(L.lcEval k x) ≤ ∑_{B ∈ (L.lcEval k x).image (blk k)} #B`: `L.lcEval k x ⊆ ((L.lcEval k x).image (blk k)).biUnion id`
  (`hblk`, `Finset.mem_biUnion`, `Finset.mem_image`) and `Finset.card_biUnion_le`.
* Sum over `k` (`Finset.sum_le_sum`, `Finset.mul_sum`).
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

theorem lc_cost_le_work (blk : ℕ → V → Finset V) (hblk : ∀ k v, v ∈ blk k v) (x : Sp d) :
    (L.lcEvalGates x).card ≤ 2 * L.lcWork blk x := by
  -- Step 1: every evaluated gate is a stage gate or an early-alarm gate of an evaluated template at stage k ≤ K.
  have hsub : L.lcEvalGates x ⊆ (Finset.range (K + 1)).biUnion
      (fun k => (L.lcEval k x).image (fun v => (lcGi k v false : LcIdx K V)) ∪
        (L.lcEval k x).image (fun v => (lcGi k v true : LcIdx K V))) := by
    intro i hi
    rcases i with ⟨k', v, b⟩
    obtain ⟨hv, _⟩ := (L.lc_mem_evalGates x (k', v, b)).mp hi
    have hk : (k' : ℕ) ≤ K := Nat.lt_succ_iff.mp k'.isLt
    have hgi : lcGi (k' : ℕ) v b = (k', v, b) := by
      unfold lcGi
      have hf : lcFin K (k' : ℕ) = k' := Fin.ext (lc_lcFin_val hk)
      rw [hf]
    rw [Finset.mem_biUnion]
    refine ⟨(k' : ℕ), Finset.mem_range.mpr k'.isLt, ?_⟩
    rcases b with _ | _
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, hgi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, hgi⟩)
  -- Step 2: a template evaluated at stage k lies in its block; the blocks it hits pay for it.
  have h3 : ∀ k, (L.lcEval k x).card ≤ ∑ B ∈ (L.lcEval k x).image (blk k), B.card := by
    intro k
    have hsub2 : L.lcEval k x ⊆ ((L.lcEval k x).image (blk k)).biUnion id := by
      intro v hv
      rw [Finset.mem_biUnion]
      exact ⟨blk k v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, hblk k v⟩
    exact (Finset.card_le_card hsub2).trans Finset.card_biUnion_le
  -- Step 3: per stage, two gate families, each of size at most the number of evaluated templates.
  have hstage : ∀ k ∈ Finset.range (K + 1),
      (((L.lcEval k x).image (fun v => (lcGi k v false : LcIdx K V)) ∪
        (L.lcEval k x).image (fun v => (lcGi k v true : LcIdx K V)))).card ≤
        2 * ∑ B ∈ (L.lcEval k x).image (blk k), B.card := by
    intro k _
    refine (Finset.card_union_le _ _).trans ?_
    have ha := Finset.card_image_le (s := L.lcEval k x) (f := fun v => (lcGi k v false : LcIdx K V))
    have hb := Finset.card_image_le (s := L.lcEval k x) (f := fun v => (lcGi k v true : LcIdx K V))
    have hc := h3 k
    omega
  unfold lcWork
  calc (L.lcEvalGates x).card
      ≤ ∑ k ∈ Finset.range (K + 1),
          (((L.lcEval k x).image (fun v => (lcGi k v false : LcIdx K V)) ∪
            (L.lcEval k x).image (fun v => (lcGi k v true : LcIdx K V)))).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (K + 1), 2 * ∑ B ∈ (L.lcEval k x).image (blk k), B.card :=
        Finset.sum_le_sum hstage
    _ = 2 * ∑ k ∈ Finset.range (K + 1), ∑ B ∈ (L.lcEval k x).image (blk k), B.card :=
        (Finset.mul_sum _ _ _).symm

end Ladder

end GwPaper.Lc
