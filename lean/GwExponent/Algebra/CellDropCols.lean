-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDropCond
import GwExponent.Algebra.CellInj

/-!
# The dropping lemma as stated in the notes (package `CellDropCols`)

Source: CELL.md Thm 5.1 verbatim: coordinates `B ⊔ Y`, column `c` = `D_c ⊔ Y_c` (`col` on all of `ι`, `B` the row
block); the later protocol is a column protocol: for every row message `a` its leaf map is a rectangle transcript over
the columns of the whole input, with at most `|Lf|` leaves; `I` a cell-rectangle partition of `B`; the remainder
`r_a = 1[g1 = a] - P₀(g1 = a | I)` has injective norm `≤ ρ`; `E'` resamples `g1` from `P₀(g1 | I)`.

* `cell_drop_cols` (arbitrary weights `s` reading only `B`) and `cell_drop_lemma` (`s = P₀(g1 = · | I)`, the notes'
  statement, for every label `μ` with `|μ| ≤ 1`; the null is `μ = 0`, where the last factor is `1`):
  `TV(P^{E^aug}, P^{E'}) ≤ (1/2) ρ A √(|I| N₂) ∏_{j∈B} (1 + μ_j²)^{1/2}`.

Proof plan. `cell_drop_cond` with `N₂ = |Lf|` (`Finset.card_le_univ`): `cell_rect_merge` (with `C = univ \ B`) for the
leaves, `cell_condIn_of_dep` for `I`, `g`, `s` (they read only `B`), so the residual sections are the residuals.
`cell_drop_lemma`: `s a x = cellCond I g a (I x)` reads only `B` (`hI.1`), and `cellResid g s a = cellRem I g a` (rfl).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem cell_drop_cols [Nonempty κ] (B : Finset ι) (col : ι → κ) {α Ι Lf : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
    (I : (ι → Bool) → Ι) (hI : CellPartition B col I) (g : (ι → Bool) → α) (hg : CellDep B g)
    (leaf : α → (ι → Bool) → Lf) (hleaf : ∀ a, RectTranscript col (leaf a)) (s : α → (ι → Bool) → ℝ)
    (hs : ∀ a, CellDep B (s a)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ a, InjBound B col (cellResid g s a) ρ)
    (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1) :
    tvFin (lawAug (prodLaw μ) I g leaf) (lawRes (prodLaw μ) I s leaf) ≤
      1 / 2 * ρ * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
        Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2)) := by
  -- the residual of a column-protocol remainder reads only `B`, so its sections at `condIn B z` are itself
  have hsec : ∀ a z, InjBound B col (fun x => cellResid g s a (condIn B z x)) ρ := by
    intro a z
    have hdep : CellDep B (cellResid g s a) := fun x y hxy => by
      unfold cellResid
      rw [hg x y hxy, hs a x y hxy]
    have heq : (fun x => cellResid g s a (condIn B z x)) = cellResid g s a :=
      funext fun x => cell_condIn_of_dep B _ hdep z x
    rw [heq]
    exact hρ a
  exact cell_drop_cond B col I (fun z => cell_rect_merge col I hI.2 (univ \ B) z) g leaf
    (fun a z => cell_rect_merge col (leaf a) (hleaf a) (univ \ B) z) (Fintype.card Lf)
    (fun a z => Finset.card_le_univ _) s hρ0 hsec μ hμ

theorem cell_drop_lemma [Nonempty κ] (B : Finset ι) (col : ι → κ) {α Ι Lf : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
    (I : (ι → Bool) → Ι) (hI : CellPartition B col I) (g : (ι → Bool) → α) (hg : CellDep B g)
    (leaf : α → (ι → Bool) → Lf) (hleaf : ∀ a, RectTranscript col (leaf a))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ a, InjLe B col (cellRem I g a) ρ) (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1) :
    tvFin (lawAug (prodLaw μ) I g leaf) (lawRes (prodLaw μ) I (fun a x => cellCond I g a (I x)) leaf) ≤
      1 / 2 * ρ * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
        Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2)) := by
  -- the resampling weights `P₀(g = a | I)` read only the atom `I x`, hence only `B`
  have hs : ∀ a, CellDep B (fun x => cellCond I g a (I x)) := fun a x y hxy => by
    dsimp only
    rw [hI.1 x y hxy]
  -- the remainder of Thm 6.1 is `cellResid` for these weights, and the injective bound transfers
  have hρ' : ∀ a, InjBound B col (cellResid g (fun a x => cellCond I g a (I x)) a) ρ := fun a =>
    cell_injBound_of_injLe B col (cellRem I g a) hρ0 (hρ a)
  exact cell_drop_cols B col I hI g hg leaf hleaf (fun a x => cellCond I g a (I x)) hs hρ0 hρ' μ hμ

end GwExponent.Algebra
