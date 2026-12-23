-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeDefs

/-!
# A circuit reads at most `2 · size + 1` variables (package `XeVars`)

Statements (any finite letter type).
* `card_opdVars_le o`: `(opdVars o).card ≤ 1`; `card_gateVars_le g`: `(gateVars g).card ≤ 2`.
* `card_varsOf_le C`: `(varsOf C).card ≤ 2 · size C + 1`.
* `gateVars_subset_varsOf C g hg`: `g ∈ C.gates → gateVars g ⊆ varsOf C`.
* `cubeFn_depOn_varsOf C`: the cube function depends only on the variables in `varsOf C` (`DepOn`, CutDefs).

Source: elementary (fan-in 2: each gate reads at most two variables). Used for the trivial lower bound (`XeTrivial`).

Proof plan.
* `card_opdVars_le`: `cases o <;> simp [opdVars]`. `card_gateVars_le`: `cases g` and
  `(card_union_le _ _).trans (by have := card_opdVars_le a; have := card_opdVars_le b; omega)`.
* Auxiliary `card_foldr_le (gs : List (Gate ι)) : (gs.foldr (fun g s => gateVars g ∪ s) ∅).card ≤ 2 * gs.length`:
  induction on `gs`; `List.foldr_cons`, `card_union_le`, `card_gateVars_le`, `List.length_cons`, `omega`.
* `card_varsOf_le`: `unfold varsOf Circuit.size`; `card_union_le`, `card_opdVars_le`, `card_foldr_le`, `omega`.
* Auxiliary `mem_foldr (gs) (g ∈ gs) : gateVars g ⊆ gs.foldr ...`: induction on `gs` (`List.mem_cons`,
  `subset_union_left`, `subset_union_right` composed with the induction hypothesis).
  `gateVars_subset_varsOf`: `mem_foldr` then `subset_union_right`.
* `cubeFn_depOn_varsOf`: `intro x x' hxx'`; put `y = fun i => sgn (x i)`, `y' = fun i => sgn (x' i)`.
  1. operands: `∀ vs o, opdVars o ⊆ varsOf C → (realI y).opd vs o = (realI y').opd vs o` (`cases o`; `var i`:
     `i ∈ varsOf C` so `x i = x' i` by `hxx'`, `simp [Interp.opd, realI, this]`; `const`, `gate`: `rfl`).
  2. prefixes: `∀ t, (realI y).pre C.gates t = (realI y').pre C.gates t` by induction on `t`
     (`Interp.pre`; rewrite with the hypothesis; `cases hg : C.gates[t]?`; `none`: `rfl`; `some g`:
     `g ∈ C.gates` (`List.mem_of_getElem?`), `cases g` with `Interp.step` and step 1 for both operands
     (`gateVars_subset_varsOf` and `subset_union_left`/`subset_union_right`)).
  3. `cubeFn C x = (realI y).run C` (`unfold cubeFn evalR`); `Interp.run` reads the output operand at
     `pre C.gates C.gates.length`; rewrite with step 2, then step 1 with `opdVars C.out ⊆ varsOf C`
     (`subset_union_left`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An operand reads at most one variable. -/
theorem card_opdVars_le (o : Opd ι) : (opdVars o).card ≤ 1 := by
  cases o with
  | var i => simp [opdVars]
  | const c => simp [opdVars]
  | gate k => simp [opdVars]

/-- A gate reads at most two variables (fan-in 2). -/
theorem card_gateVars_le (g : Gate ι) : (gateVars g).card ≤ 2 := by
  cases g with
  | add a b =>
    show (opdVars a ∪ opdVars b).card ≤ 2
    have h1 := card_union_le (opdVars a) (opdVars b)
    have ha := card_opdVars_le a
    have hb := card_opdVars_le b
    omega
  | mul a b =>
    show (opdVars a ∪ opdVars b).card ≤ 2
    have h1 := card_union_le (opdVars a) (opdVars b)
    have ha := card_opdVars_le a
    have hb := card_opdVars_le b
    omega

/-- The variables read by a list of gates: at most two per gate. -/
private theorem card_foldr_le (gs : List (Gate ι)) :
    (gs.foldr (fun g s => gateVars g ∪ s) ∅).card ≤ 2 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldr_cons, List.length_cons]
    have h1 := card_union_le (gateVars g) (gs.foldr (fun g s => gateVars g ∪ s) ∅)
    have h2 := card_gateVars_le g
    omega

/-- Circuit size bound: at most `2 · size + 1` variables occur in a circuit. -/
theorem card_varsOf_le (C : Circuit ι) : (varsOf C).card ≤ 2 * C.size + 1 := by
  unfold varsOf Circuit.size
  have h1 := card_union_le (opdVars C.out) (C.gates.foldr (fun g s => gateVars g ∪ s) ∅)
  have h2 := card_opdVars_le C.out
  have h3 := card_foldr_le C.gates
  omega

/-- Every gate of a list is contained in the variables read by the list. -/
private theorem gateVars_sub_foldr (gs : List (Gate ι)) (g : Gate ι) (hg : g ∈ gs) :
    gateVars g ⊆ gs.foldr (fun g s => gateVars g ∪ s) ∅ := by
  induction gs with
  | nil => simp at hg
  | cons g' gs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 hg with h | h
    · subst h
      exact fun z hz => Finset.mem_union_left _ hz
    · exact (ih h).trans (fun z hz => Finset.mem_union_right _ hz)

theorem gateVars_subset_varsOf (C : Circuit ι) (g : Gate ι) (hg : g ∈ C.gates) : gateVars g ⊆ varsOf C := by
  unfold varsOf
  exact (gateVars_sub_foldr C.gates g hg).trans (fun z hz => Finset.mem_union_right _ hz)

/-- Two real assignments that agree on the variables of a circuit give the same circuit output. -/
private theorem run_congr (C : Circuit ι) (y y' : ι → ℝ) (hyy : ∀ i ∈ varsOf C, y i = y' i) :
    (realI y).run C = (realI y').run C := by
  have hopd : ∀ (vs : List ℝ) (o : Opd ι), opdVars o ⊆ varsOf C →
      (realI y).opd vs o = (realI y').opd vs o := by
    intro vs o ho
    cases o with
    | var i => exact hyy i (ho (by simp [opdVars]))
    | const c => rfl
    | gate k => rfl
  have hstep : ∀ (vs : List ℝ) (g : Gate ι), gateVars g ⊆ varsOf C →
      (realI y).step vs g = (realI y').step vs g := by
    intro vs g hg
    cases g with
    | add a b =>
      have ha : opdVars a ⊆ varsOf C := fun z hz => hg (by simp [gateVars, hz])
      have hb : opdVars b ⊆ varsOf C := fun z hz => hg (by simp [gateVars, hz])
      show (realI y).add ((realI y).opd vs a) ((realI y).opd vs b)
        = (realI y').add ((realI y').opd vs a) ((realI y').opd vs b)
      rw [hopd vs a ha, hopd vs b hb]
      rfl
    | mul a b =>
      have ha : opdVars a ⊆ varsOf C := fun z hz => hg (by simp [gateVars, hz])
      have hb : opdVars b ⊆ varsOf C := fun z hz => hg (by simp [gateVars, hz])
      show (realI y).mul ((realI y).opd vs a) ((realI y).opd vs b)
        = (realI y').mul ((realI y').opd vs a) ((realI y').opd vs b)
      rw [hopd vs a ha, hopd vs b hb]
      rfl
  have hpre : ∀ t : ℕ, (realI y).pre C.gates t = (realI y').pre C.gates t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Interp.pre]
      rw [ih]
      congr 1
      cases hgt : C.gates[t]? with
      | none => rfl
      | some g =>
        dsimp only
        congr 1
        have hgm : g ∈ C.gates := List.mem_of_getElem? hgt
        exact hstep _ g (gateVars_subset_varsOf C g hgm)
  have hout : opdVars C.out ⊆ varsOf C := by
    unfold varsOf
    exact fun z hz => Finset.mem_union_left _ hz
  unfold Interp.run
  rw [hpre]
  exact hopd _ _ hout

theorem cubeFn_depOn_varsOf (C : Circuit ι) : DepOn (varsOf C) (cubeFn C) := by
  intro x x' hxx'
  have hyy : ∀ i ∈ varsOf C, sgn (x i) = sgn (x' i) := fun i hi => by rw [hxx' i hi]
  exact run_congr C _ _ hyy

end GwExponent.Algebra
