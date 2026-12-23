-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs

/-!
# Unit weight recovers Spine's chains (package `SpXWOne`)

With `wt ≡ 1`, `wsum = card`, so `spIW 1 = spI`, `chainTermW 1 = chainTerm`, `chainsW 1 = chains`. Used for the
reduction of (N_X) to MLS's (N) (SpXNReduce).

Proof plan. `wsum_one`: `Finset.sum_const`, `smul_eq_mul`, `mul_one`. Then `spIW (fun _ => 1) = spI j` by
structure extensionality (`Interp.mk.injEq` or `cases`), `funext` through `spMulW`/`spStopW` with `wsum_one`
(`simp only [spMulW, spMul, spStopW, spStop, wsum_one]`). `chainsFromW` by induction on `d`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

theorem wsum_one (S : Finset (Fin j)) : wsum (fun _ => 1) S = S.card := by
  simp [wsum]

theorem spIW_one : (spIW (ι := ι) (fun _ : Fin j => 1)) = spI j := by
  have hmul : spMulW (ι := ι) (fun _ : Fin j => 1) = spMul := by
    funext p q
    simp only [spMulW, spMul, spStopW, spStop, wsum_one]
    rfl
  simp only [spIW, spI, hmul]

theorem chainTermW_one (C : Circuit ι) (c : List (Finset (Fin j))) :
    chainTermW (fun _ => 1) C c = chainTerm C c := by
  unfold chainTermW chainTerm
  rw [spIW_one, wsum_one, Finset.card_univ, Fintype.card_fin]

/-- Unit-weight chains of every depth, below every row set and threshold (induction on the depth). -/
private theorem chainsFromW_unit (d n0 : ℕ) (U : Finset (Fin j)) :
    chainsFromW (fun _ : Fin j => 1) d n0 U = chainsFrom d n0 U := by
  induction d generalizing n0 U with
  | zero => simp only [chainsFromW, chainsFrom]
  | succ d ih => simp only [chainsFromW, chainsFrom, wsum_one, ih]

theorem chainsW_one (d : ℕ) : chainsW (fun _ : Fin j => 1) d = chains j d := by
  unfold chainsW chains
  rw [wsum_one, Finset.card_univ, Fintype.card_fin, chainsFromW_unit]

end GwExponent.Algebra
