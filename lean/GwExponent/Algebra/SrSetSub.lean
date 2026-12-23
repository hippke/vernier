-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrClosure
import GwExponent.Algebra.SrSlice

/-!
# Closure members are symmetric with distinct letters (package `SrSetSub`)

Source: BLOCKSYS.md sect. 2, Thm 2 proof, first bullet; `P_j` has both properties (TREE sect. 1; here
`walshT f j` is of set form by definition, so H1 is not needed).

Statements.
* `walshT_setSub`: `walshT f j ∈ setSub j` (set function `walsh f`).
* `srClosure_le_setSub`: if every generator `Q j` (`8 ≤ j ≤ jhi`) is of set form, every closure space is.

Proof plan.
* `walshT_setSub`: `⟨walsh f, fun w => rfl⟩` (unfold `SetForm`, `walshT`).
* `srClosure_le_setSub`: apply `srClosure_le` to `U k := srClosure δ b jhi Q k ⊓ setSub k` and project
  (`inf_le_right`). Generators: `srClosure_gen` and `hQ` (`Submodule.mem_inf`). Closedness: for `x ∈ U k` the
  slices lie in the closure by `srClosure_closed` and in `setSub` by `srSlice1_set` (with `k1 = k - f`;
  `srD1 δ k f = srMask δ k f (k - f)` by `rfl`), `srSliceA_set`, `srSliceB_set` (`srD2 = srMask`, `rfl`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The degree-`j` Walsh tensor is of set form, with set function `walsh f`. -/
theorem walshT_setSub (f : (ι → Bool) → ℝ) (j : ℕ) : walshT f j ∈ setSub j := by
  exact ⟨walsh f, fun _ => rfl⟩

theorem srClosure_le_setSub {δ : Finset ι → SrDatum ι} {b jhi : ℕ} {Q : (j : ℕ) → (Fin j → ι) → ℝ}
    (hQ : ∀ j ∈ Icc 8 jhi, Q j ∈ setSub j) : ∀ k, srClosure δ b jhi Q k ≤ setSub k := by
  -- The family `U k := closure k ⊓ setSub k` is closed: every slice of a member lies in the closure
  -- (`srClosure_closed`) and in `setSub` (the slice lemmas of `SrSlice`).
  have hU : SrClosed δ b jhi (fun k => srClosure δ b jhi Q k ⊓ setSub k) := by
    intro k hk1 hk2 x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨hxc, hxs⟩ := hx
    have hcl := srClosure_closed δ b jhi Q k hk1 hk2 x hxc
    constructor
    · intro f hf h u
      rw [Submodule.mem_inf]
      exact ⟨(hcl.1 f hf h u), srSlice1_set δ h hxs u⟩
    · intro f hf k1 hk1' h u
      constructor
      · intro v2
        rw [Submodule.mem_inf]
        exact ⟨(hcl.2 f hf k1 hk1' h u).1 v2, srSliceA_set δ h hxs u v2⟩
      · intro v1
        rw [Submodule.mem_inf]
        exact ⟨(hcl.2 f hf k1 hk1' h u).2 v1, srSliceB_set δ h hxs u v1⟩
  have hgen : ∀ j ∈ Icc 8 jhi, Q j ∈ (fun k => srClosure δ b jhi Q k ⊓ setSub k) j := fun j hj =>
    Submodule.mem_inf.2 ⟨srClosure_gen δ b jhi Q j hj, hQ j hj⟩
  intro k
  exact le_trans (srClosure_le hgen hU k) inf_le_right

end GwExponent.Algebra
