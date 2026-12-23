-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrDefs

/-!
# The δ-closure is the least closed family containing the generators (package `SrClosure`)

Source: BLOCKSYS.md sect. 2, Definition (δ-closure). `srClosure δ b jhi Q = sInf S` with
`S = {U | (∀ j ∈ [8, jhi], Q j ∈ U j) ∧ SrClosed δ b jhi U}` in the complete lattice
`(k : ℕ) → Submodule ℝ ((Fin k → ι) → ℝ)` (Pi of complete lattices).

Statements.
* `mem_srClosure_iff`: `x ∈ srClosure δ b jhi Q k ↔ ∀ U ∈ S, x ∈ U k`.
* `srClosure_gen`: every generator `Q j` (`8 ≤ j ≤ jhi`) lies in the closure.
* `srClosure_closed`: the closure is closed (`SrClosed`).
* `srClosure_le`: the closure lies below every closed family containing the generators.

Proof plan.
* `mem_srClosure_iff`: `unfold srClosure`; `sInf_apply` for Pi types (`(sInf S) k = ⨅ U : S, U.1 k`, holds by
  `rfl`/`Pi.sInf_apply`), then `Submodule.mem_iInf` and `Subtype.forall`. If the rewrite is awkward:
  `show x ∈ ⨅ U : S, (U : (k : ℕ) → Submodule ℝ _) k`; `simp [Submodule.mem_iInf]`.
* `srClosure_gen`: by `mem_srClosure_iff`, `fun U hU => hU.1 j hj`.
* `srClosure_closed`: unfold `SrClosed`; given `x ∈ closure k`, each slice lies in `U k'` for every `U ∈ S`
  (apply `hU.2 k hk hkj x (… x ∈ U k …)` with the membership from `mem_srClosure_iff`), then
  `mem_srClosure_iff` backwards. Two conjuncts, both by the same pattern; no linear algebra.
* `srClosure_le`: `intro k x hx; exact (mem_srClosure_iff.1 hx) U ⟨hQ, hU⟩`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mem_srClosure_iff {δ : Finset ι → SrDatum ι} {b jhi : ℕ} {Q : (j : ℕ) → (Fin j → ι) → ℝ} {k : ℕ}
    {x : (Fin k → ι) → ℝ} :
    x ∈ srClosure δ b jhi Q k ↔
      ∀ U : (k : ℕ) → Submodule ℝ ((Fin k → ι) → ℝ),
        (∀ j ∈ Icc 8 jhi, Q j ∈ U j) → SrClosed δ b jhi U → x ∈ U k := by
  unfold srClosure
  -- membership in the `k`-th slice of an infimum of families
  have key : ∀ (S : Set ((k : ℕ) → Submodule ℝ ((Fin k → ι) → ℝ))),
      x ∈ sInf S k ↔ ∀ U ∈ S, x ∈ U k := fun S => by
    rw [sInf_apply_eq_sInf_image, Submodule.mem_sInf]
    exact Set.forall_mem_image
  rw [key]
  constructor
  · intro h U hgen hcl
    exact h U ⟨hgen, hcl⟩
  · intro h U hU
    exact h U hU.1 hU.2

theorem srClosure_gen (δ : Finset ι → SrDatum ι) (b jhi : ℕ) (Q : (j : ℕ) → (Fin j → ι) → ℝ) :
    ∀ j ∈ Icc 8 jhi, Q j ∈ srClosure δ b jhi Q j := by
  intro j hj
  rw [mem_srClosure_iff]
  intro U hgen _
  exact hgen j hj

theorem srClosure_closed (δ : Finset ι → SrDatum ι) (b jhi : ℕ) (Q : (j : ℕ) → (Fin j → ι) → ℝ) :
    SrClosed δ b jhi (srClosure δ b jhi Q) := by
  unfold SrClosed
  intro k hk1 hk2 x hx
  rw [mem_srClosure_iff] at hx
  constructor
  · intro f hf h u
    rw [mem_srClosure_iff]
    intro U hgen hcl
    exact (hcl k hk1 hk2 x (hx U hgen hcl)).1 f hf h u
  · intro f hf k1 hk1' h u
    constructor
    · intro v2
      rw [mem_srClosure_iff]
      intro U hgen hcl
      exact (hcl k hk1 hk2 x (hx U hgen hcl)).2 f hf k1 hk1' h u |>.1 v2
    · intro v1
      rw [mem_srClosure_iff]
      intro U hgen hcl
      exact (hcl k hk1 hk2 x (hx U hgen hcl)).2 f hf k1 hk1' h u |>.2 v1

theorem srClosure_le {δ : Finset ι → SrDatum ι} {b jhi : ℕ} {Q : (j : ℕ) → (Fin j → ι) → ℝ}
    {U : (k : ℕ) → Submodule ℝ ((Fin k → ι) → ℝ)} (hQ : ∀ j ∈ Icc 8 jhi, Q j ∈ U j)
    (hU : SrClosed δ b jhi U) : ∀ k, srClosure δ b jhi Q k ≤ U k := by
  intro k x hx
  exact (mem_srClosure_iff.1 hx) U hQ hU

end GwExponent.Algebra
