-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrDefs

/-!
# The colour-halving rule is admissible (package `FrCpRule`)

Source: BLOCKSYS.md sect. 3, Prop 3 (b) proof: "Let delta_k(M) be the case-2 datum that splits T(M) into its
ceil(k/2) smallest colours and the rest, with F' = ∅. This is admissible."

Statement. `1 ≤ b`, `IsSrRule b jhi δ0` ⇒ `IsSrRule b jhi (cpRule col δ0)`.

Proof plan. `intro M h1 h2; unfold cpRule; split_ifs with hc`.
* Halving branch: `SrAdm b M ⟨∅, A, M \ A⟩` with `A = cpFirst col M ⊆ M` (`Finset.filter_subset`). `SrPart`:
  `disjoint_empty_left` (twice), `disjoint_sdiff`; `∅ ∪ A ∪ (M \ A) = M` (`empty_union`,
  `Finset.union_sdiff_of_subset`). Right disjunct: `card ∅ = 0 < b`, `8 ≤ |A|`, `8 ≤ |M \ A|` from `hc`.
* Fallback branch: `δ0` is admissible (`hδ0 M h1 h2`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cpRule_adm (col : ι → ℕ) {δ0 : Finset ι → SrDatum ι} {b jhi : ℕ} (hb : 1 ≤ b)
    (hδ0 : IsSrRule b jhi δ0) : IsSrRule b jhi (cpRule col δ0) := by
  intro M h1 h2
  unfold cpRule
  split_ifs with hc
  · have hsub : cpFirst col M ⊆ M := filter_subset _ _
    refine ⟨⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_sdiff, ?_⟩,
      Or.inr ⟨?_, hc.1, hc.2⟩⟩
    · rw [empty_union]
      exact Finset.union_sdiff_of_subset hsub
    · rw [Finset.card_empty]
      omega
  · exact hδ0 M h1 h2

end GwExponent.Algebra
