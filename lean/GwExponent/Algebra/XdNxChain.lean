-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdDefs

/-!
# Xd: the chain map of an arbitrary split rule satisfies Dbar's size hypotheses (package `XdNxChain`)

Source: MSR.md sect. 3, proof of Theorem D, "Chains" ("case 1 has big part size in `[k - b - 6, k - b]`, case 2 has
larger big part `≥ (k - b + 1)/2`, so `|τ_(i+1)| ≥ (|τ_i| - b + 1)/2` and `≥ 8`"); the case-1 step needs
`k ≥ b + 13` (gap noted in SKELETON_REPORT_Dbar sect. 5 item 2), which holds for `k ≥ kLeaf b = 2b + 16`.

Statements.
* `xd_nx_adm`: if `δ (e τ)` is admissible, `e (xdNx e b δ τ) = xdBig (δ (e τ))`.
* `xd_chainOK` (`1 ≤ b`, ANY `δ`): `DbarChainOK (xdNx e b δ) 8 b (kLeaf b)`, i.e. for `|τ| ≥ 2b + 16`:
  `nx τ ⊆ τ`, `|nx τ| < |τ|`, `8 ≤ |nx τ|`, `|τ| + 1 ≤ 2 |nx τ| + b`. This discharges Dbar's `DbarChainOK` for the
  actual split rule (no hypothesis on `δ`; non-admissible data fall back to a subset of size `|τ| - 1`).

Proof plan (about 120 lines).
* `xd_nx_adm`: `unfold xdNx; rw [if_pos h]` (the `classical` instance: use `simp only [xdNx, h, if_true]` or
  `dif`/`if` congruence); then `Finset.map_preimage`-type lemma: `(s.preimage e _).map e = s` when `s ⊆ range e`
  (`Finset.map_preimage`? else `ext x`, `simp`, membership: `x ∈ s → ∃ a, e a = x` because
  `xdBig d ⊆ d.A ∪ d.B ⊆ e τ` by `SrPart` (`hpart.2.2.2 : F ∪ A ∪ B = e τ`) and `Finset.mem_map`).
* `xd_chainOK`: `intro τ hτ`; `by_cases h : SrAdm b (τ.map e) (δ (τ.map e))`.
  - admissible: write `d := δ (τ.map e)`, `M := τ.map e`, `|M| = |τ|` (`Finset.card_map`). From `SrPart`:
    `|F| + |A| + |B| = |M|` (`Finset.card_union_of_disjoint` twice, disjointness from `SrPart`). Using
    `xd_nx_adm`: `nx τ ⊆ τ` iff `e (nx τ) ⊆ e τ` (`Finset.map_subset_map`), and `xdBig d ⊆ M`; `|nx τ| = |xdBig d|`
    (`Finset.card_map` on `xd_nx_adm`). Case 1 (`B = ∅`, `b ≤ |F| ≤ b + 6`): `xdBig d = A` (`|∅| = 0 ≤ |A|`),
    `|A| = |M| - |F|`; with `|M| ≥ 2b + 16`, `b ≥ 1`: `omega` gives all four. Case 2 (`|F| < b`, `|A|, |B| ≥ 8`):
    `xdBig d` is the larger of `A`, `B` (`split_ifs`), so `2 |xdBig d| ≥ |A| + |B| = |M| - |F| ≥ |M| - b + 1`,
    `|xdBig d| ≤ |M| - 8 < |M|`, `≥ 8`: `omega`.
  - not admissible: `nx τ = t` with `t ⊆ τ`, `|t| = |τ| - 1` (`Exists.choose_spec`); `omega` with `|τ| ≥ 18`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

omit [Fintype ι] in
/-- The larger child of a split of `M` is a subset of `M`. -/
theorem xdBig_subset_of_part {M : Finset ι} {d : SrDatum ι} (hM : SrPart M d) : xdBig d ⊆ M := by
  obtain ⟨-, -, -, hU⟩ := hM
  unfold xdBig
  split_ifs
  · intro x hx
    rw [← hU]
    simp [hx]
  · intro x hx
    rw [← hU]
    simp [hx]

omit [Fintype ι] in
/-- The three parts of a split of `M` have sizes adding up to `|M|`. -/
theorem srPart_card_eq {M : Finset ι} {d : SrDatum ι} (hM : SrPart M d) :
    M.card = d.F.card + d.A.card + d.B.card := by
  obtain ⟨h1, h2, h3, hU⟩ := hM
  rw [← hU, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h2, h3⟩),
    Finset.card_union_of_disjoint h1]

omit [Fintype ι] in
/-- Size facts of the chain map in the admissible case, for `|M| ≥ 2b + 16`. -/
theorem xd_chain_adm {b : ℕ} (hb : 1 ≤ b) {M : Finset ι} {d : SrDatum ι}
    (hM : 2 * b + 16 ≤ M.card) (h : SrAdm b M d) :
    8 ≤ (xdBig d).card ∧ (xdBig d).card < M.card ∧ M.card + 1 ≤ 2 * (xdBig d).card + b := by
  have hcard := srPart_card_eq h.1
  obtain ⟨-, hcase⟩ := h
  rcases hcase with ⟨hB, hF1, hF2⟩ | ⟨hF, hA, hB⟩
  · -- case 1: no second child, the big child is the first one
    have hxd : xdBig d = d.A := by
      unfold xdBig
      rw [if_pos (by rw [hB, Finset.card_empty]; exact Nat.zero_le _)]
    rw [hB, Finset.card_empty] at hcard
    rw [hxd]
    omega
  · -- case 2: both children are big, the larger one is at least half of the non-free letters
    unfold xdBig
    split_ifs with hc
    · refine ⟨?_, ?_, ?_⟩ <;> omega
    · refine ⟨?_, ?_, ?_⟩ <;> omega

theorem xd_nx_adm (e : DLet J ↪ ι) (b : ℕ) (δ : Finset ι → SrDatum ι) (τ : Finset (DLet J))
    (h : SrAdm b (τ.map e) (δ (τ.map e))) :
    (xdNx e b δ τ).map e = xdBig (δ (τ.map e)) := by
  unfold xdNx
  rw [if_pos h]
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact Finset.mem_preimage.mp ha
  · intro hx
    obtain ⟨a, _, hax⟩ := Finset.mem_map.mp (xdBig_subset_of_part h.1 hx)
    refine ⟨a, Finset.mem_preimage.mpr ?_, hax⟩
    rw [hax]
    exact hx

theorem xd_chainOK (e : DLet J ↪ ι) {b : ℕ} (hb : 1 ≤ b) (δ : Finset ι → SrDatum ι) :
    DbarChainOK (xdNx e b δ) 8 b (kLeaf b) := by
  unfold DbarChainOK
  intro τ hτ
  unfold kLeaf at hτ
  by_cases h : SrAdm b (τ.map e) (δ (τ.map e))
  · have hM : 2 * b + 16 ≤ (τ.map e).card := by
      rw [Finset.card_map]
      exact hτ
    obtain ⟨h8, hlt, hfit⟩ := xd_chain_adm hb hM h
    rw [Finset.card_map] at hlt hfit
    have hnx := xd_nx_adm e b δ τ h
    have hcard : (xdNx e b δ τ).card = (xdBig (δ (τ.map e))).card := by
      rw [← Finset.card_map e, hnx]
    have hsub : xdNx e b δ τ ⊆ τ := by
      apply Finset.map_subset_map.mp
      rw [hnx]
      exact xdBig_subset_of_part h.1
    exact ⟨hsub, by omega, by omega, by omega⟩
  · have hcard : (xdNx e b δ τ).card = τ.card - 1 := by
      unfold xdNx
      rw [if_neg h]
      exact (Finset.exists_subset_card_eq (Nat.sub_le τ.card 1)).choose_spec.2
    have hsub : xdNx e b δ τ ⊆ τ := by
      unfold xdNx
      rw [if_neg h]
      exact (Finset.exists_subset_card_eq (Nat.sub_le τ.card 1)).choose_spec.1
    exact ⟨hsub, by omega, by omega, by omega⟩

end GwExponent.Algebra
