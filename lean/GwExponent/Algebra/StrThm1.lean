-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrIdent
import GwExponent.Algebra.StrRange

/-!
# Thm 1: structured circuits satisfy (S) with `N_s = 1` (package `StrThm1`)

SPLIT.md Thm 1 in TREE's size form: the masks `strD1`, `strD2` form a split system (`SplitSys`) for the circuit's own gate
spans with constant `1`, at every `b ≥ 8` and every `jhi`. Hence `TreeS C b jhi 1`.

Proof plan. Unfold `SplitSys`; for `kLeaf b ≤ k ≤ jhi` and `x ∈ V_k`: identity `strD_identity`; for `f ∈ Icc b (b+6)`
(`f ≤ k` since `k ≥ 2b + 16`): `isSplit1_strD1` and `strD1_norm` (rewrite `1 ^ 2 * _`, `one_pow`, `one_mul`); for
`f < b`, `k1 ∈ Icc 8 (k - f - 8)`: `isSplit2_strD2` (`f + k1 + 8 ≤ k` by `omega`) and `strD2_norm`.
`str_treeS`: `⟨_, _, str_splitSys …⟩`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem str_splitSys {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b : ℕ} (hb : 8 ≤ b)
    (jhi : ℕ) :
    SplitSys (gateTen C) b jhi 1 (fun k f => strD1 sp b k f) (fun k f k1 => strD2 sp b k f k1) := by
  unfold SplitSys
  intro k hk _ x hx
  have hbk : b < k := by unfold kLeaf at hk; omega
  refine ⟨fun y => strD_identity hS hb hk hx y, fun f hf => ⟨?_, ?_⟩, fun f hf k1 hk1 => ⟨?_, ?_⟩⟩
  · have hf' := Finset.mem_Icc.mp hf
    have hfk : f ≤ k := by unfold kLeaf at hk; omega
    exact isSplit1_strD1 hS hb hk hfk hx
  · have hfk : f ≤ k := by
      have hf' := Finset.mem_Icc.mp hf
      unfold kLeaf at hk; omega
    rw [one_pow, one_mul]
    exact strD1_norm hS hbk hfk hx
  · have hf' := Finset.mem_range.mp hf
    have hk1' := Finset.mem_Icc.mp hk1
    have hk2 : f + k1 + 8 ≤ k := by unfold kLeaf at hk; omega
    exact isSplit2_strD2 hS hb hk hk1'.1 hk2 hx
  · have hf' := Finset.mem_range.mp hf
    have hk1' := Finset.mem_Icc.mp hk1
    have hk2 : f + k1 + 8 ≤ k := by unfold kLeaf at hk; omega
    rw [one_pow, one_mul]
    exact strD2_norm hS hbk (by omega) hx

theorem str_treeS {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b : ℕ} (hb : 8 ≤ b)
    (jhi : ℕ) : TreeS C b jhi 1 := by
  exact ⟨_, _, str_splitSys hS hb jhi⟩

end GwExponent.Algebra
