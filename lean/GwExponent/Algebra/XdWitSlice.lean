-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdBlockAlg

/-!
# Xd: a witness passes through a slice (package `XdWitSlice`)

Source: MSR.md sect. 3, Lemma 3.1: "D_π is a coordinate projection onto letter sets, so it preserves homogeneity.
Contracting with `e_C` maps weight `ω` to `ω - w(C)`", and (b) "the coefficient of `τ_K` in the result is ... `g_τ ≠ 0`".

Statement (`xd_wit_slice`). Let `XdWit δ b jhi Q e k τ` hold through the set function `G`, i.e. we are given
`|τ| = k`, `G(e τ) ≠ 0`, and every nonzero `G(S)` with `|S| = k` is `XdHom e (dbarBlock τ)`. Let `e τ = X ∪ e τ'`
with `X ⊥ e τ'`, and let `g' ∈ srClosure δ b jhi Q k'` (`k' = |τ'|`) be of set form `G'` with
`G'(e τ') ≠ 0` and `G'(S) ≠ 0 ⇒ X ⊥ S ∧ G(X ∪ S) ≠ 0`. Then `XdWit δ b jhi Q e k' τ'`.

Proof plan (about 120 lines).
* `refine ⟨hk, g', hg', G', hform, h0, ?_⟩`. Fix `S` with `|S| = k'` and `G' S ≠ 0`; `hsupp` gives `X ⊥ S` and
  `G (X ∪ S) ≠ 0`. Cardinalities: `|X ∪ S| = |X| + |S| = |X| + |τ'| = |e τ| = |τ| = k`
  (`Finset.card_union_of_disjoint`, `Finset.card_map`, `hX`). So `hhom (X ∪ S)` gives `τ''` with
  `X ∪ S = e τ''`, `XdPM τ''`, `dbarBlock τ'' = dbarBlock τ`.
* `τ` itself is a partial matching: `hhom (e τ)` (card `k` by `Finset.card_map`, value `hG0`) gives `τ₀` with
  `e τ = e τ₀`, so `τ₀ = τ` (`Finset.map_inj`).
* Pull back: `Xd := X.preimage e _`, `Sd := S.preimage e _` (`Finset.preimage`, `e.injective.injOn`). Since
  `X ∪ S = e τ''` and `X ⊆ e τ = e (Xd ∪ τ')`, both `X` and `S` lie in the range of `e`, so `X = e Xd`, `S = e Sd`
  (`ext`, `Finset.mem_map`, `Finset.mem_preimage`). Then `τ'' = Xd ∪ Sd` and `τ = Xd ∪ τ'` (`Finset.map_inj`,
  `Finset.map_union`), `Xd ⊥ Sd`, `Xd ⊥ τ'` (`Finset.disjoint_map`-style).
* Conclude `XdHom e (dbarBlock τ') S` with witness `Sd`: `S = e Sd`; `XdPM Sd` by `xd_pm_sub` (`Sd ⊆ τ''`);
  `dbarBlock Sd = dbarBlock τ'` by `xd_block_cancel` with `X := Xd`, `S := Sd`, `A := τ'`
  (`XdPM (Xd ∪ τ') = XdPM τ`, the weights agree: `dbarBlock (Xd ∪ Sd) = dbarBlock τ'' = dbarBlock τ = dbarBlock (Xd ∪ τ')`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_wit_slice {δ : Finset ι → SrDatum ι} {b jhi : ℕ} {Q : (j : ℕ) → (Fin j → ι) → ℝ}
    {e : DLet J ↪ ι} {k k' : ℕ} {τ τ' : Finset (DLet J)} {X : Finset ι} {G G' : Finset ι → ℝ}
    (hτk : τ.card = k) (hG0 : G (τ.map e) ≠ 0)
    (hhom : ∀ S : Finset ι, S.card = k → G S ≠ 0 → XdHom e (dbarBlock τ) S)
    (hX : τ.map e = X ∪ τ'.map e) (hXd : Disjoint X (τ'.map e))
    (hk : τ'.card = k') {g' : (Fin k' → ι) → ℝ} (hg' : g' ∈ srClosure δ b jhi Q k')
    (hform : SetForm g' G') (h0 : G' (τ'.map e) ≠ 0)
    (hsupp : ∀ S : Finset ι, G' S ≠ 0 → Disjoint X S ∧ G (X ∪ S) ≠ 0) :
    XdWit δ b jhi Q e k' τ' := by
  refine ⟨hk, g', hg', G', hform, h0, ?_⟩
  intro S hS hGS
  obtain ⟨hdisj, hGX⟩ := hsupp S hGS
  -- cardinalities: `|X| + |τ'| = |τ| = k`, hence `|X ∪ S| = k`
  have hτmap : (τ.map e).card = k := by rw [card_map, hτk]
  have hcardX : X.card + k' = k := by
    have h2 : (τ.map e).card = X.card + (τ'.map e).card := by
      rw [hX, card_union_of_disjoint hXd]
    rw [card_map, card_map, hk, hτk] at h2
    omega
  have hcardXS : (X ∪ S).card = k := by
    rw [card_union_of_disjoint hdisj, hS]
    omega
  -- the partial matching `τ''` of `X ∪ S`, and `τ` itself as a partial matching
  obtain ⟨τ'', hτ''map, hτ''pm, hτ''blk⟩ := hhom (X ∪ S) hcardXS hGX
  obtain ⟨τ₀, hτ₀map, hτ₀pm, hτ₀blk⟩ := hhom (τ.map e) hτmap hG0
  have hτ₀eq : τ₀ = τ := (map_inj.1 hτ₀map).symm
  rw [hτ₀eq] at hτ₀pm hτ₀blk
  -- pull back along `e`
  set Xd : Finset (DLet J) := X.preimage e e.injective.injOn with hXd_def
  set Sd : Finset (DLet J) := S.preimage e e.injective.injOn with hSd_def
  have hmemU : ∀ l, e l ∈ X ∪ S ↔ l ∈ τ'' := fun l => by
    rw [hτ''map]
    simp
  have hXSd : Xd ∪ Sd = τ'' := by
    ext l
    rw [mem_union, hXd_def, hSd_def, mem_preimage, mem_preimage, ← mem_union, hmemU]
  have hXτ : Xd ∪ τ' = τ := by
    ext l
    rw [mem_union, hXd_def, mem_preimage]
    have hl : l ∈ τ ↔ e l ∈ τ.map e := by simp
    rw [hl, hX, mem_union, mem_map]
    simp
  have hXSdisj : Disjoint Xd Sd := by
    refine Finset.disjoint_left.2 fun l hl hl' => ?_
    rw [hXd_def, mem_preimage] at hl
    rw [hSd_def, mem_preimage] at hl'
    exact Finset.disjoint_left.1 hdisj hl hl'
  have hXτdisj : Disjoint Xd τ' := by
    refine Finset.disjoint_left.2 fun l hl hl' => ?_
    rw [hXd_def, mem_preimage] at hl
    exact Finset.disjoint_left.1 hXd hl (mem_map_of_mem e hl')
  -- `S = e Sd`, and `Sd` is a partial matching inside `τ''`
  have hSmap : S = Sd.map e := by
    ext x
    rw [mem_map]
    constructor
    · intro hx
      have hx' : x ∈ τ''.map e := hτ''map ▸ mem_union_right _ hx
      obtain ⟨l, hl, rfl⟩ := mem_map.1 hx'
      exact ⟨l, (hSd_def ▸ mem_preimage.2 (by simpa using hx)), rfl⟩
    · rintro ⟨l, hl, rfl⟩
      rw [hSd_def, mem_preimage] at hl
      exact hl
  have hSdsub : Sd ⊆ τ'' := by
    intro l hl
    rw [← hmemU]
    have : e l ∈ S := by rw [hSd_def, mem_preimage] at hl; exact hl
    exact mem_union_right _ this
  have hSdpm : XdPM Sd := xd_pm_sub hτ''pm (by rw [← hXSd]; exact subset_union_right)
  have hβ : dbarBlock Sd = dbarBlock τ' :=
    xd_block_cancel (hXSd ▸ hτ''pm) (hXτ ▸ hτ₀pm) hXSdisj hXτdisj
      (by rw [hXSd, hXτ, hτ''blk, hτ₀blk])
  exact ⟨Sd, hSmap, xd_pm_sub hτ''pm hSdsub, hβ⟩

end GwExponent.Algebra
