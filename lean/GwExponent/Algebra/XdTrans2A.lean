-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdSliceEval
import GwExponent.Algebra.XdWitSlice
import GwExponent.Algebra.SrClosure

/-!
# Xd: transfer of a witness to the first child of a case-2 datum (package `XdTrans2A`)

Source: MSR.md sect. 3, Lemma 3.1 (b) for a case-2 datum `δ(τ) = (C_F; τ_K, C_2)` (`|F| < b`, two big parts of
size `≥ 8`), in Sr's size form: the second conjunct of `SrClosed`, slice in the FIRST child `v1` at fixed free word
`u` and fixed second-child word `v2`.

Statement (`xd_trans_case2A`). Let `M = e τ`, `d = δ M` with `SrPart M d`, `|d.F| < b`, `8 ≤ |d.A|`, `8 ≤ |d.B|`,
`kLeaf b ≤ k ≤ jhi`, `XdWit δ b jhi Q e k τ`, and `e τ' = d.A`. Then `XdWit δ b jhi Q e |τ'| τ'`.

Proof plan (about 100 lines).
* `obtain ⟨hτk, g, hg, G, hform, hG0, hhom⟩ := hw`. Put `F := d.F`, `f := |F|`, `k1 := |d.A| = |τ'|`,
  `k2 := |d.B|`. From `SrPart`: `M = F ∪ d.A ∪ d.B` pairwise disjoint, so `k = f + k1 + k2`, hence
  `k1 ∈ Icc 8 (k - f - 8)` and `k - f - k1 = k2` (`omega`).
* `obtain ⟨u, hu, hui⟩ := xd_enum F rfl`; `obtain ⟨v2, hv2, hv2i⟩ := xd_enum d.B (by omega : |d.B| = k - f - k1)`.
* `have hsl := ((srClosure_closed δ b jhi Q k h1 h2 g hg).2 f (mem_range.2 hF) k1 hk1
    (by omega : f + (k1 + (k - f - k1)) = k) u).1 v2`: the slice
  `s v1 := srD2 δ k f k1 g (catW _ u (Fin.append v1 v2))` lies in `srClosure δ b jhi Q k1`.
* Apply `xd_wit_slice` with `X := F ∪ d.B`, `k' := k1`, `g' := s`, and
  `G' S := if Disjoint F (S ∪ d.B) ∧ Disjoint S d.B ∧ δ (F ∪ (S ∪ d.B)) = ⟨F, S, d.B⟩ then G (F ∪ (S ∪ d.B)) else 0`.
  - `SetForm s G'`: `srD2 = srMask` (`rfl`), `xd_mask_cat2_eval δ _ hform u v1 v2`, `rw [hui, hv2i]`,
    `by_cases hv1 : Function.Injective v1`, `simp [hu, hv1, hv2]`.
  - `hX : M = (F ∪ d.B) ∪ e τ'`, `hXd` from `SrPart` (`Finset.union_comm`, `Finset.union_assoc`, `disjoint_union_left`).
  - `h0`: at `S = d.A` the condition holds (`δ (F ∪ (d.A ∪ d.B)) = δ M = ⟨F, d.A, d.B⟩`, structure eta), and
    `G (F ∪ (d.A ∪ d.B)) = G M ≠ 0`.
  - `hsupp`: nonzero forces the condition; `F ∪ (S ∪ d.B) = (F ∪ d.B) ∪ S` (`ext; simp; tauto`) and
    `Disjoint (F ∪ d.B) S` from the two disjointness conjuncts.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_trans_case2A {δ : Finset ι → SrDatum ι} {b jhi : ℕ} {Q : (j : ℕ) → (Fin j → ι) → ℝ}
    {e : DLet J ↪ ι} {k : ℕ} {τ τ' : Finset (DLet J)}
    (h1 : kLeaf b ≤ k) (h2 : k ≤ jhi) (hw : XdWit δ b jhi Q e k τ)
    (hpart : SrPart (τ.map e) (δ (τ.map e))) (hF : (δ (τ.map e)).F.card < b)
    (hA : 8 ≤ (δ (τ.map e)).A.card) (hB : 8 ≤ (δ (τ.map e)).B.card)
    (hτ' : τ'.map e = (δ (τ.map e)).A) :
    XdWit δ b jhi Q e τ'.card τ' := by
  classical
  obtain ⟨hτk, g, hg, G, hgG, hG0, hhom⟩ := hw
  set d := δ (τ.map e) with hd
  obtain ⟨p1, p2, p3, p4⟩ := hpart
  -- the card of the letter set splits as `|F| + |A| + |B| = k`
  have hcard : d.F.card + (d.A.card + d.B.card) = k := by
    have e1 : (d.F ∪ d.A ∪ d.B).card = (d.F ∪ d.A).card + d.B.card :=
      card_union_of_disjoint (disjoint_union_left.mpr ⟨p2, p3⟩)
    have e2 : (d.F ∪ d.A).card = d.F.card + d.A.card := card_union_of_disjoint p1
    have e3 : (τ.map e).card = k := by rw [card_map, hτk]
    rw [p4, e3] at e1
    omega
  have hδ : δ (d.F ∪ (d.A ∪ d.B)) = ⟨d.F, d.A, d.B⟩ := by
    rw [← union_assoc, p4, ← hd]
  -- enumerate the free letters `F` and the second child `B`
  obtain ⟨u, hui, hu⟩ := xd_enum d.F rfl
  obtain ⟨v2, hv2i, hv2⟩ := xd_enum d.B (by omega : d.B.card = k - d.F.card - d.A.card)
  have hk1 : d.A.card ∈ Icc 8 (k - d.F.card - 8) := mem_Icc.2 ⟨hA, by omega⟩
  have hh : d.F.card + (d.A.card + (k - d.F.card - d.A.card)) = k := by omega
  -- the slice of `g` in the first child is in the closure at size `|A|`
  have hsl := ((srClosure_closed δ b jhi Q k h1 h2 g hg).2 d.F.card (mem_range.2 hF) d.A.card hk1 hh u).1 v2
  -- the set-form function of the slice
  obtain ⟨G', hG'⟩ : ∃ G' : Finset ι → ℝ, ∀ S, G' S = if Disjoint d.F (S ∪ d.B) ∧ Disjoint S d.B ∧
      δ (d.F ∪ (S ∪ d.B)) = ⟨d.F, S, d.B⟩ then G (d.F ∪ (S ∪ d.B)) else 0 := ⟨_, fun S => rfl⟩
  have hform : SetForm (fun v1 : Fin d.A.card → ι =>
      srD2 δ k d.F.card d.A.card g (catW hh u (Fin.append v1 v2))) G' := by
    intro w
    show srMask δ k d.F.card d.A.card g (catW hh u (Fin.append w v2)) = _
    rw [xd_mask_cat2_eval δ hh hgG u w v2, hG', hu, hv2]
    by_cases hw : Function.Injective w
    · rw [if_pos hw]
      by_cases hc : Disjoint d.F (univ.image w ∪ d.B) ∧ Disjoint (univ.image w) d.B ∧
          δ (d.F ∪ (univ.image w ∪ d.B)) = ⟨d.F, univ.image w, d.B⟩
      · rw [if_pos ⟨hui, hw, hv2i, hc.1, hc.2.1, hc.2.2⟩, if_pos hc]
      · rw [if_neg (fun h => hc ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩), if_neg hc]
    · rw [if_neg hw, if_neg (fun h => hw h.2.1)]
  -- the first child `τ'` has the same image as `A`
  have hτ'k : τ'.card = d.A.card := by
    have := congrArg Finset.card hτ'
    rw [card_map] at this
    exact this
  have hX : τ.map e = (d.F ∪ d.B) ∪ τ'.map e := by
    rw [hτ', ← p4]
    ext x
    simp only [mem_union]
    tauto
  have hXd : Disjoint (d.F ∪ d.B) (τ'.map e) := by
    rw [hτ']
    exact disjoint_union_left.mpr ⟨p1, p3.symm⟩
  have h0 : G' (τ'.map e) ≠ 0 := by
    rw [hτ', hG']
    have hc : Disjoint d.F (d.A ∪ d.B) ∧ Disjoint d.A d.B ∧
        δ (d.F ∪ (d.A ∪ d.B)) = ⟨d.F, d.A, d.B⟩ :=
      ⟨disjoint_union_right.mpr ⟨p1, p2⟩, p3, hδ⟩
    rw [if_pos hc, show d.F ∪ (d.A ∪ d.B) = τ.map e from by rw [← union_assoc, p4]]
    exact hG0
  have hsupp : ∀ S : Finset ι, G' S ≠ 0 → Disjoint (d.F ∪ d.B) S ∧ G ((d.F ∪ d.B) ∪ S) ≠ 0 := by
    intro S hS
    rw [hG'] at hS
    by_cases hc : Disjoint d.F (S ∪ d.B) ∧ Disjoint S d.B ∧ δ (d.F ∪ (S ∪ d.B)) = ⟨d.F, S, d.B⟩
    · rw [if_pos hc] at hS
      have hset : (d.F ∪ d.B) ∪ S = d.F ∪ (S ∪ d.B) := by
        ext x
        simp only [mem_union]
        tauto
      refine ⟨disjoint_union_left.mpr ⟨(disjoint_union_right.mp hc.1).1, hc.2.1.symm⟩, ?_⟩
      rw [hset]
      exact hS
    · rw [if_neg hc] at hS
      exact absurd rfl hS
  rw [hτ'k]
  exact xd_wit_slice hτk hG0 hhom hX hXd hτ'k hsl hform h0 hsupp

end GwExponent.Algebra
