-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdSliceEval
import GwExponent.Algebra.XdWitSlice
import GwExponent.Algebra.SrClosure

/-!
# Xd: transfer of a witness to the second child of a case-2 datum (package `XdTrans2B`)

Source: MSR.md sect. 3, Lemma 3.1 (b), case 2, the other big part; Sr's size form: second conjunct of `SrClosed`,
slice in the SECOND child `v2` at fixed `u` and fixed first-child word `v1`.

Statement (`xd_trans_case2B`). As `xd_trans_case2A` (XdTrans2A) but with `e τ' = d.B`.

Proof plan (about 100 lines). Mirror of `xd_trans_case2A`:
* `k1 := |d.A|`, `k - f - k1 = |d.B| = |τ'|`; `obtain ⟨u, hu, hui⟩ := xd_enum F rfl`,
  `obtain ⟨v1, hv1, hv1i⟩ := xd_enum d.A rfl` (length `k1`).
* `have hsl := ((srClosure_closed δ b jhi Q k h1 h2 g hg).2 f (mem_range.2 hF) k1 hk1
    (by omega : f + (k1 + (k - f - k1)) = k) u).2 v1`: the slice
  `s v2 := srD2 δ k f k1 g (catW _ u (Fin.append v1 v2))` lies in `srClosure δ b jhi Q (k - f - k1)`.
* `xd_wit_slice` with `X := F ∪ d.A`, `k' := k - f - k1` (`|τ'| = k - f - k1` by `omega`), and
  `G' S := if Disjoint F (d.A ∪ S) ∧ Disjoint d.A S ∧ δ (F ∪ (d.A ∪ S)) = ⟨F, d.A, S⟩ then G (F ∪ (d.A ∪ S)) else 0`;
  `SetForm` by `xd_mask_cat2_eval` (now `v1` fixed, `by_cases` on `Function.Injective v2`); `h0` at `S = d.B`;
  `hsupp` with `F ∪ (d.A ∪ S) = (F ∪ d.A) ∪ S` (`Finset.union_assoc`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_trans_case2B {δ : Finset ι → SrDatum ι} {b jhi : ℕ} {Q : (j : ℕ) → (Fin j → ι) → ℝ}
    {e : DLet J ↪ ι} {k : ℕ} {τ τ' : Finset (DLet J)}
    (h1 : kLeaf b ≤ k) (h2 : k ≤ jhi) (hw : XdWit δ b jhi Q e k τ)
    (hpart : SrPart (τ.map e) (δ (τ.map e))) (hF : (δ (τ.map e)).F.card < b)
    (hA : 8 ≤ (δ (τ.map e)).A.card) (hB : 8 ≤ (δ (τ.map e)).B.card)
    (hτ' : τ'.map e = (δ (τ.map e)).B) :
    XdWit δ b jhi Q e τ'.card τ' := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, δ (τ.map e) = d := ⟨_, rfl⟩
  rw [hd] at hpart hF hA hB hτ'
  obtain ⟨hτk, g, hg, G, hgG, hG0, hhom⟩ := hw
  have hdFA : Disjoint d.F d.A := hpart.1
  have hdFB : Disjoint d.F d.B := hpart.2.1
  have hdAB : Disjoint d.A d.B := hpart.2.2.1
  have hpartU : d.F ∪ d.A ∪ d.B = τ.map e := hpart.2.2.2
  -- cardinalities: `k = |F| + |A| + |B|` and `|τ'| = |B|`
  have hcard3 : (d.F ∪ d.A ∪ d.B).card = d.F.card + d.A.card + d.B.card := by
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hdFB, hdAB⟩),
      card_union_of_disjoint hdFA]
  rw [hpartU, card_map, hτk] at hcard3
  have hBτ' : τ'.card = d.B.card := by
    rw [← hτ', card_map]
  rw [show τ'.card = k - d.F.card - d.A.card by omega]
  -- the first child `A` and the free letters `F` as enumerated words
  obtain ⟨u, hui, huimg⟩ := xd_enum d.F rfl
  obtain ⟨v1, hv1i, hv1img⟩ := xd_enum d.A rfl
  have hh : d.F.card + (d.A.card + (k - d.F.card - d.A.card)) = k := by omega
  -- the slice of the closure in the second child, at the fixed first-child word `v1`
  have hsl := ((srClosure_closed δ b jhi Q k h1 h2 g hg).2 d.F.card (mem_range.2 hF) d.A.card
    (mem_Icc.2 ⟨hA, by omega⟩) hh u).2 v1
  refine xd_wit_slice (X := d.F ∪ d.A)
    (G' := fun S => if Disjoint d.F (d.A ∪ S) ∧ Disjoint d.A S ∧
        δ (d.F ∪ (d.A ∪ S)) = ⟨d.F, d.A, S⟩ then G (d.F ∪ (d.A ∪ S)) else 0)
    hτk hG0 hhom ?_ ?_ (by omega) hsl ?_ ?_ ?_
  · -- the image of `τ` is the first two children and the second child
    rw [hτ']
    exact hpartU.symm
  · rw [hτ']
    exact disjoint_union_left.2 ⟨hdFB, hdAB⟩
  · -- the slice is in set form with the function `G'`
    intro w
    dsimp only
    unfold srD2
    rw [xd_mask_cat2_eval δ hh hgG u v1 w, huimg, hv1img]
    by_cases hw' : Function.Injective w
    · rw [if_pos hw']
      by_cases hc : Disjoint d.F (d.A ∪ univ.image w) ∧ Disjoint d.A (univ.image w) ∧
          δ (d.F ∪ (d.A ∪ univ.image w)) = ⟨d.F, d.A, univ.image w⟩
      · rw [if_pos hc, if_pos ⟨hui, hv1i, hw', hc.1, hc.2.1, hc.2.2⟩]
      · rw [if_neg hc, if_neg (fun h => hc ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)]
    · rw [if_neg hw', if_neg (fun h => hw' h.2.2.1)]
  · -- the value at `B` is the value of `τ`
    rw [hτ']
    rw [if_pos ⟨disjoint_union_right.2 ⟨hdFA, hdFB⟩, hdAB, by rw [← union_assoc, hpartU, hd]⟩]
    rw [← union_assoc, hpartU]
    exact hG0
  · -- the support of the slice: disjoint from `F ∪ A` and nonvanishing on `τ`
    intro S hS
    by_cases hc : Disjoint d.F (d.A ∪ S) ∧ Disjoint d.A S ∧
        δ (d.F ∪ (d.A ∪ S)) = ⟨d.F, d.A, S⟩
    · rw [if_pos hc] at hS
      refine ⟨disjoint_union_left.2 ⟨(disjoint_union_right.1 hc.1).2, hc.2.1⟩, ?_⟩
      rw [union_assoc]
      exact hS
    · rw [if_neg hc] at hS
      exact absurd rfl hS

end GwExponent.Algebra
