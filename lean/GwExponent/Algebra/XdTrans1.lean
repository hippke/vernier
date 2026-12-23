-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdSliceEval
import GwExponent.Algebra.XdWitSlice
import GwExponent.Algebra.SrClosure

/-!
# Xd: transfer of a witness through a case-1 datum (package `XdTrans1`)

Source: MSR.md sect. 3, Lemma 3.1 (b) for a case-1 datum `δ(τ) = (C_F; τ_K)` (one big part, `b ≤ |F| ≤ b + 6`), in
Sr's size form: the first conjunct of `SrClosed` (slice `v ↦ srD1 δ k f x (catW h u v)` at a free word `u`).

Statement (`xd_trans_case1`). Let `M = e τ`, `d = δ M` with `SrPart M d`, `d.B = ∅`, `|d.F| ∈ [b, b+6]`,
`kLeaf b ≤ k ≤ jhi`, `XdWit δ b jhi Q e k τ`, and `e τ' = d.A`. Then `XdWit δ b jhi Q e |τ'| τ'`.

Proof plan (about 90 lines).
* `obtain ⟨hτk, g, hg, G, hform, hG0, hhom⟩ := hw`. Put `F := d.F`, `f := F.card`. From `SrPart` and `d.B = ∅`:
  `M = F ∪ d.A`, `F ⊥ d.A`, so `k = |M| = f + |τ'|` (`Finset.card_map`, `Finset.card_union_of_disjoint`).
* `obtain ⟨u, hu, hui⟩ := xd_enum F rfl` (a word `u : Fin f → ι` with image `F`).
* `have hsl := (srClosure_closed δ b jhi Q k h1 h2 g hg).1 f hF (by omega : f + (k - f) = k) u`:
  the slice `s v := srD1 δ k f g (catW _ u v)` lies in `srClosure δ b jhi Q (k - f)`.
* Apply `xd_wit_slice` with `X := F`, `k' := k - f` (`hk : |τ'| = k - f` by `omega`), `g' := s`, and
  `G' S := if Disjoint F S ∧ δ (F ∪ S) = ⟨F, S, ∅⟩ then G (F ∪ S) else 0` (`classical`).
  - `SetForm s G'`: for each `v`, `srD1 δ k f = srMask δ k f (k - f)` (`rfl`), `xd_mask_cat1_eval δ _ hform u v`,
    `rw [hui]`; `by_cases hv : Function.Injective v` and `simp [hu, hv]` (both sides are the same `if`).
  - `hX : M = F ∪ e τ'` and `hXd : F ⊥ e τ'` from `SrPart` and `hτ'`.
  - `h0 : G' (e τ') ≠ 0`: the condition holds (`F ⊥ d.A`; `δ (F ∪ d.A) = δ M = d = ⟨F, d.A, ∅⟩` by the structure
    eta for `SrDatum` and `hB`), so `G' (e τ') = G M = G (e τ) ≠ 0`.
  - `hsupp`: if `G' S ≠ 0` the condition holds (`if_neg` otherwise gives `0`), giving `F ⊥ S` and `G (F ∪ S) ≠ 0`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_trans_case1 {δ : Finset ι → SrDatum ι} {b jhi : ℕ} {Q : (j : ℕ) → (Fin j → ι) → ℝ}
    {e : DLet J ↪ ι} {k : ℕ} {τ τ' : Finset (DLet J)}
    (h1 : kLeaf b ≤ k) (h2 : k ≤ jhi) (hw : XdWit δ b jhi Q e k τ)
    (hpart : SrPart (τ.map e) (δ (τ.map e))) (hB : (δ (τ.map e)).B = ∅)
    (hF : (δ (τ.map e)).F.card ∈ Icc b (b + 6)) (hτ' : τ'.map e = (δ (τ.map e)).A) :
    XdWit δ b jhi Q e τ'.card τ' := by
  classical
  obtain ⟨hτk, g, hg, G, hform, hG0, hhom⟩ := hw
  obtain ⟨hFA, -, -, hU⟩ := hpart
  rw [hB, union_empty] at hU
  have hδ : δ (τ.map e) = ⟨(δ (τ.map e)).F, (δ (τ.map e)).A, ∅⟩ := by
    rw [← hB]
  set M := τ.map e with hMdef
  set F := (δ M).F with hFdef
  set A := (δ M).A with hAdef
  have hMFA : M = F ∪ A := hU.symm
  have hcardM : M.card = k := by rw [hMdef, card_map, hτk]
  have hA : A.card = τ'.card := by rw [← hτ', card_map]
  have hsz : F.card + τ'.card = k := by
    have h1' : (F ∪ A).card = F.card + A.card := card_union_of_disjoint hFA
    have h3' : (F ∪ A).card = k := by rw [← hMFA, hcardM]
    omega
  have hk1 : τ'.card = k - F.card := by omega
  have hh : F.card + (k - F.card) = k := by omega
  -- the first conjunct of `SrClosed`: the slice at the enumeration `u` of `F`
  obtain ⟨u, hu, hui⟩ := xd_enum F rfl
  have hsl : (fun v : Fin (k - F.card) → ι => srD1 δ k F.card g (catW hh u v)) ∈
      srClosure δ b jhi Q (k - F.card) :=
    ((srClosure_closed δ b jhi Q) k h1 h2 g hg).1 F.card hF hh u
  -- the slice is a set form with the masked set function `G'`
  have hS' : SetForm (fun v : Fin (k - F.card) → ι => srD1 δ k F.card g (catW hh u v))
      (fun S => if Disjoint F S ∧ δ (F ∪ S) = ⟨F, S, ∅⟩ then G (F ∪ S) else 0) := by
    intro w
    show srMask δ k F.card (k - F.card) g (catW hh u w) = _
    rw [xd_mask_cat1_eval δ hh hform u w, hui]
    by_cases hw : Function.Injective w
    · simp [hu, hw]
    · simp [hw]
  have hcond : Disjoint F A ∧ δ (F ∪ A) = ⟨F, A, ∅⟩ := by
    refine ⟨hFA, ?_⟩
    rw [← hMFA]
    exact hδ
  have h0 : (fun S => if Disjoint F S ∧ δ (F ∪ S) = ⟨F, S, ∅⟩ then G (F ∪ S) else 0) (τ'.map e) ≠ 0 := by
    rw [hτ']
    show (if Disjoint F A ∧ δ (F ∪ A) = ⟨F, A, ∅⟩ then G (F ∪ A) else 0) ≠ 0
    rw [if_pos hcond, ← hMFA]
    exact hG0
  have hsupp : ∀ S : Finset ι,
      (fun S => if Disjoint F S ∧ δ (F ∪ S) = ⟨F, S, ∅⟩ then G (F ∪ S) else 0) S ≠ 0 →
        Disjoint F S ∧ G (F ∪ S) ≠ 0 := by
    intro S hS
    dsimp only at hS
    by_cases hc : Disjoint F S ∧ δ (F ∪ S) = ⟨F, S, ∅⟩
    · rw [if_pos hc] at hS
      exact ⟨hc.1, hS⟩
    · exact absurd (if_neg hc) hS
  have hX : τ.map e = F ∪ τ'.map e := by
    rw [hτ']
    exact hMFA
  have hXd : Disjoint F (τ'.map e) := by
    rw [hτ']
    exact hFA
  have hfin := xd_wit_slice (X := F) (G' := fun S => if Disjoint F S ∧ δ (F ∪ S) = ⟨F, S, ∅⟩ then G (F ∪ S) else 0)
    hτk hG0 hhom hX hXd hk1 hsl hS' h0 hsupp
  rw [hk1]
  exact hfin

end GwExponent.Algebra
