-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdTrans1
import GwExponent.Algebra.XdTrans2A
import GwExponent.Algebra.XdTrans2B
import GwExponent.Algebra.XdNxChain

/-!
# Xd: one step of the chain keeps a witness (package `XdTransfer`) = Dbar's transfer hypothesis for Sr

Source: MSR.md sect. 3, Lemma 3.1 (b) ("if `τ` is reached with `|τ| ≥ k_L`, then every big part of `δ(τ)` is
reached"), for the part chosen by the chain map `xdNx` (the larger child, the first child on ties). This is the
transfer clause of Dbar's `DbarClosureOK`, proved for Sr's actual closure `srClosure` (no hypothesis).

Statement (`xd_transfer`). For an admissible rule `δ` (`IsSrRule b jhi δ`), `kLeaf b ≤ k ≤ jhi` and
`XdWit δ b jhi Q e k τ`: `XdWit δ b jhi Q e |xdNx e b δ τ| (xdNx e b δ τ)`.

Proof plan (about 60 lines).
* `|e τ| = |τ| = k` (`hw.1`, `Finset.card_map`), so `hδ (τ.map e)` gives `SrAdm b (e τ) (δ (e τ))`:
  `⟨hpart, hcase⟩`. `xd_nx_adm` gives `e (xdNx e b δ τ) = xdBig (δ (e τ))`.
* `rcases hcase with ⟨hB, hF1, hF2⟩ | ⟨hF, hA, hB⟩`.
  - case 1: `xdBig d = d.A` (`unfold xdBig`, `hB`, `card_empty`, `if_pos (Nat.zero_le _)`);
    `xd_trans_case1 h1 h2 hw hpart hB (mem_Icc.2 ⟨hF1, hF2⟩) (by rw [xd_nx_adm …, this])`.
  - case 2: `unfold xdBig at …; split_ifs`: first child → `xd_trans_case2A`, second child → `xd_trans_case2B`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_transfer {δ : Finset ι → SrDatum ι} {b jhi : ℕ} {Q : (j : ℕ) → (Fin j → ι) → ℝ}
    {e : DLet J ↪ ι} (hδ : IsSrRule b jhi δ) {k : ℕ} {τ : Finset (DLet J)}
    (h1 : kLeaf b ≤ k) (h2 : k ≤ jhi) (hw : XdWit δ b jhi Q e k τ) :
    XdWit δ b jhi Q e (xdNx e b δ τ).card (xdNx e b δ τ) := by
  -- the datum of `e τ` is admissible, since `|e τ| = k` lies in `[kLeaf b, jhi]`
  have hM1 : kLeaf b ≤ (τ.map e).card := by
    rw [Finset.card_map, hw.1]
    exact h1
  have hM2 : (τ.map e).card ≤ jhi := by
    rw [Finset.card_map, hw.1]
    exact h2
  have hadm : SrAdm b (τ.map e) (δ (τ.map e)) := hδ (τ.map e) hM1 hM2
  have hpart : SrPart (τ.map e) (δ (τ.map e)) := hadm.1
  -- the image of the chain map is the big child of the datum
  have hnx : (xdNx e b δ τ).map e = xdBig (δ (τ.map e)) := xd_nx_adm e b δ τ hadm
  rcases hadm.2 with ⟨hB, hF1, hF2⟩ | ⟨hF, hA, hB⟩
  · -- case 1: no second child, so the big child is the first one
    have hxd : xdBig (δ (τ.map e)) = (δ (τ.map e)).A := by
      unfold xdBig
      rw [if_pos (by rw [hB, Finset.card_empty]; exact Nat.zero_le _)]
    exact xd_trans_case1 (τ' := xdNx e b δ τ) h1 h2 hw hpart hB (mem_Icc.2 ⟨hF1, hF2⟩)
      (by rw [hnx, hxd])
  · -- case 2: the big child is the first one or the second one (first child on ties)
    by_cases hc : (δ (τ.map e)).B.card ≤ (δ (τ.map e)).A.card
    · have hxd : xdBig (δ (τ.map e)) = (δ (τ.map e)).A := by
        unfold xdBig
        rw [if_pos hc]
      exact xd_trans_case2A (τ' := xdNx e b δ τ) h1 h2 hw hpart hF hA hB (by rw [hnx, hxd])
    · have hxd : xdBig (δ (τ.map e)) = (δ (τ.map e)).B := by
        unfold xdBig
        rw [if_neg hc]
      exact xd_trans_case2B (τ' := xdNx e b δ τ) h1 h2 hw hpart hF hA hB (by rw [hnx, hxd])

end GwExponent.Algebra
