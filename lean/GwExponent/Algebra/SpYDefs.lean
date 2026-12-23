-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXParams

/-!
# Spine theorem without multilinear output, second round: shared definitions (part `SpY`)

Source: `SPINE2.md` sect. 2.3 (Lemma 2.4, local types), sect. 2.4 (Lemma 2.6, Thm 2.5),
sect. 3.2 (Cor 3.2), sect. 5 (Thm 5.1); first round: part `SpX` (the design report, sect. 5).
Definitions only, no theorems.

## Configurations and their symmetry
A configuration at formal degree `D` is a pattern `P` (list of `(block, e)`), a 0/1 weight `wt : Fin D → ℕ` and a
weighted chain `c ∈ chainsW wt d`. `PatWF P wt`: blocks nonempty, pairwise disjoint, covering, `wt ≤ 1` and
`∑_{a ∈ B} wt a = e` on every block (SPINE2: "a weight w with ∑_{a ∈ B} w(a) = e(B)"). `permPat π P` moves the blocks
by `π` (the list order is irrelevant for `patLam`, `patDeg`, `patKap`); weights move as `wt ∘ π.symm`, chains by
`permChain π` (part `Spine`).

## Local types (SPINE2 Lemma 2.4, last paragraph; Lemma 2.6)
For a train block `X` (an entry of `cblk univ c`): `locPart P X` = the pieces `B ∩ X` of the blocks meeting `X`,
flagged by `B ⊆ X` (internal) or not (bond piece). `SameLocal P P' c`: equal `locPart` on every train block (the
gluing of the bond pieces across blocks may differ). `blkType` / `locType`: the isomorphism type
`(|X|, w(X), multiset of (B ⊆ X, |B ∩ X|, w(B ∩ X)))`, block by block (context first, as `cblk`).
Codes live in the explicit finite set `codeSet Dmax d` (lists of length `d + 1` over
`range (Dmax+1) × range (Dmax+1) × pieceMS Dmax`). `tyB Dmax d S` is the elementary bound on the number of types
(SPINE2 Lemma 2.6 without Meinardus: size cut `S`), times the `Dmax + 1` formal degrees.

## Local test functions (bridge to the letter-bond train lemma)
Global local data of a configuration, read at a position `a`: the kind `kindP` (`0` = internal trace, contracted;
`1` = internal block with `e ≥ 1`; `2` = bond piece), the representative `repP` (least position of the piece
`B ∩ X`), extended to `ℕ` by `natF` (value `0` beyond `D`). `blockG μ i0 o kd rp wt a u` is the test function of
a train block placed at offset `o` (local positions `p ↦ o + p`): trace positions carry the dummy `i0`, the
positions of one internal block share a letter, bond pieces carry the letter `a r` of their representative slot
`r`, and every weighted position contributes `μ` at its letter. `usedSlots` = the representative slots of the bond
pieces of the block. The bond letters are indexed by global positions (`Fin D`); the gluing is
`bondId P` (a slot `r` ↦ least position of its block), so the bond letter sum is `sumOn i0 (bondIdx …)`.
`prefChain D ℓ D'` is the chain of initial segments `[iseg (pl ℓ D'), …, iseg (pl ℓ 0)]` (prefix blocks of lengths
`ℓ 0, …, ℓ D'`, context `[pl ℓ D', D)`). `contrList i0 Zs` contracts the trace sets `Zs` one after the other.

## Asymptotic parameters (a = 1/2)
`dmaxHalf m = ⌊L^{3/2}/(ln L)^4⌋` (`L = ln n`, `n = m³`): admissible formal degree (SPINE2 Cor 2.7 with
`ψ = ln L` and the extra `ln L` of the elementary type count). `cutS q = ⌊q^{1/3}⌋ + 1`. `jLoHalf Cs m` = the least
`j ∈ [8, jhi]` with `λ_j ≥ L^{-3}` (SPINE2 Cor 3.2), `jhi + 1` if there is none (then the window is empty).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Config

variable {D : ℕ}

/-- Image of a pattern under a position permutation. -/
def permPat (π : Equiv.Perm (Fin D)) (P : List (Finset (Fin D) × ℕ)) : List (Finset (Fin D) × ℕ) :=
  P.map (fun Be => (Be.1.map π.toEmbedding, Be.2))

/-- Well-formed pattern with a compatible 0/1 weight. -/
def PatWF (P : List (Finset (Fin D) × ℕ)) (wt : Fin D → ℕ) : Prop :=
  (∀ Be ∈ P, Be.1.Nonempty) ∧ (P.map Prod.fst).Pairwise Disjoint ∧ (∀ a, ∃ Be ∈ P, a ∈ Be.1) ∧
    (∀ a, wt a ≤ 1) ∧ ∀ Be ∈ P, wsum wt Be.1 = Be.2

/-- Pieces of the blocks of `P` meeting the train block `X`, flagged by `B ⊆ X`. -/
noncomputable def locPart (P : List (Finset (Fin D) × ℕ)) (X : Finset (Fin D)) : Finset (Finset (Fin D) × Bool) :=
  ((P.map Prod.fst).filter (fun B => decide (B ∩ X).Nonempty)).toFinset.image (fun B => (B ∩ X, decide (B ⊆ X)))

/-- Equal local restrictions on every train block of `c`. -/
def SameLocal (P P' : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D))) : Prop :=
  ∀ X ∈ cblk univ c, locPart P X = locPart P' X

/-- Isomorphism type of one train block. -/
noncomputable def blkType (P : List (Finset (Fin D) × ℕ)) (wt : Fin D → ℕ) (X : Finset (Fin D)) :
    ℕ × ℕ × Multiset (Bool × ℕ × ℕ) :=
  (X.card, wsum wt X, (((P.map Prod.fst).filter (fun B => decide (B ∩ X).Nonempty)).map
      (fun B => (decide (B ⊆ X), (B ∩ X).card, wsum wt (B ∩ X))) : Multiset (Bool × ℕ × ℕ)))

/-- Local type of a configuration (block by block, context first). -/
noncomputable def locType (P : List (Finset (Fin D) × ℕ)) (wt : Fin D → ℕ) (c : List (Finset (Fin D))) :
    List (ℕ × ℕ × Multiset (Bool × ℕ × ℕ)) :=
  (cblk univ c).map (blkType P wt)

end Config

section Codes

/-- Piece types `(internal?, size, weight)` with `1 ≤ size ≤ q`, `weight ≤ size`. -/
def pieceTypes (q : ℕ) : Finset (Bool × ℕ × ℕ) :=
  (univ ×ˢ (Icc 1 q ×ˢ range (q + 1))).filter (fun x => x.2.2 ≤ x.2.1)

/-- Multisets of piece types with total size `≤ q`. -/
def pieceMS (q : ℕ) : Finset (Multiset (Bool × ℕ × ℕ)) :=
  ((range (q + 1)).biUnion (fun k => ((pieceTypes q).sym k).image (fun x => x.1))).filter
    (fun M => (M.map (fun x => x.2.1)).sum ≤ q)

/-- All lists of length `d` with entries in `A`. -/
def listsIn {α : Type*} [DecidableEq α] (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | d + 1 => A.biUnion (fun a => (listsIn A d).image (List.cons a))

/-- The explicit finite set of local-type codes at formal degree `≤ Dmax` and chain depth `d`. -/
def codeSet (Dmax d : ℕ) : Finset (List (ℕ × ℕ × Multiset (Bool × ℕ × ℕ))) :=
  listsIn (range (Dmax + 1) ×ˢ (range (Dmax + 1) ×ˢ pieceMS Dmax)) (d + 1)

/-- Elementary type bound (SPINE2 Lemma 2.6 without Meinardus; size cut `S ≥ 1`), times `Dmax + 1` degrees. -/
def tyB (Dmax d S : ℕ) : ℕ :=
  (Dmax + 1) * ((Dmax + 1) ^ 2 * ((Dmax + 1) ^ (2 * S * (S + 1)) * (2 * (Dmax + 1) ^ 2 + 1) ^ (Dmax / S))) ^ (d + 1)

end Codes

section Local

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- The block of `P` containing `a` (`∅` if none). -/
def blkOf (P : List (Finset (Fin D) × ℕ)) (a : Fin D) : Finset (Fin D) :=
  ((P.map Prod.fst).find? (fun B => decide (a ∈ B))).getD ∅

/-- The train block of `c` containing `a` (`∅` if none). -/
def tblkOf (c : List (Finset (Fin D))) (a : Fin D) : Finset (Fin D) :=
  ((cblk univ c).find? (fun X => decide (a ∈ X))).getD ∅

/-- Kind of a position: `0` internal trace, `1` internal block with weight, `2` bond piece. -/
def kindP (P : List (Finset (Fin D) × ℕ)) (wt : Fin D → ℕ) (c : List (Finset (Fin D))) (a : Fin D) : ℕ :=
  if blkOf P a ⊆ tblkOf c a then (if wsum wt (blkOf P a) = 0 then 0 else 1) else 2

/-- Representative of the piece of `a`: least position of `blkOf P a ∩ tblkOf c a`. -/
def repP (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D))) (a : Fin D) : ℕ :=
  (((blkOf P a ∩ tblkOf c a).image (fun x : Fin D => x.val)).min : Option ℕ).getD 0

/-- Extension of position data to `ℕ` (value `0` beyond `D`). -/
def natF (f : Fin D → ℕ) (k : ℕ) : ℕ := if h : k < D then f ⟨k, h⟩ else 0

/-- Kind data of a configuration on `ℕ`. -/
def kdN (P : List (Finset (Fin D) × ℕ)) (wt : Fin D → ℕ) (c : List (Finset (Fin D))) : ℕ → ℕ := natF (kindP P wt c)

/-- Representative data of a configuration on `ℕ`. -/
def rpN (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D))) : ℕ → ℕ := natF (repP P c)

/-- Letters of slots, read at a natural position (`i0` beyond the slot range). -/
def aN {nD : ℕ} (i0 : ι) (a : Fin nD → ι) (r : ℕ) : ι := if h : r < nD then a ⟨r, h⟩ else i0

/-- Local test function of a train block at offset `o` (local data `kd`, `rp`, `wt` read at `o + p`). -/
noncomputable def blockG (μ : ι → ℝ) (i0 : ι) (o : ℕ) {ℓ nD : ℕ} (kd rp wt : ℕ → ℕ) (a : Fin nD → ι)
    (u : Fin ℓ → ι) : ℝ := by
  classical
  exact if (∀ p : Fin ℓ, kd (o + p) = 0 → u p = i0) ∧ (∀ p : Fin ℓ, kd (o + p) = 2 → u p = aN i0 a (rp (o + p))) ∧
      (∀ p q : Fin ℓ, kd (o + p) = 1 → rp (o + p) = rp (o + q) → u p = u q)
    then ∏ p, μ (u p) ^ wt (o + p) else 0

/-- Representative slots of the bond pieces of the block at offset `o` of length `ℓ`. -/
noncomputable def usedSlots (nD o ℓ : ℕ) (kd rp : ℕ → ℕ) : Finset (Fin nD) := by
  classical
  exact univ.filter (fun r : Fin nD => ∃ p : Fin ℓ, kd (o + p) = 2 ∧ rp (o + p) = r.val)

/-- Global bond index of a slot: least position of its block. -/
def bondId (P : List (Finset (Fin D) × ℕ)) (r : Fin D) : Fin D :=
  if h : (blkOf P r).Nonempty then (blkOf P r).min' h else r

/-- Global bond indices met by the train blocks `0, …, D'` (offsets `pl ℓ t - ℓ t`) and the final block. -/
noncomputable def bondIdx (nD : ℕ) (ℓ : ℕ → ℕ) (D' b : ℕ) (kd rp : ℕ → ℕ) (β : Fin nD → Fin nD) : Finset (Fin nD) :=
  ((range (D' + 1)).biUnion (fun t => (usedSlots nD (pl ℓ t - ℓ t) (ℓ t) kd rp).image β)) ∪
    (usedSlots nD (pl ℓ D') b kd rp).image β

/-- Chain of initial segments of a block layout: `[iseg (pl ℓ D'), …, iseg (pl ℓ 0)]`. -/
def prefChain (D : ℕ) (ℓ : ℕ → ℕ) (D' : ℕ) : List (Finset (Fin D)) :=
  (List.range (D' + 1)).reverse.map (fun t => iseg D (pl ℓ t))

/-- Lower chain below level `t` of the prefix chain: `[]` at `t = 0`, `prefChain D ℓ (t - 1)` above. -/
def prefRest (D : ℕ) (ℓ : ℕ → ℕ) : ℕ → List (Finset (Fin D))
  | 0 => []
  | t + 1 => prefChain D ℓ t

/-- Successive in-place contraction of the trace sets `Zs`. -/
noncomputable def contrList (i0 : ι) (Zs : List (Finset (Fin D))) (T : (Fin D → ι) → ℝ) : (Fin D → ι) → ℝ :=
  Zs.foldr (fun Z T' => contr1 i0 Z T') T

/-- The trace sets of `P` relative to `c` (in list order), as contracted by `contrPC`. -/
noncomputable def traceSets (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D))) : List (Finset (Fin D)) := by
  classical
  exact (P.filter (fun Be => decide (IsTrace c Be))).map Prod.fst

/-- Contracted level-`t` generator of the prefix chain (gate `g`) at a prefix word: the weighted bond generator of
`iseg D (pl ℓ t)` with the trace sets below `pl ℓ t` contracted (SPINE2's `W'_t = (C_1 ⊗ … ⊗ C_t) W_t`). -/
noncomputable def shGen (C : Circuit ι) (wt : Fin D → ℕ) (ℓ : ℕ → ℕ) (i0 : ι) (Zs : List (Finset (Fin D)))
    (t : ℕ) (g : Fin C.size) (u : Fin (pl ℓ t) → ι) : ℝ :=
  contrList i0 (Zs.filter (fun Z => decide (Z ⊆ iseg D (pl ℓ t))))
    (bondGenW wt C (iseg D (pl ℓ t)) (prefRest D ℓ t) g.val) (extW i0 u)

end Local

section Asymp

/-- Admissible formal degree at `a = 1/2`: `⌊L^{3/2}/(ln L)^4⌋`, `L = ln(m³)`. -/
noncomputable def dmaxHalf (m : ℕ) : ℕ :=
  ⌊Real.log ((m : ℝ) ^ 3) ^ ((3 : ℝ) / 2) / Real.log (Real.log ((m : ℝ) ^ 3)) ^ 4⌋₊

/-- Size cut of the type count: `⌊q^{1/3}⌋ + 1`. -/
noncomputable def cutS (q : ℕ) : ℕ := ⌊(q : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1

/-- Window bottom at `a = 1/2`: least `j ∈ [8, jhi]` with `λ_j ≥ L^{-3}`, else `jhi + 1`. -/
noncomputable def jLoHalf (Cs : ℝ) (m : ℕ) : ℕ := by
  classical
  exact if h : ((Icc 8 (jHi (hHalf Cs m) m)).filter
      (fun j => Real.log ((m : ℝ) ^ 3) ^ (-3 : ℝ) ≤ lamJ m (hHalf Cs m) j)).Nonempty
    then ((Icc 8 (jHi (hHalf Cs m) m)).filter
      (fun j => Real.log ((m : ℝ) ^ 3) ^ (-3 : ℝ) ≤ lamJ m (hHalf Cs m) j)).min' h
    else jHi (hHalf Cs m) m + 1

end Asymp

end GwExponent.Algebra
