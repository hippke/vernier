-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeDefs
import GwExponent.Algebra.NuDefs

/-!
# Split rank of a polynomial: shared definitions (part `Sr`)

Source: `BLOCKSYS.md` sect. 1-2 (split rules, Lemma 1, Definition of the
delta-closure and the split rank, Thm 2) and sect. 8 (Thm 9, special case `T_j = {1}`). Built on part `Tree`
(`TreeDefs`: `catW`, `SplitSys`, `w1`, `w2`, `kLeaf`) and part `Nu` (`walshT`). Definitions only, no theorems.

## The object: a cube function, no circuit
A detector is any `f : (ι → Bool) → ℝ`. Its degree-`j` tensor is `walshT f j` (`f̂(image w)` on injective words,
`0` otherwise), i.e. the polarised tensor `P_j` of the multilinear (Fourier) extension of `f`. Hypothesis H1 of
TREE is automatic in this formulation: every cube function IS a multilinear polynomial. (For a circuit with
multilinear formal output `polTensor C j = walshT (cubeFn C) j`, `nu_polTensor_eq_walshT`.)

## Size form (as part `Tree`)
BLOCKSYS indexes the closure by row sets `R ⊆ [jhi]` with an `S_jhi`-equivariance. All its members are symmetric,
so `U(R)` depends on `|R|` only; we keep ONE subspace `U k ⊆ ((Fin k → ι) → ℝ)` per size and take data at the
class representative (free rows first, then the first child, then the second child), exactly as `SplitSys`.

## Objects
* `SrDatum ι`: an ordered split datum of a letter set: free letters `F`, first child `A`, second child `B`
  (`B = ∅` in case 1).
* `SrPart M d`: `F, A, B` are pairwise disjoint with union `M`.
* `SrAdm b M d`: admissible datum (TREE Def 4.1 in letter form): a partition of `M` with either
  case 1: `B = ∅`, `b ≤ |F| ≤ b + 6`; or case 2: `|F| < b`, `|A| ≥ 8`, `|B| ≥ 8`.
* `IsSrRule b jhi δ`: a split rule: `δ M` is admissible for every letter set with `kLeaf b ≤ |M| ≤ jhi`
  (BLOCKSYS sect. 1: "a map delta from letter sets to admissible data"). Rules are arbitrary functions of the
  letter set; they need not come from any circuit.
* `srRows k a c`: rows `r` of `Fin k` with `a ≤ r < c`.
* `srMaskP δ k f k1 w`: the word `w` is injective and the datum of its letter set, pulled back to rows, is the
  class representative: free rows `[0, f)`, first child rows `[f, f + k1)`, second child rows `[f + k1, k)`.
* `srMask δ k f k1`: entrywise multiplication by `1_{srMaskP}` (BLOCKSYS's Schur map `D_π = P_{Ω_π}` at the
  representative datum `π` of the class); `srD1 δ k f = srMask δ k f (k - f)` (case 1, the second-child rows
  are empty), `srD2 δ k f k1 = srMask δ k f k1` (case 2).
* `SrClosed δ b jhi U`: closure under "restrict to one class, take a child slice": for `kLeaf b ≤ k ≤ jhi`,
  `x ∈ U k`, every case-1 class `f ∈ [b, b+6]` and every free word `u`, the slice `v ↦ (srD1 x)(catW u v)` lies in
  `U (k - f)`; for every case-2 class `(f, k1)` (`f < b`, `8 ≤ k1 ≤ k - f - 8`) and fixed `u` and `v2` (resp. `v1`),
  the slice in `v1` lies in `U k1` (resp. the slice in `v2` lies in `U (k - f - k1)`). The span of the slices of a
  tensor is its marginal space (column space of the flattening), so this is BLOCKSYS's
  `Marg_K(D_π x) ⊆ U(K)`.
* `srClosure δ b jhi Q`: the smallest such family containing `Q j` for `8 ≤ j ≤ jhi` (`sInf` in the complete
  lattice of size-indexed families of subspaces). BLOCKSYS defines it by downward induction on `|R|`; the
  inductive definition and the least closed family coincide.
* `srDim δ b jhi Q = max_{8 ≤ k ≤ jhi} dim (srClosure δ b jhi Q k)` (BLOCKSYS's `sr_δ`).
* `srRank b jhi f = min_δ srDim δ b jhi (walshT f)` over admissible rules: the **split rank** `sr(p)` of the cube
  function (multilinear polynomial) `f`. A natural number; well defined because admissible rules exist
  (`exists_srRule`, `b ≥ 1`) and every `srDim` is finite (finite-dimensional ambient space).
* `SetForm x g`: `x w = g(image w)` on injective words and `0` elsewhere (symmetric, distinct-letter support);
  `setSub k`: the subspace of such tensors.
-/

open Finset

namespace GwExponent.Algebra

/-- An ordered split datum of a letter set: free letters, first child, second child. -/
structure SrDatum (ι : Type*) where
  /-- free letters (`F'`) -/
  F : Finset ι
  /-- first big child -/
  A : Finset ι
  /-- second big child (`∅` in case 1) -/
  B : Finset ι

section Rules

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F, A, B` are pairwise disjoint with union `M`. -/
def SrPart (M : Finset ι) (d : SrDatum ι) : Prop :=
  Disjoint d.F d.A ∧ Disjoint d.F d.B ∧ Disjoint d.A d.B ∧ d.F ∪ d.A ∪ d.B = M

/-- Admissible datum (TREE Def 4.1, letter form). -/
def SrAdm (b : ℕ) (M : Finset ι) (d : SrDatum ι) : Prop :=
  SrPart M d ∧
    ((d.B = ∅ ∧ b ≤ d.F.card ∧ d.F.card ≤ b + 6) ∨ (d.F.card < b ∧ 8 ≤ d.A.card ∧ 8 ≤ d.B.card))

/-- A split rule on the sizes `[kLeaf b, jhi]`. -/
def IsSrRule (b jhi : ℕ) (δ : Finset ι → SrDatum ι) : Prop :=
  ∀ M : Finset ι, kLeaf b ≤ M.card → M.card ≤ jhi → SrAdm b M (δ M)

/-- The datum of `M` is a partition with part sizes `(f, k1, k2)`. -/
def SrClass (δ : Finset ι → SrDatum ι) (M : Finset ι) (f k1 k2 : ℕ) : Prop :=
  SrPart M (δ M) ∧ (δ M).F.card = f ∧ (δ M).A.card = k1 ∧ (δ M).B.card = k2

/-- Rows `r` of `Fin k` with `a ≤ r < c`. -/
def srRows (k a c : ℕ) : Finset (Fin k) := univ.filter (fun r => a ≤ r.val ∧ r.val < c)

/-- The word is injective and its datum sits at the representative rows `[0,f)`, `[f,f+k1)`, `[f+k1,k)`. -/
def srMaskP (δ : Finset ι → SrDatum ι) (k f k1 : ℕ) (w : Fin k → ι) : Prop :=
  Function.Injective w ∧
    δ (univ.image w) = ⟨(srRows k 0 f).image w, (srRows k f (f + k1)).image w, (srRows k (f + k1) k).image w⟩

/-- Schur map at the representative datum: entrywise multiplication by `1_{srMaskP}`. -/
noncomputable def srMask (δ : Finset ι → SrDatum ι) (k f k1 : ℕ) :
    ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ) := by
  classical
  exact LinearMap.pi (fun w => if srMaskP δ k f k1 w then LinearMap.proj w else 0)

/-- Case-1 split map at the class `(k, f)`. -/
noncomputable def srD1 (δ : Finset ι → SrDatum ι) (k f : ℕ) :
    ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ) := srMask δ k f (k - f)

/-- Case-2 split map at the class `(k, f, k1)`. -/
noncomputable def srD2 (δ : Finset ι → SrDatum ι) (k f k1 : ℕ) :
    ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ) := srMask δ k f k1

end Rules

section Closure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closure of a size-indexed family of subspaces under "restrict to one class, take a child slice". -/
def SrClosed (δ : Finset ι → SrDatum ι) (b jhi : ℕ)
    (U : (k : ℕ) → Submodule ℝ ((Fin k → ι) → ℝ)) : Prop :=
  ∀ k, kLeaf b ≤ k → k ≤ jhi → ∀ x ∈ U k,
    (∀ f ∈ Icc b (b + 6), ∀ (h : f + (k - f) = k) (u : Fin f → ι),
        (fun v => srD1 δ k f x (catW h u v)) ∈ U (k - f)) ∧
    (∀ f ∈ range b, ∀ k1 ∈ Icc 8 (k - f - 8), ∀ (h : f + (k1 + (k - f - k1)) = k) (u : Fin f → ι),
        (∀ v2 : Fin (k - f - k1) → ι, (fun v1 => srD2 δ k f k1 x (catW h u (Fin.append v1 v2))) ∈ U k1) ∧
        (∀ v1 : Fin k1 → ι,
          (fun v2 => srD2 δ k f k1 x (catW h u (Fin.append v1 v2))) ∈ U (k - f - k1)))

/-- The δ-closure of the generators `Q j` (`8 ≤ j ≤ jhi`): the least closed family containing them. -/
noncomputable def srClosure (δ : Finset ι → SrDatum ι) (b jhi : ℕ) (Q : (j : ℕ) → (Fin j → ι) → ℝ) :
    (k : ℕ) → Submodule ℝ ((Fin k → ι) → ℝ) :=
  sInf {U | (∀ j ∈ Icc 8 jhi, Q j ∈ U j) ∧ SrClosed δ b jhi U}

/-- `sr_δ = max_{8 ≤ k ≤ jhi} dim U^δ(k)`. -/
noncomputable def srDim (δ : Finset ι → SrDatum ι) (b jhi : ℕ) (Q : (j : ℕ) → (Fin j → ι) → ℝ) : ℕ :=
  (Icc 8 jhi).sup (fun k => Module.finrank ℝ (srClosure δ b jhi Q k))

/-- The split rank of a cube function: least `sr_δ` of its Walsh tensors over admissible rules. -/
noncomputable def srRank (b jhi : ℕ) (f : (ι → Bool) → ℝ) : ℕ :=
  sInf {r | ∃ δ : Finset ι → SrDatum ι, IsSrRule b jhi δ ∧ srDim δ b jhi (walshT f) = r}

/-- `x w = g(image w)` on injective words, `0` elsewhere. -/
def SetForm {k : ℕ} (x : (Fin k → ι) → ℝ) (g : Finset ι → ℝ) : Prop :=
  ∀ w, x w = if Function.Injective w then g (univ.image w) else 0

/-- Symmetric tensors supported on distinct-letter words. -/
def setSub (k : ℕ) : Submodule ℝ ((Fin k → ι) → ℝ) where
  carrier := {x | ∃ g, SetForm x g}
  add_mem' := by
    rintro x x' ⟨g, hg⟩ ⟨g', hg'⟩
    refine ⟨g + g', fun w => ?_⟩
    simp only [Pi.add_apply, hg w, hg' w]
    split_ifs <;> simp
  zero_mem' := ⟨0, fun w => by simp⟩
  smul_mem' := by
    rintro c x ⟨g, hg⟩
    refine ⟨c • g, fun w => ?_⟩
    simp only [Pi.smul_apply, hg w, smul_eq_mul]
    split_ifs <;> simp

end Closure

end GwExponent.Algebra
