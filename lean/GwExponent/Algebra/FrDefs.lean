-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrDefs
import GwExponent.Algebra.StrDefs

/-!
# The frontier of the split-rank method: shared definitions (part `Fr`)

Sources: `BLOCKSYS.md` sect. 3, Prop 3 (a) (`sr ≤ s` for split-consistent circuits) and
`MSR.md` sect. 5, Thm R (the responding form). Built on part `Sr` (`SrDatum`, `IsSrRule`,
`srMaskP`, `srClosure`, `srDim`, `srRank`) and part `Str` (`coreSet`, `sel1`, `IsD1`, `IsD2`, `strD1`, `strD2`,
`gateTen`). Definitions only, no theorems.

## The split rule of a structured circuit (`strRule`)
Part `Str` attaches to every letter set `M` (with `θ = |M| - b`) the core `K = coreSet sp θ M` and either a case-2
datum (`IsD2`: both parts `sp K`, `K \ sp K` have `≥ 8` letters) or a case-1 datum (the part `sel1 sp θ M` of the
core's split is the only big child, the other part has `< 8` letters and joins the free letters). `strRule sp b M`
is this datum as an ordered Sr datum:
* case 2 (`IsD2 sp θ M (sp K) (K \ sp K)`): free letters `M \ K`, children `sp K`, `K \ sp K`;
* otherwise (case 1): free letters `M \ sel1 sp θ M`, child `sel1 sp θ M`, second child `∅`.
The test is `IsD2` (not `IsD1`), so that the masks agree with Str's `strD1`/`strD2` without size side conditions
on the case-2 branch (FrStrMask).

## Colour-product sums (BLOCKSYS Prop 3 (b))
Letters carry a colour `col i ∈ ℕ`; the colours used are `0, …, m-1`. For forms `a θ : ι → ℝ` (`θ ∈ Θ`, `R = |Θ|`
terms, weights absorbed into the forms):
* `cpFun col m a x = ∑_θ ∏_{c < m} ∑_{col i = c} a θ i · sgn(x_i)` (a cube function; its multilinear extension is
  `P = ∑_θ ∏_c l_{θ,c}`, homogeneous of degree `m`).
* `IsTransv col lo hi S`: `S` is a colour transversal of the colours `[lo, hi)` (`|S| = hi - lo`, colours of `S` are
  exactly `Ico lo hi`).
* `cpCoef col lo hi a0 S = [S transversal of [lo,hi)] ∏_{i∈S} a0 i`; `cpTen col a0 lo hi k` is its set-form tensor
  on words of length `k` (zero unless `k = hi - lo`): the product `∏_{c∈[lo,hi)} l_c` "placed on `k` rows".
* `cpLo col M = min colour of M` (`sInf`, `0` for `M = ∅`), `cpFirst col M` = the letters of `M` whose colour is
  `< cpLo + ⌈|M|/2⌉` (on a transversal of an interval: the first half of the colours).
* `cpRule col δ0 M = (∅, cpFirst, M \ cpFirst)` when both parts have `≥ 8` letters, else `δ0 M` (`δ0` any admissible
  rule, e.g. from `exists_srRule`; it is never used on the sets that matter).
* `cpIv m d`: the colour intervals at depth `d` of iterated halving of `[0, m)` (`[lo,hi) ↦ [lo, mid), [mid, hi)`,
  `mid = lo + ⌈(hi-lo)/2⌉`); `cpIvK m k`: all of them (any depth) of length `k`, as a finset of pairs in `[0,m]²`.
* `cpSpan col a m k = span {cpTen col (a θ) lo hi k : θ ∈ Θ, (lo,hi) ∈ cpIvK m k}` (BLOCKSYS's candidate space
  `span{∏_{c∈T} l_{θ,c} placed on [k] : θ, T ∈ 𝒯_k}`).

## The gate spans as subspaces (`gateSpan`)
`gateSpan C k = span_ℝ {gateTen C k g : g < C.size}`: the node space `V_k` of part `Tree`/`Str` as a
`Submodule`, so that it can be compared with the δ-closure (`srClosure_le`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ordered split datum of part `Str` (SPLIT Lemma 2.1) as a split rule in the sense of part `Sr`. -/
noncomputable def strRule (sp : Finset ι → Finset ι) (b : ℕ) (M : Finset ι) : SrDatum ι := by
  classical
  exact
    if IsD2 sp (M.card - b) M (sp (coreSet sp (M.card - b) M))
        (coreSet sp (M.card - b) M \ sp (coreSet sp (M.card - b) M)) then
      ⟨M \ coreSet sp (M.card - b) M, sp (coreSet sp (M.card - b) M),
        coreSet sp (M.card - b) M \ sp (coreSet sp (M.card - b) M)⟩
    else ⟨M \ sel1 sp (M.card - b) M, sel1 sp (M.card - b) M, ∅⟩

/-- The gate span `V_k = span_g gateTen C k g` as a subspace. -/
noncomputable def gateSpan (C : Circuit ι) (k : ℕ) : Submodule ℝ ((Fin k → ι) → ℝ) :=
  Submodule.span ℝ (Set.range (gateTen C k))

section ColourProduct

variable {Θ : Type*} [Fintype Θ]

/-- Colour-product sum `∑_θ ∏_{c < m} ∑_{col i = c} a θ i · sgn(x_i)` as a cube function. -/
noncomputable def cpFun (col : ι → ℕ) (m : ℕ) (a : Θ → ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ θ, ∏ c ∈ range m, ∑ i ∈ univ.filter (fun i => col i = c), a θ i * sgn (x i)

/-- `S` is a colour transversal of the colours `[lo, hi)`. -/
def IsTransv (col : ι → ℕ) (lo hi : ℕ) (S : Finset ι) : Prop :=
  S.card = hi - lo ∧ S.image col = Ico lo hi

instance (col : ι → ℕ) (lo hi : ℕ) : DecidablePred (IsTransv col lo hi) := fun S => by
  unfold IsTransv; infer_instance

/-- Coefficient of the placed product `∏_{c ∈ [lo,hi)} l_c` (`l_c = ∑_{col i = c} a0 i x_i`) at the letter set `S`. -/
noncomputable def cpCoef (col : ι → ℕ) (lo hi : ℕ) (a0 : ι → ℝ) (S : Finset ι) : ℝ := by
  classical
  exact if IsTransv col lo hi S then ∏ i ∈ S, a0 i else 0

/-- Set-form tensor of the placed product on words of length `k` (zero unless `k = hi - lo`). -/
noncomputable def cpTen (col : ι → ℕ) (a0 : ι → ℝ) (lo hi k : ℕ) : (Fin k → ι) → ℝ :=
  fun w => if Function.Injective w then cpCoef col lo hi a0 (univ.image w) else 0

/-- Lowest colour of a letter set (`0` for the empty set). -/
noncomputable def cpLo (col : ι → ℕ) (M : Finset ι) : ℕ := sInf (col '' (M : Set ι))

/-- The letters of `M` with colour `< cpLo + ⌈|M|/2⌉`. -/
noncomputable def cpFirst (col : ι → ℕ) (M : Finset ι) : Finset ι :=
  M.filter (fun i => col i < cpLo col M + (M.card + 1) / 2)

/-- Colour-halving split rule, with fallback `δ0` when a part would have fewer than `8` letters. -/
noncomputable def cpRule (col : ι → ℕ) (δ0 : Finset ι → SrDatum ι) (M : Finset ι) : SrDatum ι := by
  classical
  exact if 8 ≤ (cpFirst col M).card ∧ 8 ≤ (M \ cpFirst col M).card then ⟨∅, cpFirst col M, M \ cpFirst col M⟩
    else δ0 M

/-- Colour intervals `[lo, hi)` at depth `d` of iterated halving of `[0, m)`. -/
def cpIv (m : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, m)}
  | d + 1 => (cpIv m d).biUnion
      (fun p => {(p.1, p.1 + (p.2 - p.1 + 1) / 2), (p.1 + (p.2 - p.1 + 1) / 2, p.2)})

/-- Halving intervals (any depth) of length `k`. -/
noncomputable def cpIvK (m k : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (m + 1)) ×ˢ (range (m + 1))).filter (fun p => (∃ d, p ∈ cpIv m d) ∧ p.2 - p.1 = k)

/-- Candidate space: span of the placed products over the halving intervals of length `k`. -/
noncomputable def cpSpan (col : ι → ℕ) (a : Θ → ι → ℝ) (m k : ℕ) : Submodule ℝ ((Fin k → ι) → ℝ) :=
  Submodule.span ℝ (Set.range (fun t : ((univ : Finset Θ) ×ˢ cpIvK m k : Finset (Θ × (ℕ × ℕ))) =>
    cpTen col (a t.1.1) t.1.2.1 t.1.2.2 k))

end ColourProduct

end GwExponent.Algebra
