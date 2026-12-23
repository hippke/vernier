-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeDefs

/-!
# Structured multilinear circuits: shared definitions (part `Str`)

Source: `SPLIT.md` sect. 2 (Lemma 2.0, Def. SC, Lemma 2.1, Thm 1, Cor 1, scope paragraph).
Definitions only, no theorems. Built on part `Tree` (`TreeDefs`: `SplitSys`, `TreeS`, `gateTen`) and part `Circ`.

## Structure (the class of circuits)
* `sqVal C g = sqI.val C.gates g`: the squarefree coefficients `S ↦ [x^S] p_g` of gate `g` (part `Circ`'s `sqI`).
  `sqOpd C t o`: the same for an operand `o` read at gate position `t` (forward references read `0`, as in `Interp`).
* `IsSplitRule sp`: `sp M` is a proper nonempty part of `M` whenever `|M| ≥ 2` (a fixed hierarchy of
  letter-set splits: SPLIT's map `Π`, oriented: `Π(M) = (sp M, M \ sp M)`).
* `Structured C sp` (semantic form, used in the proofs): `sp` is a split rule, and at every product gate
  `t = mul a b`, any two nonempty letter sets `T1, T2` carried by `a` resp. `b` (nonzero squarefree coefficient)
  are disjoint and are split by the rule as `sp (T1 ∪ T2) = T1`. This is SPLIT's split consistency (SC) in
  coefficient form: every product of two nonempty parts splits its letter set the way the fixed rule does.
* `StructuredSyn C sp` (syntactic form, decidable: finite quantifiers over subsets of the syntactic supports
  `suppOpd`): at every product gate the operands' syntactic supports are disjoint and every pair of nonempty
  subsets is split by the rule. `StructuredSyn → Structured` (`StrSyn`).
* `trieSplit addr dep`: the split rule of a binary trie of depth `dep` over integer addresses (the vtree of
  SPLIT's "structured" example when the vtree is a complete binary tree): split `M` at the highest address bit
  `topBit` on which two letters of `M` differ; the part with bit `0` comes first. With colour-major addresses
  (`addr i = colour(i) · 2^e + index`), the top `dep - e` levels are a balanced binary tree of colour classes.

## The split datum (SPLIT Lemma 2.1: a function of the letter set)
For a letter set `M` with `|M| = k` and `θ = k - b`:
* `coreSet sp θ M`: iterate `M ↦` the part of `sp`'s split with more than `θ` letters (left part first),
  until neither part has more than `θ` letters (TREE's path `P_0` down to `v_last`).
* `Stops sp θ K`: neither part of the split of `K` has more than `θ` letters.
* Case 1 (`IsD1 sp θ M A`): one part of the split of `K = coreSet sp θ M` has `< 8` letters (it joins the free
  rows), the other part `A = sel1 sp θ M` has `≥ 8` letters and is the only big child.
* Case 2 (`IsD2 sp θ M A B`): both parts have `≥ 8` letters, `A = sp K`, `B = K \ sp K` (ordered children).
* `strD1 sp b k f`, `strD2 sp b k f k1`: the split maps of Thm 1: restriction (coordinate projection, a mask)
  of a tensor on `Fin k` to the injective words whose letter set has the datum of the class, in the canonical
  placement (free rows first; then the child rows `≥ f` in case 1; then `A` on rows `[f, f + k1)` and `B` on
  rows `≥ f + k1` in case 2). This is SPLIT's `D_π = P_{Ω_π}` at the class representative.

## Expressions and the colour-coded detector family (membership example)
`SExpr` (formulas), `SExpr.supp`, `SExpr.evalR`, `SExpr.OK sp` (every product node satisfies the syntactic
condition), `compileE` (append the gates of an expression to a gate list; post-order), `SExpr.toCirc`.
`linE a S = ∑_{i ∈ S} a_i x_i`, `prodE lin t p` = product of `lin c` over the `2^t` colours `c` of the
dyadic block `p` (multiplied along the balanced binary tree), `sumE`, `colourList addr e c`
(letters of colour `c`, i.e. `addr i / 2^e = c`), and
`ccExpr l wt a addr d e = ∑_{θ ∈ l} wt θ · ∏_{c < 2^d} (∑_{i : colour c} a θ i · x_i)`:
the colour-coded matched-filter product / power-sum detector shape with a linear front end on each class.
-/

open Finset

namespace GwExponent.Algebra

section Structure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squarefree coefficients of gate `g`: `S ↦ [x^S] p_g`. -/
def sqVal (C : Circuit ι) (g : ℕ) : Finset ι → ℝ := sqI.val C.gates g

/-- Squarefree coefficients of the operand `o` read at gate position `t`. -/
def sqOpd (C : Circuit ι) (t : ℕ) (o : Opd ι) : Finset ι → ℝ := sqI.opd (sqI.pre C.gates t) o

/-- A split rule: `sp M` is a proper nonempty part of `M` when `|M| ≥ 2`. -/
def IsSplitRule (sp : Finset ι → Finset ι) : Prop :=
  ∀ M : Finset ι, 2 ≤ M.card → sp M ⊆ M ∧ (sp M).Nonempty ∧ sp M ≠ M

/-- Structured (split-consistent multilinear) circuit, semantic form. -/
def Structured (C : Circuit ι) (sp : Finset ι → Finset ι) : Prop :=
  IsSplitRule sp ∧
    ∀ (t : ℕ) (a b : Opd ι), C.gates[t]? = some (Gate.mul a b) →
      ∀ T1 T2 : Finset ι, T1.Nonempty → T2.Nonempty → sqOpd C t a T1 ≠ 0 → sqOpd C t b T2 ≠ 0 →
        Disjoint T1 T2 ∧ sp (T1 ∪ T2) = T1

/-- Indicator that the operand `o` is the gate `g`. -/
def opdG (o : Opd ι) (g : ℕ) : ℝ :=
  match o with
  | .gate k => if k = g then 1 else 0
  | _ => 0

/-- Product term of gate `t` at the ordered pair of letter sets `(A, B)`: `[x^A] a_t · [x^B] b_t` (`0` unless `t` is a
product gate). -/
def mulPair (C : Circuit ι) (t : ℕ) (A B : Finset ι) : ℝ :=
  match C.gates[t]? with
  | some (Gate.mul a b) => sqOpd C t a A * sqOpd C t b B
  | _ => 0

/-- Left operand big: coefficient of gate `g'` (a valid earlier gate) times the right operand on the small set `S`. -/
def lamL (C : Circuit ι) (t g' : ℕ) (S : Finset ι) : ℝ :=
  match C.gates[t]? with
  | some (Gate.mul a b) => if g' < t then opdG a g' * sqOpd C t b S else 0
  | _ => 0

/-- Right operand big: the left operand on the small set `S` times the coefficient of gate `g'`. -/
def lamR (C : Circuit ι) (t g' : ℕ) (S : Finset ι) : ℝ :=
  match C.gates[t]? with
  | some (Gate.mul a b) => if g' < t then sqOpd C t a S * opdG b g' else 0
  | _ => 0

/-- Both operands big: `[a_t = gate g1] [b_t = gate g2]` (valid earlier gates). -/
def mu2 (C : Circuit ι) (t g1 g2 : ℕ) : ℝ :=
  match C.gates[t]? with
  | some (Gate.mul a b) => if g1 < t ∧ g2 < t then opdG a g1 * opdG b g2 else 0
  | _ => 0

/-- Syntactic support semantics: the set of letters reachable from a gate. -/
def suppI : Interp ι (Finset ι) where
  add := (· ∪ ·)
  mul := (· ∪ ·)
  var := fun i => {i}
  const := fun _ => ∅
  zero := ∅

/-- Syntactic support of the operand `o` read at gate position `t`. -/
def suppOpd (C : Circuit ι) (t : ℕ) (o : Opd ι) : Finset ι := suppI.opd (suppI.pre C.gates t) o

/-- Structured circuit, syntactic (decidable) form. -/
def StructuredSyn (C : Circuit ι) (sp : Finset ι → Finset ι) : Prop :=
  IsSplitRule sp ∧
    ∀ (t : ℕ) (a b : Opd ι), C.gates[t]? = some (Gate.mul a b) →
      Disjoint (suppOpd C t a) (suppOpd C t b) ∧
        ∀ T1 ⊆ suppOpd C t a, ∀ T2 ⊆ suppOpd C t b, T1.Nonempty → T2.Nonempty → sp (T1 ∪ T2) = T1

/-- Highest bit `≤ dep` on which two addresses of `M` differ (`0` if there is none). -/
noncomputable def topBit (addr : ι → ℕ) (dep : ℕ) (M : Finset ι) : ℕ := by
  classical
  exact Nat.findGreatest (fun t => ∃ i ∈ M, ∃ i' ∈ M, (addr i).testBit t ≠ (addr i').testBit t) dep

/-- Binary-trie split rule: the letters of `M` whose address has bit `topBit` equal to `0`. -/
noncomputable def trieSplit (addr : ι → ℕ) (dep : ℕ) (M : Finset ι) : Finset ι :=
  M.filter (fun i => (addr i).testBit (topBit addr dep M) = false)

end Structure

section Datum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Iterated split: follow the part with more than `θ` letters (left part first) while there is one. -/
def coreSet (sp : Finset ι → Finset ι) (θ : ℕ) (M : Finset ι) : Finset ι :=
  if h1 : 2 ≤ M.card ∧ θ < (sp M).card ∧ (sp M).card < M.card then coreSet sp θ (sp M)
  else if h2 : 2 ≤ M.card ∧ θ < (M \ sp M).card ∧ (M \ sp M).card < M.card then coreSet sp θ (M \ sp M)
  else M
termination_by M.card
decreasing_by
  · exact h1.2.2
  · exact h2.2.2

/-- Neither part of the split of `K` has more than `θ` letters. -/
def Stops (sp : Finset ι → Finset ι) (θ : ℕ) (K : Finset ι) : Prop :=
  ¬ θ < (sp K).card ∧ ¬ θ < (K \ sp K).card

/-- The big child of a case-1 datum: the part of the split of the core that is not small. -/
def sel1 (sp : Finset ι → Finset ι) (θ : ℕ) (M : Finset ι) : Finset ι :=
  if (coreSet sp θ M \ sp (coreSet sp θ M)).card < 8 then sp (coreSet sp θ M)
  else coreSet sp θ M \ sp (coreSet sp θ M)

/-- Case-1 datum of `M` with big child `A` (the other part of the core's split has `< 8` letters). -/
def IsD1 (sp : Finset ι → Finset ι) (θ : ℕ) (M A : Finset ι) : Prop :=
  A = sel1 sp θ M ∧ 8 ≤ A.card ∧
    ((coreSet sp θ M \ sp (coreSet sp θ M)).card < 8 ∨ (sp (coreSet sp θ M)).card < 8)

/-- Case-2 datum of `M` with ordered big children `A = sp K`, `B = K \ sp K`, both with `≥ 8` letters. -/
def IsD2 (sp : Finset ι → Finset ι) (θ : ℕ) (M A B : Finset ι) : Prop :=
  A = sp (coreSet sp θ M) ∧ B = coreSet sp θ M \ sp (coreSet sp θ M) ∧ 8 ≤ A.card ∧ 8 ≤ B.card

/-- Rows `r` of `Fin k` with `f ≤ r`. -/
def rowsGe (k f : ℕ) : Finset (Fin k) := univ.filter (fun r => f ≤ r.val)

/-- Rows `r` of `Fin k` with `a ≤ r < c`. -/
def rowsIco (k a c : ℕ) : Finset (Fin k) := univ.filter (fun r => a ≤ r.val ∧ r.val < c)

/-- Pointwise mask by a predicate, as a linear map. -/
noncomputable def maskL {α : Type*} (P : α → Prop) : (α → ℝ) →ₗ[ℝ] (α → ℝ) := by
  classical
  exact LinearMap.pi (fun w => if P w then LinearMap.proj w else 0)

/-- Thm 1's case-1 split map at the class `(k, f)`: canonical placement, child on the rows `≥ f`. -/
noncomputable def strD1 (sp : Finset ι → Finset ι) (b k f : ℕ) :
    ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ) :=
  maskL (fun w : Fin k → ι => Function.Injective w ∧
    IsD1 sp (k - b) (univ.image w) ((rowsGe k f).image w))

/-- Thm 1's case-2 split map at the class `(k, f, k1)`: `A` on rows `[f, f + k1)`, `B` on rows `≥ f + k1`. -/
noncomputable def strD2 (sp : Finset ι → Finset ι) (b k f k1 : ℕ) :
    ((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ) :=
  maskL (fun w : Fin k → ι => Function.Injective w ∧
    IsD2 sp (k - b) (univ.image w) ((rowsIco k f (f + k1)).image w) ((rowsGe k (f + k1)).image w))

end Datum

section Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generators of block `i` at size `k`: the generators `G k a` with `β k a = i` (the others replaced by `0`). -/
def blkFam {r : ℕ} (G : (k : ℕ) → Fin r → (Fin k → ι) → ℝ) (β : (k : ℕ) → Fin r → Fin r) (k : ℕ) (i : Fin r) :
    Fin r → (Fin k → ι) → ℝ :=
  fun a => if β k a = i then G k a else 0

/-- Block split system (SPLIT Thm 3, (B1)-(B3)) in size form: at every size `k` the `r` generators `G k a` are
grouped into blocks `β k a ∈ Fin r` (block `i` = span of its generators; total dimension `≤ r`). For every
block `i` at a split size `k ∈ [k_L, jhi]` and every `x` in it: (B1) the decomposition identity with one map per
class and child block (tuple); ranges in `H_f ⊗ block` (case 1) resp. `H_f ⊗ block ⊗ block` (case 2);
(B3) `√ω_κ · ∑_{child blocks} ‖D x‖ ≤ N_b ‖x‖` (l2 inside a block, l1 over the child-block tuples).
Equivariance (B2) is not needed in size form (as for `SplitSys`). (B4) is `BlockRoot`. `SplitSys` is the
one-block case. Not used by the Str proofs (Thm 1 fits `SplitSys` directly); provided for part `Sr`. -/
def BlockSplitSys {r : ℕ} (G : (k : ℕ) → Fin r → (Fin k → ι) → ℝ) (β : (k : ℕ) → Fin r → Fin r)
    (b jhi : ℕ) (Nb : ℝ)
    (D1 : (k : ℕ) → ℕ → Fin r → Fin r → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ)))
    (D2 : (k : ℕ) → ℕ → ℕ → Fin r → Fin r → Fin r → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))) : Prop :=
  ∀ k, kLeaf b ≤ k → k ≤ jhi → ∀ i : Fin r, ∀ x, InSpanG (blkFam G β k i) x →
    (∀ y : ι → ℝ, tEval x y =
        ∑ f ∈ Icc b (b + 6), (w1 k f : ℝ) * ∑ i' : Fin r, tEval (D1 k f i i' x) y +
        ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
          (w2 k f k1 : ℝ) * ∑ i1 : Fin r, ∑ i2 : Fin r, tEval (D2 k f k1 i i1 i2 x) y) ∧
    (∀ f ∈ Icc b (b + 6), (∀ i' : Fin r, IsSplit1 f (blkFam G β (k - f) i') (D1 k f i i' x)) ∧
        Real.sqrt (w1 k f : ℝ) * ∑ i' : Fin r, tNorm (D1 k f i i' x) ≤ Nb * tNorm x) ∧
    (∀ f ∈ range b, ∀ k1 ∈ Icc 8 (k - f - 8),
        (∀ i1 i2 : Fin r, IsSplit2 f (blkFam G β k1 i1) (blkFam G β (k - f - k1) i2) (D2 k f k1 i i1 i2 x)) ∧
        Real.sqrt (w2 k f k1 : ℝ) * ∑ i1 : Fin r, ∑ i2 : Fin r, tNorm (D2 k f k1 i i1 i2 x) ≤ Nb * tNorm x)

/-- (B4): the output tensor `P_j` lies in one block at size `j`. -/
def BlockRoot {r : ℕ} (G : (k : ℕ) → Fin r → (Fin k → ι) → ℝ) (β : (k : ℕ) → Fin r → Fin r) (j : ℕ)
    (P : (Fin j → ι) → ℝ) : Prop :=
  ∃ i0 : Fin r, InSpanG (blkFam G β j i0) P

end Block

section Expr

/-- Arithmetic formulas over the letters `ι`. -/
inductive SExpr (ι : Type*) where
  | var (i : ι)
  | const (c : ℝ)
  | add (e1 e2 : SExpr ι)
  | mul (e1 e2 : SExpr ι)

variable {ι : Type*} [DecidableEq ι]

/-- Syntactic support of a formula. -/
def SExpr.supp : SExpr ι → Finset ι
  | .var i => {i}
  | .const _ => ∅
  | .add e1 e2 => e1.supp ∪ e2.supp
  | .mul e1 e2 => e1.supp ∪ e2.supp

/-- Value of a formula in an interpretation. -/
def SExpr.evalI {V : Type*} (I : Interp ι V) : SExpr ι → V
  | .var i => I.var i
  | .const c => I.const c
  | .add e1 e2 => I.add (e1.evalI I) (e2.evalI I)
  | .mul e1 e2 => I.mul (e1.evalI I) (e2.evalI I)

/-- Real value of a formula at `y`. -/
def SExpr.evalR (y : ι → ℝ) : SExpr ι → ℝ
  | .var i => y i
  | .const c => c
  | .add e1 e2 => e1.evalR y + e2.evalR y
  | .mul e1 e2 => e1.evalR y * e2.evalR y

/-- Every product node splits its letter sets the way `sp` does (syntactic condition). -/
def SExpr.OK (sp : Finset ι → Finset ι) : SExpr ι → Prop
  | .var _ => True
  | .const _ => True
  | .add e1 e2 => e1.OK sp ∧ e2.OK sp
  | .mul e1 e2 => e1.OK sp ∧ e2.OK sp ∧ Disjoint e1.supp e2.supp ∧
      ∀ T1 ⊆ e1.supp, ∀ T2 ⊆ e2.supp, T1.Nonempty → T2.Nonempty → sp (T1 ∪ T2) = T1

/-- Append the gates of a formula (post-order) to `gs`; returns the new list and the formula's operand. -/
def compileE : SExpr ι → List (Gate ι) → List (Gate ι) × Opd ι
  | .var i, gs => (gs, .var i)
  | .const c, gs => (gs, .const c)
  | .add e1 e2, gs =>
      let r1 := compileE e1 gs
      let r2 := compileE e2 r1.1
      (r2.1 ++ [Gate.add r1.2 r2.2], .gate r2.1.length)
  | .mul e1 e2, gs =>
      let r1 := compileE e1 gs
      let r2 := compileE e2 r1.1
      (r2.1 ++ [Gate.mul r1.2 r2.2], .gate r2.1.length)

/-- The circuit of a formula. -/
def SExpr.toCirc (e : SExpr ι) : Circuit ι := ⟨(compileE e []).1, (compileE e []).2⟩

/-- `∑_{i ∈ S} a_i x_i` (list order). -/
def linE (a : ι → ℝ) : List ι → SExpr ι
  | [] => .const 0
  | i :: S => .add (.mul (.const (a i)) (.var i)) (linE a S)

/-- Product of `lin c` over the colours `c ∈ [p 2^t, (p+1) 2^t)`, along the balanced binary tree. -/
def prodE (lin : ℕ → SExpr ι) : ℕ → ℕ → SExpr ι
  | 0, p => lin p
  | t + 1, p => .mul (prodE lin t (2 * p)) (prodE lin t (2 * p + 1))

/-- Sum of `F θ` over a list of labels. -/
def sumE {Θ : Type*} (F : Θ → SExpr ι) : List Θ → SExpr ι
  | [] => .const 0
  | θ :: l => .add (F θ) (sumE F l)

/-- Letters of colour `c` (`addr i / 2^e = c`), as a list. -/
noncomputable def colourList [Fintype ι] (addr : ι → ℕ) (e c : ℕ) : List ι :=
  (univ.filter (fun i => addr i / 2 ^ e = c)).toList

/-- Colour-coded matched-filter product: `∑_{θ ∈ l} wt θ · ∏_{c < 2^d} ∑_{i : colour c} a θ i x_i`. -/
noncomputable def ccExpr [Fintype ι] {Θ : Type*} (l : List Θ) (wt : Θ → ℝ) (a : Θ → ι → ℝ)
    (addr : ι → ℕ) (d e : ℕ) : SExpr ι :=
  sumE (fun θ => .mul (.const (wt θ)) (prodE (fun c => linE (a θ) (colourList addr e c)) d 0)) l

end Expr

end GwExponent.Algebra
