-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircDefs
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Spine chains and tensor trains for circuits with reuse: shared definitions (part `Spine`)

Source: `MLS.md` sect. 2 (polarisation, Lemma 2.1), sect. 3 (spine chains,
Lemma 3.1, Lemma 3.2), sect. 4 (Lemma 4.1, Thm 4.2, Thm 4.3, Cor 4.4). Definitions only, no theorems.

## Polarisation (MLS sect. 2)
Rows are positions `Fin j`, every row carries a full copy of the letters `ι`. A tensor on the row set `I` is a
function of full words `w : Fin j → ι` that depends only on the rows in `I` (the convention of part `Circ`).
`polI j` is the polarised component semantics: the value at the row set `I` is the coefficient tensor of the
`I`-set-multilinear part of `p(∑_k x_{·,k})`; an input `x_i` is `[I = {k}] [w k = i]`, a constant `c` is
`[I = ∅] c`, the product is the row convolution `rconv` (part `Circ`). `polTensor C j` = `P_j` (rows `univ`).

## Spine chains (MLS sect. 3)
`spI j` (values `SpVal`): pairs (components, chain values). The chain value `p.2 I n0 (S :: rest) w` is the sum
over the parse trees of `(g, I)` whose heavy path (at a product follow the factor with more rows, ties: left)
first reaches a node with `≤ 2 n0 / 3` rows at the row set `S`, and whose chain below `S` (thresholds
`2|S|/3`, ...) is `rest`. `spv p I n0 []` is the component `p.1 I` (all parse trees). The product rule is `spMul`:
the heavy factor recurses while its row set has more than `2 n0 / 3` rows (`spStop`), otherwise it stops; it
contributes only if its row set is the chain's next set `S`, with the chain value `spv · S |S| rest`.
`chainTerm C c` = `T_c` (MLS Lemma 3.1 (b)); `bondGen C S rest h` = `A^{c,t}_h` (MLS Lemma 3.1 (c)) for the
gate `h` at the chain level with row set `S` and lower chain `rest`.
`chainsFrom d n0 U`: lists `[S_1, …, S_d]` with `S_1 ⊆ U`, `n0 < 3|S_1| ≤ 2 n0`, and recursively below `S_1`
with `n0 := |S_1|`. `chains j d = chainsFrom d j univ` = `Ch_d(j)`.
Shapes: `shapeOf c = c.map card`; `lists d N` = all lists of length `d` with entries `≤ N`;
`iseg j n` = the initial segment `{c : c < n}`; `canonChain j σ` = the chain of initial segments of shape `σ`.

## Trains on prefix words (MLS sect. 4, Lemma 4.1)
Block lengths `ℓ 0, ℓ 1, …`; `pl ℓ t = ℓ 0 + … + ℓ t` (definitionally `pl ℓ (t+1) = pl ℓ t + ℓ (t+1)`, so a
word of length `pl ℓ (t+1)` is `Fin.append u v` with `u` of length `pl ℓ t`). Tensors on words of length `n`
are functions `(Fin n → ι) → ℝ`; `tEval`, `tNormSq` (part `Cut`) are the matched response and the squared norm.
`wInner` is the inner product; `IsONZ ψ`: pairwise orthogonal, each of squared norm `0` or `1`
(an orthonormal basis of a subspace of dimension `≤ s`, padded with zeros to `s` vectors).
`coreT ψ ψ' k k'` = `φ_{k k'}` (the isometric core between two levels), `coreM` = `M_t(θ)`, `bvec` = `b^(t)(θ)`.
`extW i0 a` extends a prefix word `a : Fin n → ι` to a full word on `Fin j` (letter `i0` on the rows `≥ n`).

## Constants of Thm 4.2 / 4.3
`dSp j = ⌊log₃ (j/8)⌋` (MLS's `d_j`), `spineMass j d s C0 τ = (j+1)^d · d · s · C0 / τ` (shape count `(j+1)^d`
instead of MLS's `(j/3+1)^d`), `tauJ c W N h j d = min 1 ((c √(j!) / (8 W N h^j))^(2/d))`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Polar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polarised component of the input `x_i` at the row set `I`: `[I = {k}] [w k = i]`. -/
noncomputable def polVar {j : ℕ} (i : ι) (I : Finset (Fin j)) (w : Fin j → ι) : ℝ := by
  classical
  exact if ∃ k, I = {k} ∧ w k = i then 1 else 0

/-- Polarised component of a constant: `[I = ∅] c`. -/
noncomputable def polConst {j : ℕ} (c : ℝ) (I : Finset (Fin j)) (_w : Fin j → ι) : ℝ := by
  classical
  exact if I = ∅ then c else 0

/-- Polarised component semantics (MLS sect. 2): rows are positions, each row a full copy of the letters. -/
noncomputable def polI (j : ℕ) : Interp ι (Finset (Fin j) → (Fin j → ι) → ℝ) where
  add := fun P Q I w => P I w + Q I w
  mul := rconv
  var := polVar
  const := polConst
  zero := fun _ _ => 0

/-- `P_j`: the polarised coefficient tensor of the output on all `j` rows. -/
noncomputable def polTensor (C : Circuit ι) (j : ℕ) : (Fin j → ι) → ℝ := (polI j).run C univ

/-- The substitution `x_i ↦ ∑_k x_{(i,k)}` (one copy of every letter per row). -/
noncomputable def polSub (j : ℕ) (i : ι) : MvPolynomial (ι × Fin j) ℝ := ∑ k : Fin j, MvPolynomial.X (i, k)

/-- Polarised components of a formal polynomial: coefficient of `∏_{k ∈ I} x_{(w k, k)}` in `p(∑_k x_{·,k})`. -/
noncomputable def polMap (j : ℕ) (p : MvPolynomial ι ℝ) (I : Finset (Fin j)) (w : Fin j → ι) : ℝ :=
  (MvPolynomial.aeval (polSub j) p).coeff (sqMono (I.image (fun k => (w k, k))))

end Polar

section Spine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Values of the chain semantics: (components by row set, chain values by (row set, threshold size, chain)). -/
abbrev SpVal (ι : Type*) (j : ℕ) :=
  (Finset (Fin j) → (Fin j → ι) → ℝ) ×
    (Finset (Fin j) → ℕ → List (Finset (Fin j)) → (Fin j → ι) → ℝ)

/-- Chain value; the empty chain gives the whole component. -/
noncomputable def spv (p : SpVal ι j) (I : Finset (Fin j)) (n0 : ℕ) : List (Finset (Fin j)) → (Fin j → ι) → ℝ
  | [] => p.1 I
  | S :: rest => p.2 I n0 (S :: rest)

/-- Contribution of the heavy factor on the row set `H`: recurse while `3|H| > 2 n0`, else stop at `H = S`. -/
noncomputable def spStop (p : SpVal ι j) (H : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j))
    (rest : List (Finset (Fin j))) (w : Fin j → ι) : ℝ :=
  if 2 * n0 < 3 * H.card then p.2 H n0 (S :: rest) w
  else if H = S then spv p S S.card rest w else 0

/-- Product in the chain semantics (heavy factor = more rows, ties: left). -/
noncomputable def spMul (p q : SpVal ι j) : SpVal ι j :=
  (rconv p.1 q.1, fun I n0 ch w =>
    match ch with
    | [] => 0
    | S :: rest =>
      ∑ I1 ∈ I.powerset,
        (if (I \ I1).card ≤ I1.card then spStop p I1 n0 S rest w * q.1 (I \ I1) w
          else p.1 I1 w * spStop q (I \ I1) n0 S rest w))

/-- Chain semantics (MLS Lemma 3.1). -/
noncomputable def spI (j : ℕ) : Interp ι (SpVal ι j) where
  add := fun p q => (fun I w => p.1 I w + q.1 I w, fun I n0 ch w => p.2 I n0 ch w + q.2 I n0 ch w)
  mul := spMul
  var := fun i => (polVar i, fun _ _ _ _ => 0)
  const := fun c => (polConst c, fun _ _ _ _ => 0)
  zero := (fun _ _ => 0, fun _ _ _ _ => 0)

/-- `T_c`: the chain term of the output for the chain `c = [S_1, …, S_d]` (rows `univ`, threshold `j`). -/
noncomputable def chainTerm (C : Circuit ι) (c : List (Finset (Fin j))) : (Fin j → ι) → ℝ :=
  spv ((spI j).run C) univ j c

/-- `A^{c,t}_h`: chain value of gate `h` at the chain level with row set `S` and lower chain `rest`. -/
noncomputable def bondGen (C : Circuit ι) (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (h : ℕ) :
    (Fin j → ι) → ℝ :=
  spv ((spI j).val C.gates h) S S.card rest

end Spine

section Chains

variable {j : ℕ}

/-- Chains `[S_1, …, S_d]` below `U` with `n0 < 3|S_1| ≤ 2 n0`, then recursively below `S_1` with `n0 = |S_1|`. -/
noncomputable def chainsFrom : ℕ → ℕ → Finset (Fin j) → Finset (List (Finset (Fin j)))
  | 0, _, _ => {[]}
  | d + 1, n0, U => by
    classical
    exact (U.powerset.filter (fun S => n0 < 3 * S.card ∧ 3 * S.card ≤ 2 * n0)).biUnion
      (fun S => (chainsFrom d S.card S).image (List.cons S))

/-- `Ch_d(j)`: the spine chains of depth `d` on `j` rows. -/
noncomputable def chains (j d : ℕ) : Finset (List (Finset (Fin j))) := chainsFrom d j univ

/-- Shape of a chain: the list of its sizes. -/
def shapeOf (c : List (Finset (Fin j))) : List ℕ := c.map Finset.card

/-- All lists of length `d` with entries `≤ N`. -/
def lists : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | d + 1, N => (range (N + 1)).biUnion (fun m => (lists d N).image (List.cons m))

/-- Initial segment `{c : c < n}` of `Fin j`. -/
def iseg (j n : ℕ) : Finset (Fin j) := univ.filter (fun c : Fin j => c.val < n)

/-- The chain of initial segments with shape `σ`. -/
def canonChain (j : ℕ) (σ : List ℕ) : List (Finset (Fin j)) := σ.map (iseg j)

/-- Image of a chain under a row permutation. -/
def permChain (π : Equiv.Perm (Fin j)) (c : List (Finset (Fin j))) : List (Finset (Fin j)) :=
  c.map (Finset.map π.toEmbedding)

/-- Bottom-up block lengths of a shape `σ = [n_1, …, n_d]`: `blk σ 0 = n_d`, `blk σ t = n_{d-t} - n_{d-t+1}`. -/
def blk (σ : List ℕ) (t : ℕ) : ℕ := σ.getD (σ.length - 1 - t) 0 - σ.getD (σ.length - t) 0

end Chains

section Train

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Prefix lengths `pl ℓ t = ℓ 0 + ℓ 1 + … + ℓ t` (definitionally `pl ℓ (t+1) = pl ℓ t + ℓ (t+1)`). -/
def pl (ℓ : ℕ → ℕ) : ℕ → ℕ
  | 0 => ℓ 0
  | t + 1 => pl ℓ t + ℓ (t + 1)

/-- Inner product of two tensors on words of length `n`. -/
def wInner {n : ℕ} (F G : (Fin n → ι) → ℝ) : ℝ := ∑ w : Fin n → ι, F w * G w

/-- Orthonormal-or-zero family: pairwise orthogonal, every squared norm `0` or `1`. -/
def IsONZ {n s : ℕ} (ψ : Fin s → (Fin n → ι) → ℝ) : Prop :=
  (∀ k k', k ≠ k' → wInner (ψ k) (ψ k') = 0) ∧ ∀ k, wInner (ψ k) (ψ k) = 0 ∨ wInner (ψ k) (ψ k) = 1

/-- Isometric core `φ_{k k'}(v) = ∑_u ψ_k(u) ψ'_{k'}(u ++ v)`. -/
def coreT {a b s : ℕ} (ψ : Fin s → (Fin a → ι) → ℝ) (ψ' : Fin s → (Fin (a + b) → ι) → ℝ) (k k' : Fin s)
    (v : Fin b → ι) : ℝ :=
  ∑ u : Fin a → ι, ψ k u * ψ' k' (Fin.append u v)

/-- Core matrix `M(y)_{k k'} = ⟨φ_{k k'}, y^{⊗b}⟩`. -/
noncomputable def coreM {a b s : ℕ} (ψ : Fin s → (Fin a → ι) → ℝ) (ψ' : Fin s → (Fin (a + b) → ι) → ℝ)
    (y : ι → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  fun k k' => tEval (coreT ψ ψ' k k') y

/-- Coefficient vector `b(y)_k = ⟨ψ_k, y^{⊗n}⟩`. -/
noncomputable def bvec {n s : ℕ} (ψ : Fin s → (Fin n → ι) → ℝ) (y : ι → ℝ) : Fin s → ℝ :=
  fun k => tEval (ψ k) y

/-- Extension of a prefix word to a full word on `Fin j` (letter `i0` on the rows `≥ n`). -/
def extW {j n : ℕ} (i0 : ι) (a : Fin n → ι) : Fin j → ι :=
  fun c => if h : c.val < n then a ⟨c.val, h⟩ else i0

end Train

/-- MLS's chain depth `d_j = ⌊log₃ (j / 8)⌋`. -/
def dSp (j : ℕ) : ℕ := Nat.log 3 (j / 8)

/-- Mass budget of Thm 4.2: `(j+1)^d · d · s · C0 / τ`. -/
noncomputable def spineMass (j d s : ℕ) (C0 τ : ℝ) : ℝ := ((j : ℝ) + 1) ^ d * d * s * C0 / τ

/-- Level of Thm 4.3: `τ_j = min 1 ((c √(j!) / (8 W N h^j))^(2/d))`. -/
noncomputable def tauJ (c W N h : ℝ) (j d : ℕ) : ℝ :=
  min 1 ((c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j)) ^ ((2 : ℝ) / d))

end GwExponent.Algebra
