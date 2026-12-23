-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs

/-!
# Spine theorem without multilinear output: shared definitions (part `SpX`)

Source: `SPINE2.md` sect. 1 (cumulants of a ±1 variable), sect. 2.1 (patterns,
Lemma 2.2), sect. 2.3 (letter-bond train lemma, Lemma 2.4). Definitions only, no theorems.

## Cumulants (SPINE2 sect. 1)
`momP n` is the moment polynomial `E X^n = m^(n mod 2)` of a ±1 variable with mean `m`.
`kapP n` is the `n`-th cumulant polynomial, defined by the moment recursion (block of the first element has
size `k + 1`): `κ_{n+1} = M_{n+1} - ∑_{k < n} C(n, k) κ_{k+1} M_{n-k}`. This equals SPINE2's
`K_m^{(n)}(0)` with `K_m(y) = ln(cosh y + m sinh y)` (checked numerically, `spx_numerics/test_patterns.py`);
the Lean development never needs the logarithm. `kapC b e` = SPINE2's `κ_{b,e}` (coefficient of `m^e`).

## Patterns (SPINE2 sect. 2.1)
A pattern on a position set `s` is a list of pairs `(B, e)`: the blocks `B` of a set partition of `s`, listed by
increasing least element (the first block contains `min s`), each with an admissible `e ∈ admE |B|`
(`e ≤ |B|`, `e ≡ |B| mod 2`, `e = 1` on singletons). `patsN n s` builds them by structural recursion on a fuel
`n` (`patsFrom s = patsN s.card s`), so sums over patterns split by `biUnion` exactly as the moment recursion.
`patLam P T μ = Λ_{π,e}(T)(μ) = ∑_i T i ∏_{(B,e) ∈ P} blkF μ i B e`, where `blkF μ i B e = ∑_l [i ≡ l on B] μ_l^e`
(for nonempty `B`: `μ_{i_B}^e` if `i` is constant on `B`, else `0`). The letters of different blocks are free
(they may coincide): no distinctness, no Möbius terms. `patKap P = ∏ κ_{|B|, e}`, `patDeg P = ∑ e`.

## Letter-bond trains (SPINE2 sect. 2.3), abstract form
Train blocks `t = 0, …, D` of lengths `ℓ t` on prefix words (`pl ℓ`, part `Spine`), then a final block of length
`b`. Bonds are `Fin nb`; a letter assignment is `asg : Fin nb → ι`. Block `t` carries a test function
`g t asg : (Fin (ℓ t) → ι) → ℝ` (depending on `asg` only through the bonds `M t` meeting block `t`), the final block
`gF asg`. `prodG g asg t u = ∏_{t' ≤ t} g t' asg (block t' of u)`; `lamG g gF asg T` is the fixed-letter contraction and
`lamTot g gF T = ∑_asg lamG g gF asg T` the contraction with all bond letters summed (bonds are free `l²` indices).
`BondDep M F`: `F asg` depends only on `asg` restricted to `M`. `sumOn i0 M F = ∑_{asg : M → ι} F (asg, i0 off M)`.

## In-place contraction of internal traces (SPINE2 sect. 2.3, `C_t`)
`contrT i0 Z T w = [w = i0 on Z] ∑_{v} [v = w off Z] [v constant on every trace block] T v`, here written for one
trace block `Z` (`contr1`); positions of a contracted block keep their place and carry the dummy letter `i0`,
so prefix-word nesting is untouched.

## Weighted spine chains (SPINE2 sect. 2.2, Lemma 2.3)
`spIW wt`, `chainTermW wt`, `bondGenW wt`, `chainsW wt`: Spine's `spI`, `chainTerm`, `bondGen`, `chains` with every
row count `|S|` replaced by the weight `wsum wt S` (heavy factor = larger weight, ties left; stop at the first node of
weight `≤ 2 n0 / 3`). `cblk U c` lists the train blocks of a chain (context first, innermost set last).

## The contracted chain-norm hypothesis (N_X) (SPINE2 Thm 2.5)
`wtStd P` (weight `1` on the first `e(B)` positions of every block), `IsTrace c` (block with `e = 0` inside one train
block of `c`), `contrPC i0 P c` (contraction of those traces), `IsActive C P` (`Λ_P(P_D) ≢ 0`), and
`nXSum i0 C Dmax j = ∑_{D ≤ Dmax} (1/D!) ∑_{active P, deg P = j} |κ_P| ∑_{c ∈ Ch^{wtStd P}_{d_j}} ‖C_{P,c} T^{wtStd P}_c‖`.
(N_X) is `nXSum ≤ N'' σ / √(j!)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Cumulant

/-- Moment polynomial of a ±1 variable with mean `m`: `m` for odd `n`, `1` for even `n`. -/
noncomputable def momP (n : ℕ) : Polynomial ℝ := if n % 2 = 1 then Polynomial.X else 1

/-- Cumulant polynomials of a ±1 variable, by the moment recursion. Values by strong recursion through `kapVec`. -/
noncomputable def kapVec : ℕ → (ℕ → Polynomial ℝ)
  | 0 => fun _ => 0
  | n + 1 => fun i =>
      if i ≤ n then kapVec n i
      else momP (n + 1) - ∑ k ∈ range n, ((n.choose k : ℕ) : ℝ) • (kapVec n (k + 1) * momP (n - k))

/-- `κ_n(m)` as a polynomial in `m` (`κ_0 = 0`). -/
noncomputable def kapP (n : ℕ) : Polynomial ℝ := kapVec n n

/-- SPINE2's `κ_{b,e}`: the coefficient of `m^e` in `κ_b(m)`. -/
noncomputable def kapC (b e : ℕ) : ℝ := (kapP b).coeff e

end Cumulant

section Pattern

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- Admissible `e` for a block of size `b`: `e ≤ b`, `e ≡ b (mod 2)`, `e = 1` if `b = 1`. -/
def admE (b : ℕ) : Finset ℕ := (range (b + 1)).filter (fun e => e % 2 = b % 2 ∧ (b = 1 → e = 1))

/-- Patterns on `s` with fuel `n` (blocks listed by least element). -/
noncomputable def patsN : ℕ → Finset (Fin D) → Finset (List (Finset (Fin D) × ℕ))
  | 0, s => if s = ∅ then {[]} else ∅
  | n + 1, s => by
    classical
    exact if h : s.Nonempty then
      (s.powerset.filter (fun B => s.min' h ∈ B)).biUnion
        (fun B => (admE B.card).biUnion (fun e => (patsN n (s \ B)).image (List.cons (B, e))))
    else {[]}

/-- All patterns on `s`. -/
noncomputable def patsFrom (s : Finset (Fin D)) : Finset (List (Finset (Fin D) × ℕ)) := patsN s.card s

/-- Degree of a pattern: `∑ e`. -/
def patDeg (P : List (Finset (Fin D) × ℕ)) : ℕ := (P.map Prod.snd).sum

/-- Weight of a pattern: `∏ κ_{|B|, e}`. -/
noncomputable def patKap (P : List (Finset (Fin D) × ℕ)) : ℝ := (P.map (fun Be => kapC Be.1.card Be.2)).prod

/-- Block factor `∑_l [i ≡ l on B] μ_l^e`. -/
noncomputable def blkF (μ : ι → ℝ) (i : Fin D → ι) (B : Finset (Fin D)) (e : ℕ) : ℝ :=
  ∑ l : ι, if ∀ a ∈ B, i a = l then μ l ^ e else 0

/-- Product of the block factors of a pattern at the word `i`. -/
noncomputable def patF (μ : ι → ℝ) (i : Fin D → ι) (P : List (Finset (Fin D) × ℕ)) : ℝ :=
  (P.map (fun Be => blkF μ i Be.1 Be.2)).prod

/-- `Λ_{π,e}(T)(μ)`: free letter per block, block `B` contributes `μ^e` at its letter. -/
noncomputable def patLam (P : List (Finset (Fin D) × ℕ)) (T : (Fin D → ι) → ℝ) (μ : ι → ℝ) : ℝ :=
  ∑ i : Fin D → ι, T i * patF μ i P

/-- Moment of the word `w` under independent ±1 coordinates with means `μ`: `∏_l μ_l^{[#w⁻¹(l) ∩ s odd]}`. -/
noncomputable def momW (μ : ι → ℝ) (s : Finset (Fin D)) (w : Fin D → ι) : ℝ :=
  ∏ l : ι, if (s.filter (fun a => w a = l)).card % 2 = 1 then μ l else 1

/-- The pattern-expansion right-hand side at degree `j` (SPINE2 Lemma 2.2), formal degrees `D ≤ Dtop`. -/
noncomputable def patSum (C : Circuit ι) (Dtop j : ℕ) (μ : ι → ℝ) : ℝ :=
  ∑ D ∈ range (Dtop + 1), (1 / (D.factorial : ℝ)) *
    ∑ P ∈ (patsFrom (univ : Finset (Fin D))).filter (fun P => patDeg P = j),
      patKap P * patLam P (polTensor C D) μ

end Pattern

section LetterTrain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F` depends on the letter assignment only through the bonds in `M`. -/
def BondDep {nb : ℕ} {X : Type*} (M : Finset (Fin nb)) (F : (Fin nb → ι) → X) : Prop :=
  ∀ asg asg' : Fin nb → ι, (∀ b ∈ M, asg b = asg' b) → F asg = F asg'

/-- Sum over the letters of the bonds in `M`, the other bonds carrying the dummy letter `i0`. -/
noncomputable def sumOn {nb : ℕ} (i0 : ι) (M : Finset (Fin nb)) (F : (Fin nb → ι) → ℝ) : ℝ :=
  ∑ asg ∈ Fintype.piFinset (fun b : Fin nb => if b ∈ M then (univ : Finset ι) else {i0}), F asg

/-- Product of the block test functions over the prefix blocks `0, …, t`. -/
noncomputable def prodG {nb : ℕ} (ℓ : ℕ → ℕ) (g : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ)
    (asg : Fin nb → ι) : (t : ℕ) → (Fin (pl ℓ t) → ι) → ℝ
  | 0 => fun u => g 0 asg u
  | t + 1 => fun u =>
      prodG ℓ g asg t (fun i => u (Fin.castAdd (ℓ (t + 1)) i)) * g (t + 1) asg (fun i => u (Fin.natAdd (pl ℓ t) i))

/-- Fixed-letter contraction of a tensor on `pl ℓ D + b` positions with the block test functions. -/
noncomputable def lamG {nb : ℕ} (ℓ : ℕ → ℕ) (D b : ℕ) (g : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ)
    (gF : (Fin nb → ι) → (Fin b → ι) → ℝ) (asg : Fin nb → ι) (T : (Fin (pl ℓ D + b) → ι) → ℝ) : ℝ :=
  ∑ w : Fin (pl ℓ D + b) → ι,
    T w * prodG ℓ g asg D (fun i => w (Fin.castAdd b i)) * gF asg (fun i => w (Fin.natAdd (pl ℓ D) i))

/-- Contraction with all bond letters summed (bonds as free `l²` indices). -/
noncomputable def lamTot {nb : ℕ} (ℓ : ℕ → ℕ) (D b : ℕ) (g : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ)
    (gF : (Fin nb → ι) → (Fin b → ι) → ℝ) (T : (Fin (pl ℓ D + b) → ι) → ℝ) : ℝ :=
  ∑ asg : Fin nb → ι, lamG ℓ D b g gF asg T

/-- Isometric core with a general block test function: `⟨φ_{k k'}, g⟩`. -/
noncomputable def coreG {a b s : ℕ} (ψ : Fin s → (Fin a → ι) → ℝ) (ψ' : Fin s → (Fin (a + b) → ι) → ℝ)
    (g : (Fin b → ι) → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  fun k k' => wInner (coreT ψ ψ' k k') g

end LetterTrain

section Contract

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- In-place contraction of one internal trace block `Z`: sum the common letter of `Z`, put the dummy `i0` there. -/
noncomputable def contr1 (i0 : ι) (Z : Finset (Fin n)) (T : (Fin n → ι) → ℝ) (w : Fin n → ι) : ℝ :=
  if ∀ a ∈ Z, w a = i0 then ∑ l : ι, T (fun a => if a ∈ Z then l else w a) else 0

/-- Test function of a contracted block: the dummy letter `i0` on `Z`. -/
noncomputable def dummyF (i0 : ι) (Z : Finset (Fin n)) (w : Fin n → ι) : ℝ :=
  if ∀ a ∈ Z, w a = i0 then 1 else 0

end Contract

section WSpine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Weight of a row set (SPINE2 sect. 2.2: `w(S)`). -/
def wsum (wt : Fin j → ℕ) (S : Finset (Fin j)) : ℕ := ∑ a ∈ S, wt a

/-- Weighted heavy-factor contribution: recurse while `3 w(H) > 2 n0`, else stop at `H = S` (threshold `w(S)`). -/
noncomputable def spStopW (wt : Fin j → ℕ) (p : SpVal ι j) (H : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j))
    (rest : List (Finset (Fin j))) (w : Fin j → ι) : ℝ :=
  if 2 * n0 < 3 * wsum wt H then p.2 H n0 (S :: rest) w
  else if H = S then spv p S (wsum wt S) rest w else 0

/-- Weighted product: the heavy factor is the one with the larger weight (ties: left). -/
noncomputable def spMulW (wt : Fin j → ℕ) (p q : SpVal ι j) : SpVal ι j :=
  (rconv p.1 q.1, fun I n0 ch w =>
    match ch with
    | [] => 0
    | S :: rest =>
      ∑ I1 ∈ I.powerset,
        (if wsum wt (I \ I1) ≤ wsum wt I1 then spStopW wt p I1 n0 S rest w * q.1 (I \ I1) w
          else p.1 I1 w * spStopW wt q (I \ I1) n0 S rest w))

/-- Weighted chain semantics (SPINE2 Lemma 2.3; MLS Lemma 3.1 with `|·|` replaced by `w(·)`). -/
noncomputable def spIW (wt : Fin j → ℕ) : Interp ι (SpVal ι j) where
  add := fun p q => (fun I w => p.1 I w + q.1 I w, fun I n0 ch w => p.2 I n0 ch w + q.2 I n0 ch w)
  mul := spMulW wt
  var := fun i => (polVar i, fun _ _ _ _ => 0)
  const := fun c => (polConst c, fun _ _ _ _ => 0)
  zero := (fun _ _ => 0, fun _ _ _ _ => 0)

/-- `T^w_c`: weighted chain term of the output (rows `univ`, threshold `w(univ)`). -/
noncomputable def chainTermW (wt : Fin j → ℕ) (C : Circuit ι) (c : List (Finset (Fin j))) : (Fin j → ι) → ℝ :=
  spv ((spIW wt).run C) univ (wsum wt univ) c

/-- Weighted bond generator of gate `h` at the chain level `S` with lower chain `rest`. -/
noncomputable def bondGenW (wt : Fin j → ℕ) (C : Circuit ι) (S : Finset (Fin j)) (rest : List (Finset (Fin j)))
    (h : ℕ) : (Fin j → ι) → ℝ :=
  spv ((spIW wt).val C.gates h) S (wsum wt S) rest

/-- Weighted chains: `n0 < 3 w(S_1) ≤ 2 n0`, recursively below `S_1` with `n0 = w(S_1)`. -/
noncomputable def chainsFromW (wt : Fin j → ℕ) : ℕ → ℕ → Finset (Fin j) → Finset (List (Finset (Fin j)))
  | 0, _, _ => {[]}
  | d + 1, n0, U => by
    classical
    exact (U.powerset.filter (fun S => n0 < 3 * wsum wt S ∧ 3 * wsum wt S ≤ 2 * n0)).biUnion
      (fun S => (chainsFromW wt d (wsum wt S) S).image (List.cons S))

/-- `Ch^w_d`: weighted chains of depth `d`. -/
noncomputable def chainsW (wt : Fin j → ℕ) (d : ℕ) : Finset (List (Finset (Fin j))) :=
  chainsFromW wt d (wsum wt univ) univ

/-- Train blocks of a chain `[S_1, …, S_d]` below `U`: `[U \ S_1, S_1 \ S_2, …, S_d]` (context first). -/
def cblk : Finset (Fin j) → List (Finset (Fin j)) → List (Finset (Fin j))
  | U, [] => [U]
  | U, S :: rest => (U \ S) :: cblk S rest

end WSpine

section NX

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- SPINE2's standard weight of a pattern: `1` on the first `e(B)` positions of every block `B`. -/
noncomputable def wtStd (P : List (Finset (Fin D) × ℕ)) (a : Fin D) : ℕ := by
  classical
  exact if ∃ Be ∈ P, a ∈ Be.1 ∧ (Be.1.filter (fun a' => a' < a)).card < Be.2 then 1 else 0

/-- Internal trace of a pattern relative to a chain: a block with `e = 0` inside one train block. -/
def IsTrace (c : List (Finset (Fin D))) (Be : Finset (Fin D) × ℕ) : Prop :=
  Be.2 = 0 ∧ ∃ X ∈ cblk univ c, Be.1 ⊆ X

/-- `C_{π,e,c} T`: in-place contraction of all internal traces of `P` relative to the chain `c`. -/
noncomputable def contrPC (i0 : ι) (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D)))
    (T : (Fin D → ι) → ℝ) : (Fin D → ι) → ℝ := by
  classical
  exact (P.filter (fun Be => decide (IsTrace c Be))).foldr (fun Be T' => contr1 i0 Be.1 T') T

/-- Active pattern: `Λ_P(P_D)` is not the zero function of `μ`. -/
def IsActive (C : Circuit ι) (P : List (Finset (Fin D) × ℕ)) : Prop :=
  ∃ μ : ι → ℝ, patLam P (polTensor C D) μ ≠ 0

/-- The (N_X) sum of SPINE2 Thm 2.5 at degree `j`, formal degrees `D ≤ Dmax`, chain depth `d_j = dSp j`. -/
noncomputable def nXSum (i0 : ι) (C : Circuit ι) (Dmax j : ℕ) : ℝ := by
  classical
  exact ∑ D ∈ range (Dmax + 1), (1 / (D.factorial : ℝ)) *
    ∑ P ∈ (patsFrom (univ : Finset (Fin D))).filter (fun P => patDeg P = j ∧ IsActive C P),
      |patKap P| * ∑ c ∈ chainsW (wtStd P) (dSp j), tNorm (contrPC i0 P c (chainTermW (wtStd P) C c))

end NX

end GwExponent.Algebra
