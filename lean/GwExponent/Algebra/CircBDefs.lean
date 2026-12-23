-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircDefs
import GwExponent.Algebra.Box8Defs

/-!
# Circuit lower bound without multilinear output (CANCEL Thm B): shared definitions (part `CircB`)

Source: `CANCEL.md` sect. 3 (Lemma A, Lemma X, Thm B) and sect. 4.
Definitions only, no theorems.

## The construction

* **Polarisation** (`polar D C`, a circuit on the copy variables `ι × Fin D`). Every input `X_l` of `C` is
  replaced by `X_l^(0) + … + X_l^(D-1)`. The sums are computed by a prefix of `|ι| · D` addition gates
  (`prefixG D`): gate number `q = i + D k` (`k` = number of the variable `l = vOf k`, `i < D` the copy) is
  `add (prev) (var (l, i))` with `prev = const 0` for `i = 0` and `prev = gate (q - 1)` otherwise, so gate
  `D k + (D - 1)` holds the full sum for `l`. The gates of `C` follow, shifted by `|ι| D` (`shiftG`): an input
  `var l` becomes a reference to gate `D · vIdx l + (D - 1)`, a reference `gate k` becomes `gate (|ι| D + k)`
  (an invalid reference stays invalid, i.e. reads `0`). Size: `|ι| D + s`.
  `subI D I` is the interpretation `I` with the inputs replaced by the values of the prefix sums; the
  substitution lemma (`CircBAppend`) says `I.run (polar D C) = (subI D I).run C` for every interpretation.
* **Row evaluation** (`rowEval y ε P I`): for a component family `P` of the copy circuit (row sets
  `I ⊆ Fin D`, words `w : Fin D → ι × Fin D`) the weighted sum `∑_w P I w ∏_c ω_I(c, w c)` with weight
  `y (w c).1` on the rows in `I` and `ε (w c)` (a probability weight, `∑ ε = 1`) on the other rows.
  At `I = univ` this is `tEval (P univ) (y ∘ Prod.fst)`, the diagonal evaluation.
* **Graded evaluation** (`gradI D y`): values `Finset (Fin D) → ℝ`, product = subset convolution; the
  formal polynomial `p` maps to `I ↦ |I|! · p_{|I|}(y)` (`gradHom`), where `p_d` is the homogeneous
  component of degree `d`. Main identity (`CircBPolarId`): the colourful coefficient tensor of the copy
  circuit (rows = copies, `χ = Prod.snd`) satisfies
  `tEval (colCoef (polar D C) Prod.snd) (y ∘ Prod.fst) = D! · p_D(y)` for `D ≥ 1`, any `y`.
* **Diagonal two-point form** (`diagB π A T x x'`): for a tensor `T` on words `κ → ι'`, a cut `A ⊆ κ` and
  `π : ι' → ι`, `∑_{a,b} flat A T a b · ∏_{c ∈ A} sgn x_{π(a c)} · ∏_{c ∉ A} sgn x'_{π(b c)}`. On the diagonal
  `x = x'` it is the cube function `x ↦ tEval T (sgn ∘ x ∘ π)`. This is CANCEL's `B_κ = ∑_r α_r ⊗ β_r` in
  `L²(cube) ⊗ L²(cube)` (`α_r`, `β_r` = cube reductions of the two factors), defined without choosing
  the factorisation.
* **Two-point Walsh coefficients** `walsh2 B S S' = E_{x,x'} B(x,x') χ_S(x) χ_{S'}(x')` (nested `walsh`),
  `hsNormSq B = ∑_{S,S'} walsh2 B S S'²` (the squared Hilbert-Schmidt norm `E_{x,x'} B²` by Parseval).
* `DegLE f d`: Walsh degree `≤ d`. `homPart f d`: homogeneous part of degree `d` (as a cube function).
* **H2'** (`h2Sum C D0 D1`): `∑_{D0 ≤ D ≤ D1} (1/D!) ∑_{A balanced cut of Fin D} ‖B_{D,A}‖_HS` with
  `B_{D,A} = diagB Prod.fst A (canonTerm (polar D C) Prod.snd A)`: the HS norms of the diagonal forms of the
  circuit's own copy-level Lemma-3.3 terms. CANCEL's (H2') is `h2Sum ≤ N' σ`.
* `winErr m h j0`: the error factor of the degree window (part A, `chirp_degree_window` with `C = Cbox8`
  and the top of the window at the number of variables).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Polar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of the variable `l` in the fixed enumeration `Fintype.equivFin`. -/
noncomputable def vIdx (l : ι) : ℕ := (Fintype.equivFin ι l : ℕ)

/-- The variable with number `k`. -/
noncomputable def vOf (k : Fin (Fintype.card ι)) : ι := (Fintype.equivFin ι).symm k

/-- Prefix gate number `q = i + D k`: `add (prev) (var (vOf k, i))`, `prev = const 0` if `i = 0`, else gate `q - 1`. -/
noncomputable def chainGate (D : ℕ) (q : Fin (Fintype.card ι * D)) : Gate (ι × Fin D) :=
  .add (if (finProdFinEquiv.symm q).2.1 = 0 then .const 0 else .gate (q.1 - 1))
    (.var (vOf (finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2))

/-- The prefix computing all copy sums `∑_c X_(l,c)` (`|ι| · D` gates). -/
noncomputable def prefixG (ι : Type*) [Fintype ι] [DecidableEq ι] (D : ℕ) : List (Gate (ι × Fin D)) :=
  List.ofFn (fun q : Fin (Fintype.card ι * D) => chainGate D q)

/-- Index of the gate holding `∑_c X_(l,c)`. -/
noncomputable def sumIdx (D : ℕ) (l : ι) : ℕ := D * vIdx l + (D - 1)

/-- Shifted operand: inputs become references to the prefix sums, gate references move by `|ι| D`. -/
noncomputable def shiftO (D : ℕ) : Opd ι → Opd (ι × Fin D)
  | .var l => .gate (sumIdx D l)
  | .const c => .const c
  | .gate k => .gate (Fintype.card ι * D + k)

/-- Shifted gate. -/
noncomputable def shiftG (D : ℕ) : Gate ι → Gate (ι × Fin D)
  | .add a b => .add (shiftO D a) (shiftO D b)
  | .mul a b => .mul (shiftO D a) (shiftO D b)

/-- The polarised circuit on `D` copies of every variable. -/
noncomputable def polar (D : ℕ) (C : Circuit ι) : Circuit (ι × Fin D) :=
  ⟨prefixG ι D ++ C.gates.map (shiftG D), shiftO D C.out⟩

/-- The interpretation `I` of the copy circuit, with input `l` read as the value of the prefix sum for `l`. -/
noncomputable def subI {V : Type*} (D : ℕ) (I : Interp (ι × Fin D) V) : Interp ι V where
  add := I.add
  mul := I.mul
  var := fun l => I.val (prefixG ι D) (sumIdx D l)
  const := I.const
  zero := I.zero

/-- Copy-level canonical (hamilton Lemma 3.3) term on the cut `A ⊆ Fin D` (rows = copies). -/
noncomputable def polarTerm (C : Circuit ι) (D : ℕ) (A : Finset (Fin D)) : (Fin D → ι × Fin D) → ℝ :=
  canonTerm (polar D C) Prod.snd A

end Polar

section Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of a row `c` for the row set `I`: `y (z.1)` inside `I`, `ε z` outside. -/
noncomputable def rowWt {D : ℕ} (y : ι → ℝ) (ε : ι × Fin D → ℝ) (I : Finset (Fin D)) (c : Fin D)
    (z : ι × Fin D) : ℝ := by
  classical
  exact if c ∈ I then y z.1 else ε z

/-- Row evaluation of a component family of the copy circuit. -/
noncomputable def rowEval {D : ℕ} (y : ι → ℝ) (ε : ι × Fin D → ℝ)
    (P : Finset (Fin D) → (Fin D → ι × Fin D) → ℝ) (I : Finset (Fin D)) : ℝ :=
  ∑ w : Fin D → ι × Fin D, P I w * ∏ c, rowWt y ε I c (w c)

/-- Graded evaluation: values by row set, product = subset convolution. -/
noncomputable def gradI (D : ℕ) (y : ι → ℝ) : Interp ι (Finset (Fin D) → ℝ) where
  add := fun P Q I => P I + Q I
  mul := fun P Q I => ∑ I1 ∈ I.powerset, P I1 * Q (I \ I1)
  var := fun l I => if I.card = 1 then y l else 0
  const := fun c I => if I = ∅ then c else 0
  zero := fun _ => 0

/-- `p ↦ (I ↦ |I|! · p_{|I|}(y))`. -/
noncomputable def gradHom (D : ℕ) (y : ι → ℝ) (p : MvPolynomial ι ℝ) (I : Finset (Fin D)) : ℝ :=
  (I.card.factorial : ℝ) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent I.card p)

end Graded

section TwoPoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal two-point form of a cut term (CANCEL's `B_κ`). -/
noncomputable def diagB {ι' κ : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]
    (π : ι' → ι) (A : Finset κ) (T : (κ → ι') → ℝ) (x x' : ι → Bool) : ℝ :=
  ∑ a : SideA A → ι', ∑ b : SideB A → ι',
    flat A T a b * (∏ c, sgn (x (π (a c)))) * (∏ c, sgn (x' (π (b c))))

/-- Two-point Walsh coefficient `E_{x,x'} B(x,x') χ_S(x) χ_{S'}(x')`. -/
noncomputable def walsh2 (B : (ι → Bool) → (ι → Bool) → ℝ) (S S' : Finset ι) : ℝ :=
  walsh (fun x => walsh (fun x' => B x x') S') S

/-- Squared Hilbert-Schmidt norm on `L²(cube) ⊗ L²(cube)`, in Walsh coordinates. -/
noncomputable def hsNormSq (B : (ι → Bool) → (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, ∑ S' : Finset ι, walsh2 B S S' ^ 2

/-- Walsh degree at most `d`. -/
def DegLE (f : (ι → Bool) → ℝ) (d : ℕ) : Prop := ∀ S : Finset ι, d < S.card → walsh f S = 0

/-- Homogeneous part of degree `d`. -/
noncomputable def homPart (f : (ι → Bool) → ℝ) (d : ℕ) : (ι → Bool) → ℝ :=
  ofCoef (fun S => if S.card = d then walsh f S else 0)

/-- Walsh (L²) norm squared `∑_S f̂(S)²`. -/
noncomputable def wNormSq (f : (ι → Bool) → ℝ) : ℝ := ∑ S : Finset ι, walsh f S ^ 2

/-- H2' of CANCEL Thm B: `∑_{D0 ≤ D ≤ D1} (1/D!) ∑_{A ∈ balList D} ‖B_{D,A}‖_HS`. -/
noncomputable def h2Sum (C : Circuit ι) (D0 D1 : ℕ) : ℝ :=
  ∑ D ∈ Icc D0 D1, (1 / (D.factorial : ℝ)) *
    ∑ A ∈ balList D, Real.sqrt (hsNormSq (diagB Prod.fst A (polarTerm C D A)))

end TwoPoint

/-- Error factor of the degree window `[j0, |ι|]` for the chirp (`chirp_degree_window`, `C = Cbox8`). -/
noncomputable def winErr (m : ℕ) (h : ℝ) (j0 : ℕ) : ℝ :=
  ∑ j ∈ Ico 1 (min 8 j0), Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) +
    ∑ j ∈ Ico 8 j0, Real.sqrt (729 * (Cbox8 : ℝ) * h ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ)))

end GwExponent.Algebra
