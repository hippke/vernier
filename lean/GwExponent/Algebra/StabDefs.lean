-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Numerically stable circuits: shared definitions (part `Stab`)

Source: `STABLE.md` sect. 1 (contexts, Lemma 1.1, stability constant), sect. 2
(Prop 2.1, balanced-product identity), sect. 3 (Thm 3.1, Cor 3.2). Definitions only, no theorems.
Circuit model, semantics and spine chains are those of parts `Circ` and `Spine` (`CircDefs`, `SpineDefs`).

## Polynomials of gates and operands
`gpoly C k` = formal polynomial of gate `k`; `opdP C t o` = polynomial of operand `o` read inside gate `t`
(a reference `gate k` is valid iff `k < t`, else it reads `0`, as in `Interp.opd`). `hc k p` = homogeneous
component of degree `k` (Mathlib `homogeneousComponent`). `fdeg C k` = formal (syntactic) degree of gate `k`
(`degI`: inputs 1, constants 0, `+` = max, `×` = sum); it bounds the number of rows of every parse tree of the gate.

## Contexts (STABLE sect. 1)
`isRef k o` = 1 if `o = gate k`, else 0. `loc C t k` = the local derivative of gate `t` with respect to a use of
gate `k` among its operands (`add`: number of uses; `mul a b`: `[a = gate k]·b + [b = gate k]·a`).
`ctx C k` (= `Q_k`) is defined by **reverse accumulation**: `Q_k = [out = gate k] + ∑_{k < t < size} loc C t k · Q_t`.
That it is the formal derivative `∂F_k/∂y (g_k(x), x)` of the output with every use of gate `k` replaced by a new
variable `y` is a theorem (`StabDeriv.ctx_eq_deriv`): `substC C k` is that circuit over `Option ι` (`none` = `y`),
`ctxDeriv C k = aeval (backSub C k) (pderiv none (toPoly (substC C k)))`. `fwdD C g u` (via the list `fwdPre`, like
`Interp.pre`) is the forward-mode derivative of gate `u` with respect to the uses of gate `g` (used in the proof),
`outD` the same for the output.
`pertPoly C g k` (Lemma 1.1, homogeneous one-gate form) = the output, as a polynomial in `ε`, when every use of
gate `g` reads `g + ε g_k` (downstream gates recomputed).

## Stability constant (STABLE sect. 1, Def.)
`Eg C j g k = P_j(g_k · (Q_g)_{j-k})` (homogenised gate term `E(g, k)`),
`Epi C j t ka kb = P_j(a_{ka} b_{kb} (Q_t)_{j-ka-kb})` for a product gate `t = a × b` (`E(π; k_a, k_b)`),
`plainE C j v = P_j(v Q_v)`. `StabBound C j T`: every `E(g,k)` (`g < size`, `k ≤ j`) and every
`E(π; ka, kb)` (`ka + kb ≤ j`) has norm `≤ T`. `stabNum C j` = the maximum of these norms (and 0);
`stabC C j = stabNum C j / (√(j!) σ_0)` is STABLE's `Stab_j`, `σ_0 = √(nullVar (cubeFn C))`.
`balSet j` = `{(ka, kb) : ka, kb ≤ j/2 < ka + kb ≤ j}` (STABLE's `Bal_j` per product gate; `ka + kb ≤ j` is
explicit because `j - ka - kb` is truncated subtraction in `ℕ`).

## (TF) circuits and paths (STABLE sect. 3, corrected hypothesis)
`fanout C k` = number of uses of gate `k` (valid operand references in later gates, counted per operand slot, plus
the output). `TFC C k0`: every gate of formal degree `> k0` has fan-out `≤ 1`, and if it is a product gate both of its
operands have homogeneous polynomials. (STABLE's (TF) asks for homogeneous gates; that version is false, see the
report: zero-polynomial gates are homogeneous and let non-homogeneous low-degree siblings in.)
`Vset C k0` = the gates of formal degree `> k0`.
Down-paths: `ρ : List Bool` (`false` = left operand) from the output; `walk C ρ pos o` = visited gate indices,
`pathEnd C ρ` = last visited gate, `sibProd` = product of the siblings (the other operand at product steps).
`pc C ρ pos o I n0 ch` = the contribution of the down-path `ρ` to the chain value of operand `o` (spine semantics
`spMul`/`spStop` of `SpineDefs` restricted to one path: at a product the path must take the heavy factor);
`pcOut C ρ c` = its contribution to `chainTerm C c`. `blists L` = all Boolean lists of length `≤ L`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Formal-degree semantics. -/
def degI : Interp ι ℕ where
  add := max
  mul := (· + ·)
  var := fun _ => 1
  const := fun _ => 0
  zero := 0

/-- Formal degree of gate `k`. -/
def fdeg (C : Circuit ι) (k : ℕ) : ℕ := degI.val C.gates k

/-- Polynomial of gate `k`. -/
noncomputable def gpoly (C : Circuit ι) (k : ℕ) : MvPolynomial ι ℝ := polyI.val C.gates k

/-- Polynomial of operand `o` read inside gate `t`. -/
noncomputable def opdP (C : Circuit ι) (t : ℕ) (o : Opd ι) : MvPolynomial ι ℝ :=
  polyI.opd (polyI.pre C.gates t) o

/-- Homogeneous component of degree `k`. -/
noncomputable abbrev hc (k : ℕ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  MvPolynomial.homogeneousComponent k p

/-- `1` if the operand is a reference to gate `k`. -/
def isRef (k : ℕ) : Opd ι → ℕ
  | .gate k' => if k' = k then 1 else 0
  | _ => 0

/-- Number of uses of gate `k` among the operands of a gate. -/
def gateRefs (k : ℕ) : Gate ι → ℕ
  | .add a b => isRef k a + isRef k b
  | .mul a b => isRef k a + isRef k b

/-- Fan-out of gate `k`: valid uses in later gates plus the output. -/
def fanout (C : Circuit ι) (k : ℕ) : ℕ :=
  (∑ t ∈ range C.size, if k < t then (match C.gates[t]? with
      | some G => gateRefs k G
      | none => 0) else 0) +
    (if k < C.size then isRef k C.out else 0)

/-- Local derivative of gate `t` with respect to the uses of gate `k` among its operands. -/
noncomputable def loc (C : Circuit ι) (t k : ℕ) : MvPolynomial ι ℝ :=
  match C.gates[t]? with
  | some (.add a b) => ((isRef k a : ℕ) : MvPolynomial ι ℝ) + ((isRef k b : ℕ) : MvPolynomial ι ℝ)
  | some (.mul a b) => ((isRef k a : ℕ) : MvPolynomial ι ℝ) * opdP C t b +
      ((isRef k b : ℕ) : MvPolynomial ι ℝ) * opdP C t a
  | none => 0

/-- Context `Q_k` by reverse accumulation. -/
noncomputable def ctx (C : Circuit ι) (k : ℕ) : MvPolynomial ι ℝ :=
  (if k < C.size then ((isRef k C.out : ℕ) : MvPolynomial ι ℝ) else 0) +
    ∑ t ∈ (Ioo k C.size).attach, loc C t.1 k * ctx C t.1
termination_by C.size - k
decreasing_by
  have h := Finset.mem_Ioo.1 t.2
  omega

/-- Operands of a product gate. -/
def mulOps (C : Circuit ι) (t : ℕ) : Option (Opd ι × Opd ι) :=
  match C.gates[t]? with
  | some (.mul a b) => some (a, b)
  | _ => none

/-- Balanced product term `a_{ka} b_{kb} (Q_t)_{j-ka-kb}` of a product gate `t` (0 for other gates). -/
noncomputable def balTerm (C : Circuit ι) (j t ka kb : ℕ) : MvPolynomial ι ℝ :=
  match mulOps C t with
  | some (a, b) => hc ka (opdP C t a) * hc kb (opdP C t b) * hc (j - ka - kb) (ctx C t)
  | none => 0

/-- STABLE's `Bal_j` (per product gate): `ka, kb ≤ j/2 < ka + kb ≤ j`. -/
def balSet (j : ℕ) : Finset (ℕ × ℕ) :=
  (range (j + 1) ×ˢ range (j + 1)).filter
    (fun q => 2 * q.1 ≤ j ∧ 2 * q.2 ≤ j ∧ j < 2 * (q.1 + q.2) ∧ q.1 + q.2 ≤ j)

/-- Degrees above the middle: `{m ≤ j : j < 2m}` (used in the telescoping proof of Prop 2.1). -/
def topSet (j : ℕ) : Finset ℕ := (range (j + 1)).filter (fun m => j < 2 * m)

/-- `E(g, k) = P_j(g_k (Q_g)_{j-k})`. -/
noncomputable def Eg (C : Circuit ι) (j g k : ℕ) : (Fin j → ι) → ℝ :=
  polMap j (hc k (gpoly C g) * hc (j - k) (ctx C g)) univ

/-- `E(π; ka, kb) = P_j(a_{ka} b_{kb} (Q_π)_{j-ka-kb})`. -/
noncomputable def Epi (C : Circuit ι) (j t ka kb : ℕ) : (Fin j → ι) → ℝ :=
  polMap j (balTerm C j t ka kb) univ

/-- `P_j(v Q_v)`. -/
noncomputable def plainE (C : Circuit ι) (j v : ℕ) : (Fin j → ι) → ℝ :=
  polMap j (gpoly C v * ctx C v) univ

/-- All homogenised gate terms have norm `≤ T`. -/
def StabBound (C : Circuit ι) (j : ℕ) (T : ℝ) : Prop :=
  (∀ g < C.size, ∀ k ≤ j, tNorm (Eg C j g k) ≤ T) ∧
    ∀ t < C.size, ∀ ka kb, ka + kb ≤ j → tNorm (Epi C j t ka kb) ≤ T

/-- The values entering the stability constant (with `0`). -/
noncomputable def stabVals (C : Circuit ι) (j : ℕ) : Set ℝ :=
  {0} ∪ (fun q : ℕ × ℕ => tNorm (Eg C j q.1 q.2)) '' {q | q.1 < C.size ∧ q.2 ≤ j} ∪
    (fun q : ℕ × ℕ × ℕ => tNorm (Epi C j q.1 q.2.1 q.2.2)) '' {q | q.1 < C.size ∧ q.2.1 + q.2.2 ≤ j}

/-- Largest homogenised gate term norm. -/
noncomputable def stabNum (C : Circuit ι) (j : ℕ) : ℝ := sSup (stabVals C j)

/-- STABLE's stability constant `Stab_j = max ‖E‖ / (√(j!) σ_0)`. -/
noncomputable def stabC (C : Circuit ι) (j : ℕ) : ℝ :=
  stabNum C j / (Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)))

end Basic

section Subst

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operand over `Option ι` (inputs `some i`). -/
def liftO : Opd ι → Opd (Option ι)
  | .var i => .var (some i)
  | .const c => .const c
  | .gate k => .gate k

/-- Operand with every reference to gate `g` replaced by the new input `none`. -/
def substO (g : ℕ) : Opd ι → Opd (Option ι)
  | .var i => .var (some i)
  | .const c => .const c
  | .gate k => if k = g then .var none else .gate k

/-- Apply an operand map to a gate. -/
def gmapO {κ : Type*} (f : Opd ι → Opd κ) : Gate ι → Gate κ
  | .add a b => .add (f a) (f b)
  | .mul a b => .mul (f a) (f b)

/-- The circuit `F_g(y, x)`: every valid use of gate `g` (in later gates and in the output) reads the new input `y`. -/
def substC (C : Circuit ι) (g : ℕ) : Circuit (Option ι) where
  gates := C.gates.mapIdx (fun t G => if g < t then gmapO (substO g) G else gmapO liftO G)
  out := if g < C.size then substO g C.out else liftO C.out

/-- Back-substitution `y ↦ g(x)`, `x_i ↦ x_i`. -/
noncomputable def backSub (C : Circuit ι) (g : ℕ) : Option ι → MvPolynomial ι ℝ :=
  fun o => o.elim (gpoly C g) MvPolynomial.X

/-- `∂F_g/∂y (g(x), x)`: the context as a formal derivative. -/
noncomputable def ctxDeriv (C : Circuit ι) (g : ℕ) : MvPolynomial ι ℝ :=
  MvPolynomial.aeval (backSub C g) (MvPolynomial.pderiv none (toPoly (substC C g)))

/-- Substitution `y ↦ g + ε g_k`, `x_i ↦ x_i` (values in polynomials in `ε` over `MvPolynomial ι ℝ`). -/
noncomputable def pertSub (C : Circuit ι) (g k : ℕ) : Option ι → Polynomial (MvPolynomial ι ℝ) :=
  fun o => o.elim (Polynomial.C (gpoly C g) + Polynomial.X * Polynomial.C (hc k (gpoly C g)))
    (fun i => Polynomial.C (MvPolynomial.X i))

/-- Output when every use of gate `g` reads `g + ε g_k` (a polynomial in `ε`). -/
noncomputable def pertPoly (C : Circuit ι) (g k : ℕ) : Polynomial (MvPolynomial ι ℝ) :=
  MvPolynomial.aeval (pertSub C g k) (toPoly (substC C g))

/-- Derivative of an operand, given the forward derivatives `vs` of the earlier gates (uses of `g` read `1`). -/
noncomputable def dOp (g : ℕ) (vs : List (MvPolynomial ι ℝ)) : Opd ι → MvPolynomial ι ℝ
  | .gate k => if k = g then 1 else vs.getD k 0
  | _ => 0

/-- Forward-mode derivatives of the first `u` gates with respect to the uses of gate `g` (a list of length `u`). -/
noncomputable def fwdPre (C : Circuit ι) (g : ℕ) : ℕ → List (MvPolynomial ι ℝ)
  | 0 => []
  | u + 1 => fwdPre C g u ++ [if g < u then
      (match C.gates[u]? with
        | some (.add a b) => dOp g (fwdPre C g u) a + dOp g (fwdPre C g u) b
        | some (.mul a b) => dOp g (fwdPre C g u) a * opdP C u b + opdP C u a * dOp g (fwdPre C g u) b
        | none => 0)
      else 0]

/-- Forward-mode derivative of gate `u` with respect to the uses of gate `g`. -/
noncomputable def fwdD (C : Circuit ι) (g u : ℕ) : MvPolynomial ι ℝ := (fwdPre C g (u + 1)).getD u 0

/-- Forward-mode derivative of the output with respect to the uses of gate `g`. -/
noncomputable def outD (C : Circuit ι) (g : ℕ) : MvPolynomial ι ℝ :=
  if g < C.size then dOp g (fwdPre C g C.size) C.out else 0

end Subst

section Paths

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (TF), corrected: gates of formal degree `> k0` have fan-out `≤ 1`, and the operands of such product gates are
homogeneous. -/
def TFC (C : Circuit ι) (k0 : ℕ) : Prop :=
  ∀ t < C.size, k0 < fdeg C t → fanout C t ≤ 1 ∧
    ∀ a b, C.gates[t]? = some (.mul a b) →
      (∃ D, (opdP C t a).IsHomogeneous D) ∧ ∃ D, (opdP C t b).IsHomogeneous D

/-- Gates of formal degree `> k0` (STABLE's `V_j`). -/
def Vset (C : Circuit ι) (k0 : ℕ) : Finset ℕ := (range C.size).filter (fun t => k0 < fdeg C t)

/-- Gates visited by the down-path `ρ` from operand `o` (read at position `pos`). -/
def walk (C : Circuit ι) : List Bool → ℕ → Opd ι → List ℕ
  | [], pos, o => match o with
    | .gate k => if k < pos then [k] else []
    | _ => []
  | s :: ρ, pos, o => match o with
    | .gate k => if k < pos then k :: (match C.gates[k]? with
        | some (.add a b) => walk C ρ k (if s then b else a)
        | some (.mul a b) => walk C ρ k (if s then b else a)
        | none => []) else []
    | _ => []

/-- Last gate of the down-path `ρ` from the output. -/
def pathEnd (C : Circuit ι) (ρ : List Bool) : Option ℕ := (walk C ρ C.size C.out).getLast?

/-- Product of the siblings along the down-path `ρ` (the other operand at every product step). -/
noncomputable def sibProd (C : Circuit ι) : List Bool → ℕ → Opd ι → MvPolynomial ι ℝ
  | [], _, _ => 1
  | s :: ρ, pos, o => match o with
    | .gate k => if k < pos then (match C.gates[k]? with
        | some (.add a b) => sibProd C ρ k (if s then b else a)
        | some (.mul a b) => (if s then opdP C k a else opdP C k b) * sibProd C ρ k (if s then b else a)
        | none => 1) else 1
    | _ => 1

/-- Polarised component of operand `o` (read in gate `pos`) on the row set `I`. -/
noncomputable def compO (C : Circuit ι) (j pos : ℕ) (o : Opd ι) (I : Finset (Fin j)) : (Fin j → ι) → ℝ :=
  polMap j (opdP C pos o) I

/-- Path chain value: contribution of the down-path `ρ` to the chain value of operand `o` (read in gate `pos`) at the
row set `I`, threshold size `n0`, chain `ch` (`spMul`/`spStop` restricted to one path; the path must take the heavy
factor at every product; at the last stop the path must be exhausted and the component of the stop node is read). -/
noncomputable def pc (C : Circuit ι) {j : ℕ} :
    List Bool → ℕ → Opd ι → Finset (Fin j) → ℕ → List (Finset (Fin j)) → (Fin j → ι) → ℝ
  | [], _, _, _, _, _, _ => 0
  | _ :: _, _, _, _, _, [], _ => 0
  | s :: ρ, pos, o, I, n0, S :: rest, w =>
    match o with
    | .gate k =>
      if k < pos then
        match C.gates[k]? with
        | some (.add a b) => pc C ρ k (if s then b else a) I n0 (S :: rest) w
        | some (.mul a b) =>
          ∑ I1 ∈ I.powerset,
            if (I \ I1).card ≤ I1.card then
              (if s then 0 else
                (if 2 * n0 < 3 * I1.card then pc C ρ k a I1 n0 (S :: rest) w
                  else if I1 = S then
                    (match rest with
                      | [] => if ρ = [] then compO C j k a S w else 0
                      | _ :: _ => pc C ρ k a S S.card rest w)
                  else 0) * compO C j k b (I \ I1) w)
            else
              (if s then compO C j k a I1 w *
                (if 2 * n0 < 3 * (I \ I1).card then pc C ρ k b (I \ I1) n0 (S :: rest) w
                  else if I \ I1 = S then
                    (match rest with
                      | [] => if ρ = [] then compO C j k b S w else 0
                      | _ :: _ => pc C ρ k b S S.card rest w)
                  else 0)
              else 0)
        | none => 0
      else 0
    | _ => 0

/-- Contribution of the down-path `ρ` to the chain term `T_c`. -/
noncomputable def pcOut (C : Circuit ι) {j : ℕ} (ρ : List Bool) (c : List (Finset (Fin j))) :
    (Fin j → ι) → ℝ :=
  pc C ρ C.size C.out univ j c

/-- All Boolean lists of length `≤ L`. -/
def blists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 => insert [] ((blists L).image (List.cons false) ∪ (blists L).image (List.cons true))

end Paths

end GwExponent.Algebra
