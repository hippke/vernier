-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabDefs
import GwExponent.Algebra.NuDefs

/-!
# Euler-gate bound with level conditioning: shared definitions (part `Eul`)

Source: `CONJS.md` sect. 4 (Lemma 0, Thm 1', Cor 1, Prop 2). Definitions only, no theorems.
Circuit model, polarisation and chains are those of parts `Circ`, `Spine`, `Stab`, `Nu` (`StabDefs`, `NuDefs`).

* `polK k f` = `Pol(f)`: the polarised tensor of the polynomial `f` on `k` rows (`polMap k f univ`), a tensor on
  words `Fin k → ι`. For `f` homogeneous of degree `k` this is CONJS's symmetric tensor `Pol f`.
* `headW hkl z`, `tailW hkl z` (`hkl : k + l = j`): the first `k` and the last `l` letters of a word on `j` rows;
  `tprod hkl u v` = `u ⊗ v` on `j` rows (rows `[0,k)` carry `u`, rows `[k,j)` carry `v`).
* `headShapes j d k`: the realised depth-`d` shapes whose first entry is `k` (CONJS's `σ'` with `σ'_1 = k_1`).
* `LevelMem C hkl σ Y`: the tensor `Y` on `k` rows lies in the circuit's level space
  `W_σ = span {A^σ_h = bondGen C (iseg j k) (canonChain j σ).tail h : h < size}` (read on the first `k` rows;
  the hypothesis forces the combination to depend only on those rows).
* `LevelDecomp C hkl d F N` (CONJS's `ν^{(d-1)}(F) ≤ N`, existence form): `F = Sym_{[k]}(∑_σ y_σ)` with
  `y_σ ∈ W_σ` (σ over `headShapes j d k`) and `∑ ‖y_σ‖ ≤ N`. CONJS's `ρ(h) ≤ K` is
  `LevelDecomp C hkl d (polK k h) (K ‖polK k h‖)`.
* `EulHom C da db`: the operands of every product gate `t` are homogeneous of degrees `da t`, `db t`
  (CONJS's "every gate homogeneous", restricted to what is used).
* `eulSet C j da db` = CONJS's `Bal`: product gates with `(da t, db t) ∈ balSet j` (`da, db ≤ j/2 < da + db ≤ j`).
* Thm 1' choice `S_1(π) ∈ {π, a, b}` as a selector `s t : Fin 3` (`0` = the gate, `1` = left, `2` = right operand):
  `selF` = the polynomial of `S_1(π)` (homogeneous part), `selG` = the complementary factor
  (`Q_π`, `b · Q_π` or `a · Q_π`, degree-`j - selK` part), `selK` = `deg S_1(π)`. `selF * selG = balTerm`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Pol(f)` on `k` rows. -/
noncomputable def polK (k : ℕ) (f : MvPolynomial ι ℝ) : (Fin k → ι) → ℝ := polMap k f univ

/-- First `k` letters of a word on `j = k + l` rows. -/
def headW {j k l : ℕ} (hkl : k + l = j) (z : Fin j → ι) : Fin k → ι :=
  fun i => z (Fin.cast hkl (Fin.castAdd l i))

/-- Last `l` letters of a word on `j = k + l` rows. -/
def tailW {j k l : ℕ} (hkl : k + l = j) (z : Fin j → ι) : Fin l → ι :=
  fun i => z (Fin.cast hkl (Fin.natAdd k i))

/-- `u ⊗ v` on `j = k + l` rows. -/
def tprod {j k l : ℕ} (hkl : k + l = j) (u : (Fin k → ι) → ℝ) (v : (Fin l → ι) → ℝ) : (Fin j → ι) → ℝ :=
  fun z => u (headW hkl z) * v (tailW hkl z)

/-- Realised depth-`d` shapes with first entry `k`. -/
noncomputable def headShapes (j d k : ℕ) : Finset (List ℕ) := (shapes j d).filter (fun σ => σ.headD 0 = k)

/-- `Y` (on `k` rows) lies in the level space `W_σ` of the circuit. -/
def LevelMem (C : Circuit ι) {j k l : ℕ} (hkl : k + l = j) (σ : List ℕ) (Y : (Fin k → ι) → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, ∀ z : Fin j → ι,
    Y (headW hkl z) = ∑ h ∈ range C.size, c h * bondGen C (iseg j k) (canonChain j σ).tail h z

/-- `ν^{(d-1)}(F) ≤ N` in existence form: `F = Sym(∑_σ y_σ)`, `y_σ ∈ W_σ`, `∑ ‖y_σ‖ ≤ N`. -/
def LevelDecomp (C : Circuit ι) {j k l : ℕ} (hkl : k + l = j) (d : ℕ) (F : (Fin k → ι) → ℝ) (N : ℝ) : Prop :=
  ∃ y : List ℕ → (Fin k → ι) → ℝ,
    (∀ σ ∈ headShapes j d k, LevelMem C hkl σ (y σ)) ∧
      (∀ x, F x = symT (fun x' => ∑ σ ∈ headShapes j d k, y σ x') x) ∧
        ∑ σ ∈ headShapes j d k, tNorm (y σ) ≤ N

/-- Homogeneous operands of product gates, with degrees `da t`, `db t`. -/
def EulHom (C : Circuit ι) (da db : ℕ → ℕ) : Prop :=
  ∀ t < C.size, ∀ a b, C.gates[t]? = some (.mul a b) →
    (opdP C t a).IsHomogeneous (da t) ∧ (opdP C t b).IsHomogeneous (db t)

/-- CONJS's `Bal`: the Euler (balanced product) gates. -/
noncomputable def eulSet (C : Circuit ι) (j : ℕ) (da db : ℕ → ℕ) : Finset ℕ :=
  (range C.size).filter (fun t => (mulOps C t).isSome = true ∧ (da t, db t) ∈ balSet j)

/-- Degree of the chosen admissible node `S_1(π)`. -/
def selK (da db : ℕ → ℕ) (s : ℕ → Fin 3) (t : ℕ) : ℕ :=
  if s t = 0 then da t + db t else if s t = 1 then da t else db t

/-- Polynomial of the chosen node `S_1(π)` (homogeneous parts of the operands). -/
noncomputable def selF (C : Circuit ι) (da db : ℕ → ℕ) (s : ℕ → Fin 3) (t : ℕ) : MvPolynomial ι ℝ :=
  match mulOps C t with
  | some (a, b) =>
    if s t = 0 then hc (da t) (opdP C t a) * hc (db t) (opdP C t b)
    else if s t = 1 then hc (da t) (opdP C t a) else hc (db t) (opdP C t b)
  | none => 0

/-- Complementary factor: `(Q_π)_{kq}`, `b_{db} (Q_π)_{kq}` or `a_{da} (Q_π)_{kq}`, `kq = j - da - db`. -/
noncomputable def selG (C : Circuit ι) (j : ℕ) (da db : ℕ → ℕ) (s : ℕ → Fin 3) (t : ℕ) : MvPolynomial ι ℝ :=
  match mulOps C t with
  | some (a, b) =>
    if s t = 0 then hc (j - da t - db t) (ctx C t)
    else if s t = 1 then hc (db t) (opdP C t b) * hc (j - da t - db t) (ctx C t)
    else hc (da t) (opdP C t a) * hc (j - da t - db t) (ctx C t)
  | none => 0

end GwExponent.Algebra
