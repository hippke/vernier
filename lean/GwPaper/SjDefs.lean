-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs
import GWCeiling.Q13Ops
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Real.Cardinality

/-!
# Sj: the complex-word RAM model for Theorem S2 — shared definitions (fully defined, no sorry)

Paper: Sect. 2.3 (line 135-137: "reading one data sample costs one unit", samples = complex detector
samples, `n ≈ 9.3e10` per year), Sect. 4.2 (line 291, 295: "charging 1.5 operations per read",
ceiling "near 4.3e10 model operations").

## The model
* **Words are complex samples.** Complex sample positions `CPos = Fin nInst × Fin 2`
  (instant `j`, detector `δ`). On the real GW data `x : Coord → ℝ` (SgDefs) the complex sample at
  `(j, δ)` is `cSample x (j, δ) = x (j, 2δ) + i · x (j, 2δ + 1)` (detector 1 = coordinates
  `(Re₁, Im₁) = (0, 1)`, detector 2 = `(Re₂, Im₂) = (2, 3)`, as in `SgDefs.rotMat`).
* **A complex-word RAM program** is a `GWCeiling.Q13.Prog CPos` run on the data
  `cData x q = cEnc (cSample x q)`, where `cEnc : ℂ ≃ᵐ ℝ` is a fixed measurable bijection with
  `cEnc 0 = 0`. Q13's word type is `ℝ`; through the bijection `cEnc` a word holds exactly one
  complex number, so: one `read q` loads one whole complex sample (cost 1); one counted operation
  of weight `w` takes `n ≤ 2w` word operands (complex samples, earlier results, constants) and
  computes an arbitrary function of them (control may branch on the result). Every complex-word
  program is of this form (encode its complex results and constants with `cEnc`; helper `cop`) and
  conversely, so `Prog CPos` on `cData x` IS the complex-word RAM model, with the cost
  `cost p (cData x)` = complex reads + counted operations, exactly the paper's unit
  ("reading one data sample costs one unit"). `cEnc 0 = 0` only makes Q13's convention "an empty
  read register reads as the word 0" agree in both models (used in `SjOperand`).
* **Translation to real words** `cToReal : Prog CPos → Prog Coord`: a complex read becomes the two
  real reads `(j, 2δ)`, `(j, 2δ + 1)` (complex register `r` ↦ real registers `2r`, `2r + 1`); an
  operation with `n` complex operands becomes one operation with the `2n` real operands
  (real part, imaginary part; a result or constant operand `o` ↦ `o` and the constant `0`), the same
  weight, and the function that re-encodes the complex operands (`tfun`). Then
  `out (cToReal p) x = out p (cData x)` and the used real coordinates are the used complex samples,
  each split into its two coordinates (`SjTrans`, `SjUsed`). The translation is NOT used for costs
  (its cost is different); it only transports Sh's instant-lazy network design (`GwPaper.Sg.instDesign`)
  to complex-word programs.
* Program classes: every program (`WF 2`, `CMeasProg`), and programs that use both detectors'
  samples of every instant they touch (`UsesBothDetectors`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog
open scoped ENNReal

namespace GwPaper.Sg

/-! ### Complex sample positions and complex data -/

/-- Complex sample positions: instant × detector. -/
abbrev CPos : Type := Fin nInst × Fin 2

/-- Real coordinate of the real part of the complex sample `q = (j, δ)`: `(j, 2δ)`. -/
def cRe (q : CPos) : Coord := (q.1, ⟨2 * q.2.val, by have := q.2.isLt; omega⟩)

/-- Real coordinate of the imaginary part of the complex sample `q = (j, δ)`: `(j, 2δ + 1)`. -/
def cIm (q : CPos) : Coord := (q.1, ⟨2 * q.2.val + 1, by have := q.2.isLt; omega⟩)

/-- The two real coordinates of a complex sample. -/
def cSplit (q : CPos) : List Coord := [cRe q, cIm q]

/-- The complex sample at `q` of the real data `x`. -/
def cSample (x : Coord → ℝ) (q : CPos) : ℂ := ⟨x (cRe q), x (cIm q)⟩

private lemma sjNotCountableComplex : ¬ Countable ℂ :=
  fun h => not_countable_complex (Set.countable_univ_iff.mpr h)

private lemma sjNotCountableReal : ¬ Countable ℝ :=
  fun h => Cardinal.not_countable_real (Set.countable_univ_iff.mpr h)

/-- Some measurable bijection `ℂ ≃ ℝ` (both are uncountable standard Borel spaces). -/
def cEnc0 : ℂ ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable sjNotCountableComplex sjNotCountableReal

/-- **Word representation of complex numbers**: a measurable bijection `ℂ ≃ ℝ` with `0 ↦ 0`. -/
def cEnc : ℂ ≃ᵐ ℝ := cEnc0.trans (MeasurableEquiv.subRight (cEnc0 0))

theorem cEnc_zero : cEnc 0 = 0 := by
  show cEnc0 0 - cEnc0 0 = 0
  exact sub_self _

/-- The data of a complex-word program: the word at `q` is the complex sample at `q`. -/
def cData (x : Coord → ℝ) : CPos → ℝ := fun q => cEnc (cSample x q)

/-- Helper to write a complex-word operation with a complex-valued function `g` of complex operands
(constants `cst c` stand for the complex constant `cEnc.symm c`). Not used in the proofs. -/
def cop {T : Type} (n w : ℕ) (g : (Fin n → ℂ) → ℂ) (args : Fin n → Operand) (next : ℂ → Prog T) :
    Prog T :=
  .op n w (fun v => cEnc (g fun i => cEnc.symm (v i))) args (fun v => next (cEnc.symm v))

/-! ### Translation of complex-word programs to real-word programs -/

/-- Real-part operand of a complex operand. -/
def reOpd : Operand → Operand
  | .rd i => .rd (2 * i)
  | .res i => .res i
  | .cst c => .cst c

/-- Imaginary-part operand of a complex operand (results and constants: the constant `0`). -/
def imOpd : Operand → Operand
  | .rd i => .rd (2 * i + 1)
  | .res _ => .cst 0
  | .cst _ => .cst 0

/-- The word value of a complex operand from the values of its two real operands. -/
def decOpd : Operand → ℝ → ℝ → ℝ
  | .rd _, a, b => cEnc ⟨a, b⟩
  | .res _, a, _ => a
  | .cst _, a, _ => a

/-- Real operands of a translated operation: operand `2i` = real part, `2i + 1` = imaginary part of
complex operand `i`. -/
def targs {n : ℕ} (args : Fin n → Operand) : Fin (2 * n) → Operand := fun k =>
  if k.val % 2 = 0 then reOpd (args ⟨k.val / 2, by have := k.isLt; omega⟩)
  else imOpd (args ⟨k.val / 2, by have := k.isLt; omega⟩)

/-- Function of a translated operation: re-encode the complex operands, apply `f`. -/
def tfun {n : ℕ} (f : (Fin n → ℝ) → ℝ) (args : Fin n → Operand) : (Fin (2 * n) → ℝ) → ℝ :=
  fun v => f fun i =>
    decOpd (args i) (v ⟨2 * i.val, by have := i.isLt; omega⟩)
      (v ⟨2 * i.val + 1, by have := i.isLt; omega⟩)

/-- **Translation** of a complex-word program to a real-word program on the GW coordinates. -/
def cToReal : Prog CPos → Prog Coord
  | .halt d => .halt d
  | .read q next => .read (cRe q) (.read (cIm q) (cToReal next))
  | .op n w f args next => .op (2 * n) w (tfun f args) (targs args) (fun v => cToReal (next v))

/-! ### Program classes and power -/

/-- Measurability of a complex-word program, stated on the real data (the event "the used complex
samples, in first-use order, are `l`" is measurable). -/
def CMeasProg (p : Prog CPos) : Prop :=
  ∀ l : List CPos, MeasurableSet {x : Coord → ℝ | used p (cData x) = l}

/-- The program uses both detectors' samples of every instant it touches (on every data vector). -/
def UsesBothDetectors (p : Prog CPos) : Prop :=
  ∀ (x : Coord → ℝ), ∀ q ∈ used p (cData x), ∀ δ : Fin 2, (q.1, δ) ∈ used p (cData x)

/-- Population-level power of a complex-word program (as `GWCeiling.Q13.opPower`). -/
def cOpPower {Θ : Type*} [Fintype Θ] {d : ℕ} (p : Prog CPos) (wt : Θ → ℝ)
    (u : Θ → Coord → Fin d → ℝ) (π : Measure (Fin d → ℝ)) : ℝ :=
  ∑ θ, wt θ * ∫ m, (∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (GwQ7.signal (u θ) m)) ∂π

/-- Population power at depth `D` of a complex-word program (inclination `c ~ U[0,1]`, template
`θ ~ wtBox S`, amplitude `~ priorGW D c`), as `popPowerGW`. -/
def cOpPopGW (S : ℕ) (p : Prog CPos) (D : ℝ) : ℝ≥0∞ :=
  ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (cOpPower p (wtBox S) uGW (priorGW D c))

end GwPaper.Sg
