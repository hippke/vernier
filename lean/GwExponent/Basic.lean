-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# The depth exponent 12: shared definitions

This file fixes the objects that every statement of the `GwExponent` library talks about.
A reader who wants to check *what* is proved needs this file and the headline file
`GwExponent/Theorems.lean`; everything else is proof.

* Data live in `Sp d = ℝ^d` (Euclidean). Under the null hypothesis the data are standard Gaussian
  (`γ d`), under the alternative they are `X + s` for a deterministic signal vector `s`.
* A **gate** is a positive quadratic test `xᵀ A x - tr A ≥ b` with `A ⪰ 0`, `‖A‖_F = 1`, `b ≥ 0`
  (the cut lies at or above the noise mean). Gates are fixed before seeing data.
* A **positive event** is a finite union of finite intersections ("clauses") of gate passes. Its
  `u`-relaxation lowers every threshold by `u`.
* A **search** (`Search`) is an arbitrary adaptive deterministic procedure (fix the random seed first)
  that evaluates gates in some data-dependent order. It is only required to obey the positive
  activation discipline of the paper: every evaluated gate has a witness clause of earlier evaluated
  passing gates, an alarm has a witness clause of evaluated passing gates, and outside the (enlarged)
  alarm event every activated gate is evaluated. The cost is the number of evaluated gates.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent

/-- The data space `ℝ^d`. -/
abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The null law: the standard Gaussian measure on `ℝ^d`. -/
noncomputable abbrev γ (d : ℕ) : Measure (Sp d) := stdGaussian (Sp d)

/-- The quadratic form `xᵀ A x`. -/
def qf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Sp d) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- The squared Frobenius norm `∑ᵢⱼ Aᵢⱼ²`. -/
def frob2 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

/-- The vector `A x` (half the gradient of `x ↦ xᵀ A x` for symmetric `A`). -/
def mulVecE {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Sp d) : Sp d :=
  WithLp.toLp 2 (A.mulVec x)

/-- A gate: the positive quadratic test `xᵀ A x - tr A ≥ b`. -/
structure Gate (d : ℕ) where
  A : Matrix (Fin d) (Fin d) ℝ
  b : ℝ
  psd : A.PosSemidef
  frob : frob2 A = 1
  b_nonneg : 0 ≤ b

namespace Gate

variable {d : ℕ}

/-- The centred score `F(x) = xᵀ A x - tr A`. -/
def score (g : Gate d) (x : Sp d) : ℝ := qf g.A x - g.A.trace

/-- `g` passes at `x` with relaxation `u` (threshold lowered by `u`). -/
def Pass (g : Gate d) (u : ℝ) (x : Sp d) : Prop := g.b - u ≤ g.score x

/-- Half gradient `A x` of the score. -/
def grad (g : Gate d) (x : Sp d) : Sp d := mulVecE g.A x

end Gate

/-- A positive Boolean event over gate indices `ι`: a finite union (over `clauses`) of finite
intersections of gate passes. The empty union is "false"; a union containing the empty clause is
"true". -/
structure PosEvent (ι : Type*) where
  clauses : Finset (Finset ι)

namespace PosEvent

variable {ι : Type*} {d : ℕ}

/-- `E` holds at `x` for the bank with every threshold relaxed by `u`. -/
def Holds (E : PosEvent ι) (bank : ι → Gate d) (u : ℝ) (x : Sp d) : Prop :=
  ∃ c ∈ E.clauses, ∀ i ∈ c, (bank i).Pass u x

/-- The set where `E` holds with relaxation `u`. -/
def set (E : PosEvent ι) (bank : ι → Gate d) (u : ℝ) : Set (Sp d) :=
  {x | E.Holds bank u x}

/-- Width bound: every clause has at most `w` gates. -/
def WidthLE (E : PosEvent ι) (w : ℕ) : Prop := ∀ c ∈ E.clauses, c.card ≤ w

/-- Clause-count bound: at most `N` clauses. -/
def ClausesLE (E : PosEvent ι) (N : ℕ) : Prop := E.clauses.card ≤ N

end PosEvent

/-- An adaptive positive-activation search over a finite bank of gates, for one fixed seed.

`run x` is the list of gates evaluated on input `x`, in evaluation order; `alarm x` is the decision.
`act i` is the activation event `E_i` of gate `i` and `alarmEv` the (possibly enlarged) alarm event
`A`, both positive events in the raw gate passes. The fields are exactly the assumptions of the
paper's model: nothing is assumed about *how* the order is chosen. -/
structure Search (d : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  bank : ι → Gate d
  act : ι → PosEvent ι
  alarmEv : PosEvent ι
  run : Sp d → List ι
  alarm : Sp d → Prop
  run_nodup : ∀ x, (run x).Nodup
  /-- Every evaluated gate was activated by a clause of *earlier* evaluated, passing gates. -/
  witness : ∀ x (k : ℕ) (hk : k < (run x).length),
    ∃ c ∈ (act ((run x).get ⟨k, hk⟩)).clauses, ∀ j ∈ c,
      (bank j).Pass 0 x ∧ ∃ k' < k, (run x)[k']? = some j
  /-- An alarm is witnessed by a clause of evaluated passing gates. -/
  alarm_witness : ∀ x, alarm x →
    ∃ c ∈ alarmEv.clauses, ∀ j ∈ c, (bank j).Pass 0 x ∧ j ∈ run x
  /-- Outside the alarm event every activated gate is evaluated. -/
  exhaustive : ∀ x, ¬ alarmEv.Holds bank 0 x → ∀ i, (act i).Holds bank 0 x → i ∈ run x

namespace Search

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cost of a run: the number of gate evaluations. -/
def cost (S : Search d ι) (x : Sp d) : ℕ := (S.run x).length

end Search

/-- The signal response `ν = sᵀ A s` of a gate. -/
def response {d : ℕ} (g : Gate d) (s : Sp d) : ℝ := qf g.A s

/-- The `r`-dimensional volume of the parallelepiped spanned by `v 0, …, v (r-1)`:
`√(det Gram)`; zero for linearly dependent vectors. -/
noncomputable def gramVol {d r : ℕ} (v : Fin r → Sp d) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j => inner ℝ (v i) (v j)))

/-- Squared Frobenius norm of a `j`-linear form on `ℝ^d`: the sum of squares of its values on
all `j`-tuples of standard basis vectors. -/
noncomputable def mfrob2 {d j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Sp d) ℝ) : ℝ :=
  ∑ i : Fin j → Fin d, (T (fun k => EuclideanSpace.single (i k) (1 : ℝ))) ^ 2

/-- The near set of a clause is flat: the half gradients of all gates of clause `c` whose score is
within `h` of their threshold lie within distance `η` of one linear subspace of dimension `≤ r - 1`. -/
def NearFlat {d : ℕ} {ι : Type*} (bank : ι → Gate d) (c : Finset ι) (x : Sp d) (h : ℝ) (r : ℕ)
    (η : ℝ) : Prop :=
  ∃ V : Submodule ℝ (Sp d), Module.finrank ℝ V ≤ r - 1 ∧
    ∀ i ∈ c, |(bank i).score x - (bank i).b| ≤ h →
      Metric.infDist ((bank i).grad x) (V : Set (Sp d)) ≤ η

end GwExponent
