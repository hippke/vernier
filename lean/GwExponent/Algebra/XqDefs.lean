-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic
import GwExponent.Algebra.GaussDefs

/-!
# Threshold tests of arbitrary symmetric quadratic forms: shared definitions (part Xq, no sorry)

Source: `CROSSCORR.md` sect. 2 (Thm CC, Cor CC) and `TREESHARED.md` sect. 4-6
(rare-test searches).

Objects (all fully defined; no hypothesis is hidden in a definition):

* **Coordinate layer** (independent `N(0,1)` coordinates `z : κ → ℝ`, law `gNull κ`; eigenvalues `a : κ → ℝ`).
  - `xqBig a a0 = {i : a0 < |a i|}` (big eigenvalues), `xqSmall a a0` its complement (as filters of `univ`).
  - `xqMs a a0 t = ∏_{small} e^{-t aᵢ} / √(1 - 2 t aᵢ)` = `E₀ e^{t Y_s}`, `Y_s = ∑_{small} aᵢ (zᵢ² - 1)`.
  - `xqTrS a a0 = ∑_{small} aᵢ`, `xqYb a a0 z = ∑_{big} aᵢ zᵢ²`.
  - `xqG Ms t x = min 1 (e^{-t x} Ms)`: the semi-Chernoff function.
  - `xqCProxy a a0 t η = E₀ xqG (Ms) t (η - trS - Y_b)`: the semi-Chernoff proxy `p̂` of the test
    `∑ aᵢ zᵢ² ≥ η` (Markov on the small chaos, conditionally on the big powers).
  - `xqPhi a a0 t m = ∑_{small} t aᵢ mᵢ² / (1 - 2 t aᵢ)` (= `t μᵀ A_s (I - 2t A_s)⁻¹ μ`), the tilt functional.
  - `xqCFoot a a0 t ε s⋆ m`: footprint condition `(∃ i ∈ big, s⋆ < mᵢ²) ∨ ε < φ(m)`.
  - `xqSStar ε H Λ = ε² / (H Λ)`: the footprint threshold `s⋆` (`H` bounds the signal energy, `Λ ≥ ln(1/p̂)`).
* **Data layer** (`Sp d`, `γ d`, a real symmetric matrix `A` with `hA : A.IsHermitian`): eigenvalues
  `hA.eigenvalues`, eigenvector basis `hA.eigenvectorBasis` (Mathlib's choice), eigen-coordinates
  `xqCoord hA v i = ⟪uᵢ, v⟫`; the proxy `xqProxy hA a0 t η = ∫ xqG(...)(η - trS - ∑_{big} aᵢ ⟪uᵢ,x⟫²) dγ d` and the
  footprint `xqFoot hA a0 t ε s⋆ v`. Both are basis-independent in substance (the big part is a spectral
  projection), but the Lean objects use the fixed Mathlib basis; theorems (i) and (ii) refer to the same object.
* **Gates and searches.** `XqGate d`: a symmetric (not necessarily PSD) quadratic test `xᵀ A x - tr A ≥ b`,
  `‖A‖_F = 1`, any real `b`. `PosEvent.xqHolds` / `xqSet`: positive events over such gates. `XqSearch d ι`: the
  adaptive positive-activation search of `GwExponent.Search` with `XqGate`s instead of PSD `Gate`s (same fields).
  `XqSearch.uncond`: the gates with the empty activation clause (evaluated without any earlier pass).
  `Gate.toXq`, `Search.toXq`: every PSD gate / search is an `Xq` gate / search (same run, alarm, cost).
  `XqGate.proxy g t`: proxy of the gate with Chernoff parameter `t` and split level `a0 = 1/(4t)`;
  `XqGate.foot g t ε H Λ`: its footprint at threshold `s⋆ = ε²/(HΛ)`.
* `xqWMat u c = ∑ᵢ cᵢ uᵢ uᵢᵀ` (weighted rank-one projectors of an orthonormal basis).
* `xqMass F j Θ H Λ ε = F (16 Θ² (HΛ/ε²)^j + 2 (2Θ/ε)^j)`: the footprint mass bound per test (Thm CC (ii) with the
  pair-response moment `∫ ν^j ≤ F` in place of the 8-tensor frame bound).
* Instances: `xqChirpSig m h θ` (the chirp means `chirpMean m h θ` as a vector of `Sp (card (CIdx m))`) and the
  uniform label law `xqUnif Θ`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

/-! ### Coordinate layer -/

section Coord

variable {κ : Type*} [Fintype κ]

/-- Big eigenvalues: `|aᵢ| > a0`. -/
noncomputable def xqBig (a : κ → ℝ) (a0 : ℝ) : Finset κ := univ.filter (fun i => a0 < |a i|)

/-- Small eigenvalues: `|aᵢ| ≤ a0`. -/
noncomputable def xqSmall (a : κ → ℝ) (a0 : ℝ) : Finset κ := univ.filter (fun i => ¬ a0 < |a i|)

/-- `M_s(t) = ∏_{small} e^{-t aᵢ} (1 - 2 t aᵢ)^{-1/2}`. -/
noncomputable def xqMs (a : κ → ℝ) (a0 t : ℝ) : ℝ :=
  ∏ i ∈ xqSmall a a0, Real.exp (-(t * a i)) / Real.sqrt (1 - 2 * t * a i)

/-- Trace of the small part. -/
noncomputable def xqTrS (a : κ → ℝ) (a0 : ℝ) : ℝ := ∑ i ∈ xqSmall a a0, a i

/-- Big part of the form: `Y_b(z) = ∑_{big} aᵢ zᵢ²`. -/
noncomputable def xqYb (a : κ → ℝ) (a0 : ℝ) (z : κ → ℝ) : ℝ := ∑ i ∈ xqBig a a0, a i * z i ^ 2

/-- The semi-Chernoff function `g(x) = min(1, e^{-t x} M_s)`. -/
noncomputable def xqG (Ms t x : ℝ) : ℝ := min 1 (Real.exp (-(t * x)) * Ms)

/-- The semi-Chernoff proxy `p̂ = E₀ g(η - tr A_s - Y_b)` of the test `∑ aᵢ zᵢ² ≥ η`. -/
noncomputable def xqCProxy (a : κ → ℝ) (a0 t η : ℝ) : ℝ :=
  ∫ z, xqG (xqMs a a0 t) t (η - xqTrS a a0 - xqYb a a0 z) ∂(gNull κ)

/-- The tilt functional `φ(m) = ∑_{small} t aᵢ mᵢ² / (1 - 2 t aᵢ)`. -/
noncomputable def xqPhi (a : κ → ℝ) (a0 t : ℝ) (m : κ → ℝ) : ℝ :=
  ∑ i ∈ xqSmall a a0, t * a i * m i ^ 2 / (1 - 2 * t * a i)

/-- Footprint condition: some big coordinate carries signal energy `> s⋆`, or the tilt exceeds `ε`. -/
def xqCFoot (a : κ → ℝ) (a0 t ε sStar : ℝ) (m : κ → ℝ) : Prop :=
  (∃ i ∈ xqBig a a0, sStar < m i ^ 2) ∨ ε < xqPhi a a0 t m

/-- Joining coordinates in `p` and outside `p` (the inverse of `Equiv.piEquivPiSubtypeProd`). -/
def xqJoin (p : κ → Prop) [DecidablePred p] (zb : {i // p i} → ℝ) (zs : {i // ¬ p i} → ℝ) : κ → ℝ :=
  fun i => if h : p i then zb ⟨i, h⟩ else zs ⟨i, h⟩

end Coord

/-- Footprint threshold `s⋆ = ε² / (H Λ)`. -/
noncomputable def xqSStar (ε H Λ : ℝ) : ℝ := ε ^ 2 / (H * Λ)

/-- Footprint mass bound per test: `F (16 Θ² (HΛ/ε²)^j + 2 (2Θ/ε)^j)`. -/
noncomputable def xqMass (F : ℝ) (j : ℕ) (Θ H Λ ε : ℝ) : ℝ :=
  F * (16 * Θ ^ 2 * (H * Λ / ε ^ 2) ^ j + 2 * (2 * Θ / ε) ^ j)

/-! ### Data layer -/

section Data

variable {d : ℕ}

/-- Eigen-coordinates `⟪uᵢ, v⟫` of a vector. -/
noncomputable def xqCoord {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (v : Sp d) : Fin d → ℝ :=
  fun i => inner ℝ (hA.eigenvectorBasis i) v

/-- The semi-Chernoff proxy of the test `xᵀ A x ≥ η` on `γ d`:
`E₀ min(1, e^{-t (η - tr A_s - ∑_{big} aᵢ ⟪uᵢ,x⟫²)} M_s(t))`. -/
noncomputable def xqProxy {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (a0 t η : ℝ) : ℝ :=
  ∫ x, xqG (xqMs hA.eigenvalues a0 t) t
    (η - xqTrS hA.eigenvalues a0 - xqYb hA.eigenvalues a0 (xqCoord hA x)) ∂(γ d)

/-- The footprint of the test (a set of signal vectors). -/
def xqFoot {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (a0 t ε sStar : ℝ) (v : Sp d) : Prop :=
  xqCFoot hA.eigenvalues a0 t ε sStar (xqCoord hA v)

/-- The weighted sum of rank-one projectors `∑ᵢ cᵢ uᵢ uᵢᵀ` for an orthonormal basis `u` (used to build the PSD
gates `uᵢuᵢᵀ`, `A_s⁺`, `A_s²` of the footprint count). -/
noncomputable def xqWMat (u : OrthonormalBasis (Fin d) ℝ (Sp d)) (c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun k l => ∑ i, c i * u i k * u i l

end Data

/-! ### Gates and searches with arbitrary symmetric forms -/

/-- A symmetric gate: the test `xᵀ A x - tr A ≥ b` with `A` real symmetric (any signature), `‖A‖_F = 1`. -/
structure XqGate (d : ℕ) where
  A : Matrix (Fin d) (Fin d) ℝ
  b : ℝ
  symm : A.IsHermitian
  frob : frob2 A = 1

namespace XqGate

variable {d : ℕ}

/-- The centred score `xᵀ A x - tr A`. -/
def score (g : XqGate d) (x : Sp d) : ℝ := qf g.A x - g.A.trace

/-- `g` passes at `x` with relaxation `u`. -/
def Pass (g : XqGate d) (u : ℝ) (x : Sp d) : Prop := g.b - u ≤ g.score x

/-- The raw threshold `η = b + tr A` (the test is `xᵀ A x ≥ η`). -/
def eta (g : XqGate d) : ℝ := g.b + g.A.trace

/-- Proxy of the gate with Chernoff parameter `t` and split level `a0 = 1/(4t)`. -/
noncomputable def proxy (g : XqGate d) (t : ℝ) : ℝ := xqProxy g.symm (1 / (4 * t)) t g.eta

/-- Footprint of the gate (signal vectors), split level `1/(4t)`, threshold `s⋆ = ε²/(HΛ)`. -/
def foot (g : XqGate d) (t ε H Λ : ℝ) (v : Sp d) : Prop :=
  xqFoot g.symm (1 / (4 * t)) t ε (xqSStar ε H Λ) v

end XqGate

/-- Every PSD gate is a symmetric gate. -/
def _root_.GwExponent.Gate.toXq {d : ℕ} (g : Gate d) : XqGate d := ⟨g.A, g.b, g.psd.isHermitian, g.frob⟩

section PosEventXq

variable {ι : Type*} {d : ℕ}

/-- `E` holds at `x` for a bank of symmetric gates with relaxation `u`. -/
def _root_.GwExponent.PosEvent.xqHolds (E : PosEvent ι) (bank : ι → XqGate d) (u : ℝ) (x : Sp d) : Prop :=
  ∃ c ∈ E.clauses, ∀ i ∈ c, (bank i).Pass u x

/-- The set where `E` holds. -/
def _root_.GwExponent.PosEvent.xqSet (E : PosEvent ι) (bank : ι → XqGate d) (u : ℝ) : Set (Sp d) :=
  {x | E.xqHolds bank u x}

end PosEventXq

/-- An adaptive positive-activation search over a finite bank of symmetric gates: the fields of
`GwExponent.Search` verbatim, with `XqGate` in place of the PSD `Gate`. -/
structure XqSearch (d : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  bank : ι → XqGate d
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
  exhaustive : ∀ x, ¬ alarmEv.xqHolds bank 0 x → ∀ i, (act i).xqHolds bank 0 x → i ∈ run x

namespace XqSearch

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cost of a run: the number of gate evaluations. -/
def cost (S : XqSearch d ι) (x : Sp d) : ℕ := (S.run x).length

/-- The unconditionally activated gates (empty activation clause). -/
def uncond (S : XqSearch d ι) : Finset ι := univ.filter (fun i => ∅ ∈ (S.act i).clauses)

end XqSearch

/-- Every PSD search is a symmetric search with the same run, alarm and cost. -/
def _root_.GwExponent.Search.toXq {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Search d ι) : XqSearch d ι where
  bank i := (S.bank i).toXq
  act := S.act
  alarmEv := S.alarmEv
  run := S.run
  alarm := S.alarm
  run_nodup := S.run_nodup
  witness := S.witness
  alarm_witness := S.alarm_witness
  exhaustive := S.exhaustive

/-! ### Instances -/

/-- The chirp means as a vector of `Sp (card (CIdx m))` (coordinates ordered by `Fintype.equivFin`). -/
noncomputable def xqChirpSig (m : ℕ) (h : ℝ) (θ : GwExponent.Streaming.Label m) :
    Sp (Fintype.card (GwExponent.Streaming.CIdx m)) :=
  WithLp.toLp 2 (fun k => GwExponent.Streaming.chirpMean m h θ
    ((Fintype.equivFin (GwExponent.Streaming.CIdx m)).symm k))

/-- The uniform law on a finite label type. -/
noncomputable def xqUnif (Θ : Type*) [Fintype Θ] [MeasurableSpace Θ] : Measure Θ :=
  ((Fintype.card Θ : ℝ≥0∞)⁻¹) • Measure.count

end GwExponent.Algebra
