-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkDefs

/-!
# Determinants and matrix products on shared data (r53 SHARED.md): definitions (part Shd, FROZEN)

Source: `SHARED.md` sect. 1 (Lemma M, Lemma R1), sect. 2 (Lemma S_k),
sect. 3 (Thm D, Cor D1), sect. 4 (Thm CB). Builds on part Spk (`SpkDefs`: `specNorm`, `liftM`, `cmean`,
`sigmaSq`, `hsSq`, `deff`, `labelFrac`) and on `Defs` (`eθ`, `FrameBound`, `mlExt`, `shift`, `nullVar`).
Definitions only (no `sorry`).

## Conventions

* **Letters and means.** Real letters (sign bits) form a finite type `κ`; a mean family is
  `μ : Θ → κ → ℝ` (for the chirp `κ = CIdx m`). The sign model with mean `y` is `prodLaw y`, so
  `E_y f = mlExt f y` and the response of a cube function `f` is `shift μ f θ = mlExt f (μ θ) - mlExt f 0`.
  No condition `|y| ≤ 1` is needed anywhere: all identities are algebraic (signed product weights).
* **Real-letter lifts (complex matrices).** `rliftM B y = ∑_l y_l • B_l` for `B : κ → Matrix r c ℂ` and real
  `y`. Part Spk's theorem is for complex samples (letters `L × Fin 2`, constant `2⁸`); for real letters the Shd
  files redo its proof chain with Spk's components (`SpkHerm`, `SpkDilNorm`, `SpkWordFrob`, `SpkContract`,
  `SpkFrameC`) and get constant `1` (`ShdMoment`).
* **Degree-k lifts.** Words of length `k` are `w : Fin k → κ`; `wordMean μ k θ w = ∏_t μ_θ(w t)` and
  `wliftM B y = ∑_w (∏_t y(w t)) • B_w` for `B : (Fin k → κ) → Matrix r c ℂ`. So a degree-k lift is the
  linear lift over the letter type `Fin k → κ` with mean family `wordMean μ k`; the frame bound at length
  `8` for `wordMean μ k` is the frame bound at length `8 k` for `μ` (package `ShdFrameWord`).
  `σ_k² = sigmaSq B`, `d_eff,k = deff B` (Spk definitions applied to the word-indexed family).
* **Determinants of real lifts.** `cmat X` is a real matrix viewed as complex. For letter matrices
  `A : κ → Matrix (Fin d) (Fin d) ℝ` and `M0`, `linLift A y = ∑_l y_l • A_l`, the cube function is
  `linDetFn M0 A x = det(M0 + ∑_l sgn(x_l) A_l)`, and `linCoef A l = cmat (A_l)` is the complex family whose
  `σ`, `d_eff` (Spk) enter the bounds. Rank-one letters: `r1Mat U V l = u_l v_lᵀ` (`vecMulVec`); then
  `det(M0 + linLift (r1Mat U V) y)` is affine in each `y_l` (Lemma R1).
* **Multilinearity.** `AffineEach F`: `F` is affine in each coordinate separately (others fixed).
* **Row-subset expansion.** `rowPiece M0 E S` has the rows of `E` on `S` and of `M0` elsewhere; then
  `det(M0 + E) = ∑_S det(rowPiece M0 E S)` (the notes' `∑_j <Λ^j E, C_j>` grouped by the row set).
* **Cofactor profile.** `profB β d s = ∑_{j=1}^{d} β_j s^j`. `DetProfile M0 β`: `β ≥ 0` and
  `|det(M0 + E) - det M0| ≤ profB β d ‖E‖` for every real `E` (`‖E‖` the spectral norm). This is a
  deterministic property of the fixed matrix `M0`, discharged by `detProfile_zero` (`M0 = 0`, `β = δ_d`) and
  `detProfile_had` (any `M0`, Hadamard profile `hadBeta M0 j = ∑_{|S| = j} ∏_{i ∉ S} |row_i M0|`).
* **Cauchy-Binet composition (Thm CB).** Letters `κ₁ ⊕ κ₂` (disjoint letter sets). Factor 1 is
  `cbM1 a b y = ∑_{l : κ₁} y(inl l) • a_l b_lᵀ` (`j × R`), factor 2 is `cbM2 c e y = ∑_{l : κ₂} y(inr l) • c_l e_lᵀ`
  (`R × j`), the cube function is `cbDetFn x = det(M1(sgn x) M2(sgn x))`, and the degree-2 lift of the
  product is `cbCoef w = cmat(a_l b_lᵀ c_l' e_l'ᵀ)` for `w = (inl l, inr l')` and `0` for other words.
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

section ShdDefs

variable {κ : Type*} [Fintype κ]
variable {Θ : Type*} [Fintype Θ]

/-- A real matrix viewed as a complex matrix. -/
noncomputable def cmat {m n : Type*} (X : Matrix m n ℝ) : Matrix m n ℂ := X.map (fun a : ℝ => (a : ℂ))

/-- Mean family of the words of length `k`: `∏_t μ_θ(w t)`. -/
noncomputable def wordMean (μ : Θ → κ → ℝ) (k : ℕ) (θ : Θ) (w : Fin k → κ) : ℝ :=
  ∏ t, μ θ (w t)

/-- Real-letter linear lift `∑_l y_l • B_l`. -/
noncomputable def rliftM {r c : Type*} (B : κ → Matrix r c ℂ) (y : κ → ℝ) : Matrix r c ℂ :=
  ∑ l, ((y l : ℝ) : ℂ) • B l

/-- Degree-`k` lift `∑_w (∏_t y(w t)) • B_w`. -/
noncomputable def wliftM {r c : Type*} {k : ℕ} (B : (Fin k → κ) → Matrix r c ℂ) (y : κ → ℝ) :
    Matrix r c ℂ :=
  ∑ w : Fin k → κ, (((∏ t, y (w t)) : ℝ) : ℂ) • B w

/-- Real linear lift `∑_l y_l • A_l` of real letter matrices. -/
noncomputable def linLift {n : Type*} (A : κ → Matrix n n ℝ) (y : κ → ℝ) : Matrix n n ℝ :=
  ∑ l, y l • A l

/-- The complex coefficient family `cmat A_l` (whose `σ`, `d_eff` enter the bounds). -/
noncomputable def linCoef {n : Type*} (A : κ → Matrix n n ℝ) (l : κ) : Matrix n n ℂ :=
  cmat (A l)

/-- The cube function `x ↦ det(M0 + ∑_l sgn(x_l) A_l)`. -/
noncomputable def linDetFn {n : Type*} [Fintype n] [DecidableEq n] (M0 : Matrix n n ℝ)
    (A : κ → Matrix n n ℝ) (x : κ → Bool) : ℝ :=
  (M0 + linLift A (fun l => sgn (x l))).det

/-- Rank-one letters `A_l = u_l v_lᵀ`. -/
def r1Mat {n : Type*} (U V : κ → n → ℝ) (l : κ) : Matrix n n ℝ :=
  vecMulVec (U l) (V l)

/-- `F` is affine in each coordinate separately. -/
def AffineEach [DecidableEq κ] (F : (κ → ℝ) → ℝ) : Prop :=
  ∀ (y : κ → ℝ) (a : κ), ∃ α β : ℝ, ∀ t : ℝ, F (Function.update y a t) = α + β * t

/-- Rows of `E` on `S`, rows of `M0` elsewhere. -/
def rowPiece {n : Type*} [DecidableEq n] (M0 E : Matrix n n ℝ) (S : Finset n) : Matrix n n ℝ :=
  fun i => if i ∈ S then E i else M0 i

/-- Euclidean norm of row `i` of a real matrix. -/
noncomputable def rowNormR {n : Type*} [Fintype n] (M : Matrix n n ℝ) (i : n) : ℝ :=
  Real.sqrt (∑ j, M i j ^ 2)

/-- Profile function `B(s) = ∑_{j=1}^{d} β_j s^j`. -/
noncomputable def profB (β : ℕ → ℝ) (d : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 d, β j * s ^ j

/-- Cofactor-profile bound of a fixed matrix `M0`. -/
def DetProfile {d : ℕ} (M0 : Matrix (Fin d) (Fin d) ℝ) (β : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ β j) ∧
    ∀ E : Matrix (Fin d) (Fin d) ℝ, |(M0 + E).det - M0.det| ≤ profB β d (specNorm (cmat E))

/-- Hadamard profile `β_j = ∑_{|S| = j} ∏_{i ∉ S} |row_i M0|`. -/
noncomputable def hadBeta {d : ℕ} (M0 : Matrix (Fin d) (Fin d) ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin d)).powersetCard j, ∏ i ∈ univ \ S, rowNormR M0 i

/-- First Cauchy-Binet factor `∑_{l : κ₁} y(inl l) • a_l b_lᵀ`. -/
noncomputable def cbM1 {κ₁ κ₂ m R : Type*} [Fintype κ₁] (a : κ₁ → m → ℝ) (b : κ₁ → R → ℝ)
    (y : κ₁ ⊕ κ₂ → ℝ) : Matrix m R ℝ :=
  ∑ l, y (Sum.inl l) • vecMulVec (a l) (b l)

/-- Second Cauchy-Binet factor `∑_{l : κ₂} y(inr l) • c_l e_lᵀ`. -/
noncomputable def cbM2 {κ₁ κ₂ m R : Type*} [Fintype κ₂] (c : κ₂ → R → ℝ) (e : κ₂ → m → ℝ)
    (y : κ₁ ⊕ κ₂ → ℝ) : Matrix R m ℝ :=
  ∑ l, y (Sum.inr l) • vecMulVec (c l) (e l)

/-- The cube function `x ↦ det(M1(sgn x) M2(sgn x))`. -/
noncomputable def cbDetFn {κ₁ κ₂ m R : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype m] [DecidableEq m]
    [Fintype R] (a : κ₁ → m → ℝ) (b : κ₁ → R → ℝ) (c : κ₂ → R → ℝ) (e : κ₂ → m → ℝ)
    (x : κ₁ ⊕ κ₂ → Bool) : ℝ :=
  (cbM1 (κ₂ := κ₂) a b (fun l => sgn (x l)) * cbM2 (κ₁ := κ₁) c e (fun l => sgn (x l))).det

/-- Degree-2 coefficient family of the product `M1 M2`. -/
noncomputable def cbCoef {κ₁ κ₂ m R : Type*} [Fintype R] (a : κ₁ → m → ℝ) (b : κ₁ → R → ℝ)
    (c : κ₂ → R → ℝ) (e : κ₂ → m → ℝ) (w : Fin 2 → κ₁ ⊕ κ₂) : Matrix m m ℂ :=
  match w 0, w 1 with
  | Sum.inl l, Sum.inr l' => cmat (vecMulVec (a l) (b l) * vecMulVec (c l') (e l'))
  | _, _ => 0

end ShdDefs

end GwExponent.Algebra
