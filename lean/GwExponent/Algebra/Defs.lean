-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Streaming.Defs

/-!
# Polynomial detectors for the Boolean chirp problem: shared definitions

Source: `LOWER.md` sect. 1-2 and `ORDERED.md`
sect. 1-2. Everything is finite: a finite index type `ι` of sign bits (for the chirp `ι = CIdx m`, the `2n`
letters), a finite label type `Θ`, a mean family `μ : Θ → ι → ℝ`.

## Conventions (read this before using the file)

* **Detector.** A detector is a cube function `f : (ι → Bool) → ℝ` (the multilinear reduction of the
  polynomial computed by the circuit; on the cube they agree). `mlExt f y = ∑ₓ prodLaw y x * f x` is its
  multilinear extension `F(y)`; for `|yᵢ| ≤ 1` it is `E_y f`. `F(0) = E₀ f`.
* **Criterion.** `shift μ f θ = F(μ_θ) - F(0)`, `gap μ f = E_θ shift` (= mixture minus null acceptance),
  `nullVar f = Var₀ f = σ²`. `IsSpread μ f c K` is LOWER.md Def. 1.2:
  `c σ ≤ Δ` and `E_θ shift² ≤ K Δ²`.
* **Walsh/Fourier.** `walsh f S = E₀[f χ_S]`, `degPart f j y = ∑_{|S|=j} f̂(S) y^S` (`F_j`),
  `degNormSq f j = ‖f_j‖²`.
* **Words.** A word is a `List ι`. Words of length `j` are enumerated as `List.ofFn w`, `w : Fin j → ι`.
  A word series is `g : List ι → ℝ`. `wordPart g j y = ∑_{|I|=j} g_I y_I` (commuting evaluation),
  `lenNormSq g j = ‖g^{(j)}‖²`, `normSqUpTo g D = ∑_{j ≤ D} ‖g^{(j)}‖²`.
  `IsLift f g`: for every `j ≥ 1` and every `y`, `wordPart g j y = degPart f j y`, i.e. `g` lifts `F - F(0)`
  degree by degree, as commuting polynomials (the empty word is ignored).
  `SupportedLen g D`: `g` vanishes on words longer than `D`.
* **Hankel rank.** `res g I = (J ↦ g (I ++ J))` (residual of the prefix `I`), `residualSpan g` = span of all
  residuals, `hankelRank g = finrank` of it. **Only meaningful with `SupportedLen g D`** (then the span is
  finite-dimensional; `Module.finrank` is `0` on infinite-dimensional spaces, so every theorem using
  `hankelRank` carries a `SupportedLen` hypothesis).
* **Scaling.** `scaleLen k₀ g I = g I / k₀^|I|` (the `g'` of Thm 2.1).
* **Frame predicates (analytic inputs, never hidden in definitions).**
  `FrameBound μ j K`: for all real coefficients `c` on words of length `j`,
  `E_θ (∑_I c_I μ_{θ,I})² ≤ K ‖c‖²`. `OneSlot μ A` is the case `j = 1` written with vectors.
* **Linear representations.** `LinRep ι r` = matrices `A i` (r × r), vectors `ω, γ`; `wordMat (i :: I) =
  wordMat I * A i`, `val I = ω ⬝ (wordMat I) γ`; `Contractive`: `∑ᵢ ‖A i x‖² ≤ ‖x‖²` and `‖ω‖ ≤ 1`.
  This is the residual-space form of a word series (ORDERED.md sect. 2).
* **Phase ensembles.** `PLabel M = Π d : Fin 3, Fin (M d)`, `phaseMean β v θ (l, q) = β·(cos, sin)(2π θ·v l)`.
  The chirp is the instance `v l = (t, t², t³)/16`, `M = (m, m², m³)`, `β = h/√n` (`chirpVec`, `chirpM`).
  `BoxCount v M j B`: for every sign pattern `e` and every shift `z`, at most `B` tuples `l : Fin j → L`
  have `∑ₜ ±v(lₜ) ∈ z + [0,1/M₀)×[0,1/M₁)×[0,1/M₂) (mod 1)`.
  `ChirpBoxCount8 C` is ORDERED.md sect. 1 (box count `C n⁶` for 8-tuples), the only chirp-specific
  analytic hypothesis left.
* **ROABP.** `ROABP ι V`: layered branching program with vertex type `V` (size `= card V`), layer map `lay`,
  layer `t < N` reads variable `var t`, edges `lab u v` are arbitrary univariate polynomials in that
  variable, evaluated by backward recursion (`bwd`). `WF` = layered + read-once (injective `var` on `[0,N)`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-! ### Expectations, criterion -/

section Criterion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Uniform expectation over a finite label type. -/
noncomputable def eθ (φ : Θ → ℝ) : ℝ := (∑ θ, φ θ) / Fintype.card Θ

/-- Multilinear extension `F(y) = ∑ₓ ∏ᵢ (1 + yᵢ sgn xᵢ)/2 · f x`. -/
noncomputable def mlExt (f : (ι → Bool) → ℝ) (y : ι → ℝ) : ℝ := expect (prodLaw y) f

/-- Null variance `σ² = E₀ f² - (E₀ f)²`. -/
noncomputable def nullVar (f : (ι → Bool) → ℝ) : ℝ :=
  expect nullLaw (fun x => f x ^ 2) - (expect nullLaw f) ^ 2

/-- Variance under the planted mixture `P₁` (`σ₁²` of Lemma 1.3 (b)). -/
noncomputable def mixVar (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  mixExpect μ (fun x => f x ^ 2) - (mixExpect μ f) ^ 2

/-- `ΔF(θ) = F(μ_θ) - F(0)`. -/
noncomputable def shift (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (θ : Θ) : ℝ :=
  mlExt f (μ θ) - mlExt f 0

/-- Mean shift `Δ = E_θ ΔF(θ)`. -/
noncomputable def gap (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ := eθ (shift μ f)

/-- LOWER.md Def. 1.2: `(c, K)`-spread detector. -/
def IsSpread (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (c K : ℝ) : Prop :=
  c * Real.sqrt (nullVar f) ≤ gap μ f ∧ eθ (fun θ => shift μ f θ ^ 2) ≤ K * gap μ f ^ 2

/-- Single-label likelihood ratio `∏ᵢ (1 + μ₀ᵢ sgn xᵢ)` (LOWER.md Prop. 1.1). -/
noncomputable def lrFun (μ0 : ι → ℝ) (x : ι → Bool) : ℝ := ∏ i, (1 + μ0 i * sgn (x i))

/-- Indicator of `f x ≥ t` (one final threshold). -/
noncomputable def thrFun (f : (ι → Bool) → ℝ) (t : ℝ) (x : ι → Bool) : ℝ := if t ≤ f x then 1 else 0

end Criterion

/-! ### Walsh expansion -/

section Walsh

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Character `χ_S(x) = ∏_{i ∈ S} sgn xᵢ`. -/
noncomputable def chi (S : Finset ι) (x : ι → Bool) : ℝ := ∏ i ∈ S, sgn (x i)

/-- Walsh coefficient `f̂(S) = E₀[f χ_S]`. -/
noncomputable def walsh (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  expect nullLaw (fun x => f x * chi S x)

/-- Degree-`j` part `F_j(y) = ∑_{|S| = j} f̂(S) ∏_{i∈S} yᵢ`. -/
noncomputable def degPart (f : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset ι).powersetCard j, walsh f S * ∏ i ∈ S, y i

/-- `‖f_j‖² = ∑_{|S| = j} f̂(S)²`. -/
noncomputable def degNormSq (f : (ι → Bool) → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset ι).powersetCard j, walsh f S ^ 2

end Walsh

/-! ### Words and word series -/

section Words

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∑_{|I| = j} g_I y_I` with commuting `y`. -/
noncomputable def wordPart (g : List ι → ℝ) (j : ℕ) (y : ι → ℝ) : ℝ :=
  ∑ w : Fin j → ι, g (List.ofFn w) * ∏ t, y (w t)

/-- `‖g^{(j)}‖²`. -/
noncomputable def lenNormSq (g : List ι → ℝ) (j : ℕ) : ℝ := ∑ w : Fin j → ι, g (List.ofFn w) ^ 2

/-- `∑_{j ≤ D} ‖g^{(j)}‖²`. -/
noncomputable def normSqUpTo (g : List ι → ℝ) (D : ℕ) : ℝ := ∑ j ∈ range (D + 1), lenNormSq g j

/-- `g` vanishes on words longer than `D`. -/
def SupportedLen (g : List ι → ℝ) (D : ℕ) : Prop := ∀ I : List ι, D < I.length → g I = 0

/-- `g` is an ordered lift of `F - F(0)`: equal degree by degree as commuting polynomials. -/
def IsLift (f : (ι → Bool) → ℝ) (g : List ι → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ y : ι → ℝ, wordPart g j y = degPart f j y

/-- Residual series of a prefix. -/
def res (g : List ι → ℝ) (I : List ι) : List ι → ℝ := fun J => g (I ++ J)

/-- Span of all residuals (the residual space `V`). -/
noncomputable def residualSpan (g : List ι → ℝ) : Submodule ℝ (List ι → ℝ) :=
  Submodule.span ℝ (Set.range (res g))

/-- Hankel rank (meaningful only for finitely supported `g`, see the header). -/
noncomputable def hankelRank (g : List ι → ℝ) : ℕ := Module.finrank ℝ (residualSpan g)

/-- `g'_I = k₀^{-|I|} g_I`. -/
noncomputable def scaleLen (k0 : ℝ) (g : List ι → ℝ) : List ι → ℝ := fun I => g I / k0 ^ I.length

/-- Word series supported on `pos`-increasing words (all words, the empty word included):
`I ↦ f̂(set I)` if `pos` strictly increases along `I`, else `0`. -/
noncomputable def fullSorted (pos : ι → ℕ) (f : (ι → Bool) → ℝ) (I : List ι) : ℝ :=
  if List.IsChain (fun a b => pos a < pos b) I then walsh f I.toFinset else 0

/-- The sorted lift of `F - F(0)`: `fullSorted` with the empty word removed. -/
noncomputable def sortedLift (pos : ι → ℕ) (f : (ι → Bool) → ℝ) (I : List ι) : ℝ :=
  if I = [] then 0 else fullSorted pos f I

/-- The word series with a single `1` at the empty word. -/
def deltaNil : List ι → ℝ := fun I => if I = [] then 1 else 0

end Words

/-! ### Frame predicates (analytic inputs) -/

section Frame

variable {ι : Type*} [Fintype ι] {Θ : Type*} [Fintype Θ]

/-- Frame bound at word length `j` with constant `K`. -/
def FrameBound (μ : Θ → ι → ℝ) (j : ℕ) (K : ℝ) : Prop :=
  ∀ c : (Fin j → ι) → ℝ,
    eθ (fun θ => (∑ w : Fin j → ι, c w * ∏ t, μ θ (w t)) ^ 2) ≤ K * ∑ w, c w ^ 2

/-- One-slot bound `‖E_θ μ μᵀ‖_op ≤ A`. -/
def OneSlot (μ : Θ → ι → ℝ) (A : ℝ) : Prop :=
  ∀ a : ι → ℝ, eθ (fun θ => (∑ i, μ θ i * a i) ^ 2) ≤ A * ∑ i, a i ^ 2

end Frame

/-! ### Linear representations (residual-space form) -/

section LinRep

/-- Squared Euclidean norm on `Fin r → ℝ`. -/
def nsq {r : ℕ} (x : Fin r → ℝ) : ℝ := ∑ a, x a ^ 2

/-- Squared Frobenius norm. -/
def frob {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : ℝ := ∑ a, ∑ b, A a b ^ 2

/-- A linear representation of dimension `r` of a word series. -/
structure LinRep (ι : Type*) (r : ℕ) where
  A : ι → Matrix (Fin r) (Fin r) ℝ
  ω : Fin r → ℝ
  γ : Fin r → ℝ

namespace LinRep

variable {ι : Type*} [Fintype ι] {r : ℕ}

/-- `wordMat [i₁, …, iₖ] = A_{iₖ} ⋯ A_{i₁}` (`A_{i₁}` acts first). -/
def wordMat (R : LinRep ι r) : List ι → Matrix (Fin r) (Fin r) ℝ
  | [] => 1
  | i :: I => wordMat R I * R.A i

/-- Coefficient of the word `I`: `ω ⬝ wordMat I γ`. -/
def val (R : LinRep ι r) (I : List ι) : ℝ := R.ω ⬝ᵥ (R.wordMat I).mulVec R.γ

/-- `M(y) = ∑ᵢ yᵢ Aᵢ`. -/
def op (R : LinRep ι r) (y : ι → ℝ) : Matrix (Fin r) (Fin r) ℝ := ∑ i, y i • R.A i

/-- Contractivity: `∑ᵢ ‖Aᵢ x‖² ≤ ‖x‖²` and `‖ω‖ ≤ 1`. -/
def Contractive (R : LinRep ι r) : Prop :=
  (∀ x : Fin r → ℝ, ∑ i, nsq ((R.A i).mulVec x) ≤ nsq x) ∧ nsq R.ω ≤ 1

end LinRep

end LinRep

/-! ### Three-frequency phase ensembles and the chirp -/

section Phase

/-- Labels `θ ∈ Fin M₀ × Fin M₁ × Fin M₂` as a pi type. -/
abbrev PLabel (M : Fin 3 → ℕ) := (d : Fin 3) → Fin (M d)

/-- `θ · y = ∑_d θ_d y_d`. -/
noncomputable def pdot {M : Fin 3 → ℕ} (θ : PLabel M) (y : Fin 3 → ℝ) : ℝ := ∑ d, ((θ d : ℕ) : ℝ) * y d

/-- `β (cos, sin)(2π θ · v l)` at the letter `(l, q)`. -/
noncomputable def phaseMean {L : Type*} {M : Fin 3 → ℕ} (β : ℝ) (v : L → Fin 3 → ℝ) (θ : PLabel M)
    (i : L × Fin 2) : ℝ :=
  β * (if i.2 = 0 then Real.cos (2 * Real.pi * pdot θ (v i.1))
    else Real.sin (2 * Real.pi * pdot θ (v i.1)))

/-- `±1` of a sign-pattern bit. -/
def esgn (b : Bool) : ℝ := if b then 1 else -1

/-- Phase vector of a tuple with sign pattern `e`: `∑ₜ e_t v(l_t)`. -/
noncomputable def tupleVec {L : Type*} {j : ℕ} (v : L → Fin 3 → ℝ) (e : Fin j → Bool) (l : Fin j → L) :
    Fin 3 → ℝ :=
  fun d => ∑ t, esgn (e t) * v (l t) d

/-- Box count: at most `B` tuples per box `z + ∏_d [0, 1/M_d)` on the torus, for every sign pattern. -/
def BoxCount {L : Type*} [Fintype L] (v : L → Fin 3 → ℝ) (M : Fin 3 → ℕ) (j : ℕ) (B : ℝ) : Prop :=
  ∀ (e : Fin j → Bool) (z : Fin 3 → ℝ),
    (((univ : Finset (Fin j → L)).filter
      (fun l => ∀ d, Int.fract (tupleVec v e l d - z d) < 1 / (M d : ℝ))).card : ℝ) ≤ B

/-- Per-slot change of basis `(cos, sin) → (e^{+iφ}, e^{-iφ})`: `cos = (e⁺ + e⁻)/2`,
`sin = (-i/2) e⁺ + (i/2) e⁻` (`true` = `+`). -/
noncomputable def wco (e : Bool) (q : Fin 2) : ℂ :=
  if q = 0 then 1 / 2 else (if e then -Complex.I / 2 else Complex.I / 2)

/-- Transformed coefficients `c^{(e)}_l = ∑_q c_{(l,q)} ∏ₜ wco(eₜ, qₜ)`. -/
noncomputable def ctil {L : Type*} {j : ℕ} (c : (Fin j → L × Fin 2) → ℝ) (e : Fin j → Bool)
    (l : Fin j → L) : ℂ :=
  ∑ q : Fin j → Fin 2, (c (fun t => (l t, q t)) : ℂ) * ∏ t, wco (e t) (q t)

/-- `e(x) = exp(2πi x)`. -/
noncomputable def cexp (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Fejér-type kernel `|∑_{p < 2M} e(p u)|²`. -/
noncomputable def fejer (M : ℕ) (u : ℝ) : ℝ := ‖∑ p ∈ range (2 * M), cexp ((p : ℝ) * u)‖ ^ 2

/-- Majorant of `fejer M` on the box `b`: `4M²` at the two boxes next to `0 (mod 1)`,
else `M²/(4 min(b, M-1-b)²)`. -/
noncomputable def kerB (M b : ℕ) : ℝ :=
  if b = 0 ∨ M ≤ b + 1 then 4 * (M : ℝ) ^ 2 else (M : ℝ) ^ 2 / (4 * (min b (M - 1 - b) : ℝ) ^ 2)

/-- Chirp phase vectors `(t, t², t³)/16`. -/
noncomputable def chirpVec (m : ℕ) (l : Fin (m ^ 3)) : Fin 3 → ℝ :=
  fun d => ctime m l ^ ((d : ℕ) + 1) / 16

/-- Chirp label sides `(m, m², m³)`. -/
def chirpM (m : ℕ) : Fin 3 → ℕ := fun d => m ^ ((d : ℕ) + 1)

/-- **Analytic input (ORDERED.md sect. 1).** For 8-tuples of chirp times, every sign pattern and every box
of sides `(1/m, 1/m², 1/n)` on the torus contains at most `C n⁶ = C m¹⁸` tuples. -/
def ChirpBoxCount8 (C : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → BoxCount (chirpVec m) (chirpM m) 8 (C * (m : ℝ) ^ 18)

end Phase

/-! ### Read-once oblivious algebraic branching programs -/

section ROABP

/-- A layered ABP with vertex type `V`. Layer `t < N` reads the variable `var t`; the edge `u → v`
carries a univariate polynomial `lab u v` evaluated at that variable. -/
structure ROABP (ι V : Type*) where
  N : ℕ
  lay : V → ℕ
  var : ℕ → ι
  lab : V → V → Polynomial ℝ
  src : V
  snk : V

namespace ROABP

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- Well formed: source at layer 0, sink at layer `N`, edges go from layer `t < N` to `t + 1`, and the
program is read-once (`var` injective on `[0, N)`). -/
def WF (P : ROABP ι V) : Prop :=
  P.lay P.src = 0 ∧ P.lay P.snk = P.N ∧
  (∀ u v, P.lab u v ≠ 0 → P.lay u < P.N ∧ P.lay v = P.lay u + 1) ∧
  (∀ a b, a < P.N → b < P.N → P.var a = P.var b → a = b)

/-- Backward path sums: `bwd x 0 v = [v = snk]`,
`bwd x (k+1) v = ∑_w lab(v,w)(x_{var(lay v)}) · bwd x k w`. -/
noncomputable def bwd (P : ROABP ι V) (x : ι → ℝ) : ℕ → V → ℝ
  | 0 => fun v => if v = P.snk then 1 else 0
  | k + 1 => fun v => ∑ w, (P.lab v w).eval (x (P.var (P.lay v))) * bwd P x k w

/-- The cube function computed from the vertex `v` to the sink. -/
noncomputable def vfun (P : ROABP ι V) (v : V) (x : ι → Bool) : ℝ :=
  P.bwd (fun i => sgn (x i)) (P.N - P.lay v) v

/-- The cube function computed by the program. -/
noncomputable def cubeFun (P : ROABP ι V) : (ι → Bool) → ℝ := P.vfun P.src

/-- Position of a variable in the reading order (unread variables come after `N`, injectively). -/
noncomputable def pos (P : ROABP ι V) (i : ι) : ℕ := by
  classical
  exact if h : ∃ t, t < P.N ∧ P.var t = i then Nat.find h else P.N + (Fintype.equivFin ι i : ℕ)

end ROABP

end ROABP

end GwExponent.Algebra
