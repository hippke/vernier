-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Footprint.Defs
import GwExponent.Algebra.PipeDefs
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Gaussian separation estimate and Gaussian streaming: shared definitions (part Gauss)

Source: `GE.md` sect. 1-4 and 7 (the r27 sampled Gaussian model).

Definitions only, no hypotheses hidden in them.

* **Sampled model (GE sect. 1).** Times `t : Fin Nt → ℝ`, heterodyne phases `φ : Fin Nt → ℝ`, `cch` complex channels.
  Phasor `gPhasor t φ λ = e(λ·p(t) + φ)`, `e(x) = exp(2πix)`, `p(t) = cubicp t = (t, t²/2, t³/6)`.
  Complex signal `gSigC t φ B D κ a λ (c,k) = (√κ/(D√B)) a_c v_k(λ)`; real coordinates `GIdx cch Nt = Fin cch × Fin Nt × Fin 2`
  (`0` = real part, `1` = imaginary part), real signal `gSig`. `gaussBetaSq κmax D B = κmax/(D²B)` (= β²).
  Labels: any measurable space `Θ` with a probability measure `μ`; the source parameters are measurable maps
  `lam : Θ → ℝ³`, `κ : Θ → ℝ`, `a : Θ → Fin cch → ℂ`.
* **Fejér objects (GE Thm 2.1 Steps 2-3).** `fejerDens l y = (1/l) sinc(πy/l)²` (Fourier transform `(1 - l|x|)₊`),
  `fejW l3 t t' = max 0 (1 - l3 |t³ - t'³|/6)`, and the predicate `FejerDom μ t φ lam C l3`: the Gram form of the label law
  is dominated by `C` times the banded Fejér kernel (the output of Steps 2-3 of the proof of Thm 2.1).
* **Separation currencies.** `rhoG μ s R = E_θ ∑_{j∈R} s_θj²` (= ρ(R)), `SepConst μ s R Λ` (quadratic form of
  `E s_{Rᶜ} s_{Rᶜ}ᵀ` bounded by `Λ`), `V4G μ s R blk = E_θ ∑_b (∑_{j∉R, blk j = b} s_θj²)²` (= V₄(P)).
* **Gaussian experiment.** `gNull ι = N(0, I)` on `ι → ℝ`, `gShift v` = law of `X + v`, `gProb P E = P(E)` (real),
  `avgKL μ s E = E_θ kl(P₀(E) ‖ P_θ(E))`.
* **Rectangle transcripts relative to a revealed set** `RectRel R blk H`, and the named hypothesis
  `WeakBlockGauss μ s` (= PIPE2 Lemma 3.1 followed by data processing to an event; GE sect. 3).
* **Streaming machines over arbitrary data** `GMachine ι α St` (as `Streaming.Machine` with `Bool` replaced by `α`),
  `pass`, `run`, `accSet`, measurable steps `MeasSteps`, the affine closure `affine`, and run blocks `runBlk`.
* `GaussShiftEquiv ι`: Gaussian shifts and `N(0, I)` have the same null sets.
-/

open MeasureTheory ProbabilityTheory Finset

namespace GwExponent.Algebra

/-! ### The sampled Gaussian model -/

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- The phasor `v(λ) = e(λ·p(t) + φ)` of a time `t` with heterodyne phase `φ`. -/
noncomputable def gPhasor (t φ : ℝ) (lam : ℝ × ℝ × ℝ) : ℂ := eC (dot3 lam (cubicp t) + φ)

/-- Complex signal `s_{(c,k)} = √κ a_c v_k(λ) / (D √B)`. -/
noncomputable def gSigC {cch Nt : ℕ} (t φ : Fin Nt → ℝ) (B D κ : ℝ) (a : Fin cch → ℂ)
    (lam : ℝ × ℝ × ℝ) (ck : Fin cch × Fin Nt) : ℂ :=
  ((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) * a ck.1 * gPhasor (t ck.2) (φ ck.2) lam

/-- Real coordinates: channel, time, quadrature (`0` real part, `1` imaginary part). -/
abbrev GIdx (cch Nt : ℕ) := Fin cch × Fin Nt × Fin 2

/-- Real signal on the real coordinates. -/
noncomputable def gSig {cch Nt : ℕ} (t φ : Fin Nt → ℝ) (B D κ : ℝ) (a : Fin cch → ℂ)
    (lam : ℝ × ℝ × ℝ) (j : GIdx cch Nt) : ℝ :=
  if j.2.2 = 0 then (gSigC t φ B D κ a lam (j.1, j.2.1)).re
  else (gSigC t φ B D κ a lam (j.1, j.2.1)).im

/-- The complex vector `w_{c,k} = u_{(c,k,0)} + i u_{(c,k,1)}` of a real vector on the real coordinates. -/
def cplxOf {cch Nt : ℕ} (u : GIdx cch Nt → ℝ) (c : Fin cch) (k : Fin Nt) : ℂ :=
  ⟨u (c, k, 0), u (c, k, 1)⟩

/-- `β² = κmax / (D² B)`. -/
noncomputable def gaussBetaSq (κmax D B : ℝ) : ℝ := κmax / (D ^ 2 * B)

/-- The real coordinates of the times with `|t_k| < w` (the revealed set `R_w`). -/
noncomputable def revSet {cch Nt : ℕ} (t : Fin Nt → ℝ) (w : ℝ) : Finset (GIdx cch Nt) :=
  univ.filter (fun j => |t j.2.1| < w)

/-! ### Fejér objects -/

/-- The Fejér density `ψ_l(y) = (1/l) sinc(π y / l)²`. -/
noncomputable def fejerDens (l y : ℝ) : ℝ := (1 / l) * (Real.sinc (Real.pi * y / l)) ^ 2

/-- The banded Fejér weight `(1 - l3 |t³ - t'³|/6)₊`. -/
noncomputable def fejW (l3 t t' : ℝ) : ℝ := max 0 (1 - l3 * |t ^ 3 - t' ^ 3| / 6)

/-- Domination of the Gram form of the label law by `C` times the banded Fejér kernel
(output of Steps 2-3 of GE Thm 2.1). -/
def FejerDom {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) {Nt : ℕ} (t φ : Fin Nt → ℝ)
    (lam : Θ → ℝ × ℝ × ℝ) (C l3 : ℝ) : Prop :=
  ∀ x : Fin Nt → ℂ, ∫ θ, ‖∑ k, x k * gPhasor (t k) (φ k) (lam θ)‖ ^ 2 ∂μ ≤
    C * ∑ k, ∑ k', ‖x k‖ * ‖x k'‖ * fejW l3 (t k) (t k')

/-- The product reference density `q(λ) = (1/l1) 1_{I1}(λ1) (1/l2) 1_{I2}(λ2) ψ_{l3}(λ3 - c3)`,
`I_r = [a_r, a_r + l_r]`, `c3 = a3 + l3/2`. -/
noncomputable def fejerRef (a1 a2 a3 l1 l2 l3 : ℝ) (lam : ℝ × ℝ × ℝ) : ℝ :=
  (Set.indicator (Set.Icc a1 (a1 + l1)) (fun _ => 1 / l1) lam.1) *
  (Set.indicator (Set.Icc a2 (a2 + l2)) (fun _ => 1 / l2) lam.2.1) *
  fejerDens l3 (lam.2.2 - (a3 + l3 / 2))

/-- The label box `[a1, a1+l1] × [a2, a2+l2] × [a3, a3+l3]`. -/
def labelBox (a1 a2 a3 l1 l2 l3 : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc a1 (a1 + l1) ×ˢ (Set.Icc a2 (a2 + l2) ×ˢ Set.Icc a3 (a3 + l3))

/-! ### Separation currencies (generic signal family) -/

section Currencies

variable {Θ ι κ : Type*} [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `ρ(R) = E_θ ∑_{j ∈ R} s_θj²`. -/
noncomputable def rhoG (μ : Measure Θ) (s : Θ → ι → ℝ) (R : Finset ι) : ℝ :=
  ∫ θ, ∑ j ∈ R, s θ j ^ 2 ∂μ

/-- `Λ` bounds the quadratic form of `E_θ s_{Rᶜ} s_{Rᶜ}ᵀ`. -/
def SepConst (μ : Measure Θ) (s : Θ → ι → ℝ) (R : Finset ι) (Λ : ℝ) : Prop :=
  ∀ u : ι → ℝ, ∫ θ, (∑ j ∈ Rᶜ, s θ j * u j) ^ 2 ∂μ ≤ Λ * ∑ j ∈ Rᶜ, u j ^ 2

/-- `V₄(P) = E_θ ∑_b |s_{θ,b}|⁴` for the blocks `b` of `blk` restricted to `Rᶜ`. -/
noncomputable def V4G (μ : Measure Θ) (s : Θ → ι → ℝ) (R : Finset ι) (blk : ι → κ) : ℝ :=
  ∫ θ, ∑ b, (∑ j ∈ Rᶜ.filter (fun j => blk j = b), s θ j ^ 2) ^ 2 ∂μ

end Currencies

/-! ### The Gaussian experiment -/

/-- The null law `N(0, I)` on `ι → ℝ`. -/
noncomputable def gNull (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

/-- The planted law: `X + v`, `X ~ N(0, I)`. -/
noncomputable def gShift {ι : Type*} [Fintype ι] (v : ι → ℝ) : Measure (ι → ℝ) :=
  (gNull ι).map (fun x => x + v)

/-- Probability of an event as a real number. -/
noncomputable def gProb {ι : Type*} (P : Measure (ι → ℝ)) (E : Set (ι → ℝ)) : ℝ := (P E).toReal

/-- `E_θ kl(P₀(E) ‖ P_θ(E))`. -/
noncomputable def avgKL {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] (μ : Measure Θ)
    (s : Θ → ι → ℝ) (E : Set (ι → ℝ)) : ℝ :=
  ∫ θ, klBin (gProb (gNull ι) E) (gProb (gShift (s θ)) E) ∂μ

/-- Gaussian shifts have the same null sets as `N(0, I)` (named hypothesis; true). -/
def GaussShiftEquiv (ι : Type*) [Fintype ι] : Prop :=
  ∀ (v : ι → ℝ) (E : Set (ι → ℝ)), MeasurableSet E → (gNull ι E = 0 ↔ gShift v E = 0)

/-! ### Rectangle transcripts and the Gaussian weak-block lemma -/

/-- Rectangle transcripts relative to a revealed set `R`: for inputs that agree on `R`, the fibres of `H`
are products over the blocks of `blk`. (The blocks of the coordinates in `R` are irrelevant.) -/
def RectRel {ι κ α T : Type*} [DecidableEq κ] (R : Finset ι) (blk : ι → κ) (H : (ι → α) → T) : Prop :=
  ∀ (x y : ι → α) (b : κ), (∀ j ∈ R, x j = y j) → H x = H y →
    H (fun j => if blk j = b then y j else x j) = H x

/-- **Named hypothesis: PIPE2 Lemma 3.1 (Gaussian weak-block lemma) followed by data processing.**
For every revealed set `R`, every partition `blk` of the coordinates whose blocks carry signal energy `≤ 1` outside `R`,
every finite rectangle transcript `H` (relative to `R`) with measurable fibres, every event `A` of the transcript and
every separation constant `Λ` of `Rᶜ`:
`E_θ kl(P₀(H ∈ A) ‖ P_θ(H ∈ A)) ≤ ρ(R)/2 + 8 Λ log|T| + 17 V₄`. -/
def WeakBlockGauss {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι] (μ : Measure Θ)
    (s : Θ → ι → ℝ) : Prop :=
  ∀ (R : Finset ι) (κ : Type) [Fintype κ] [DecidableEq κ] (blk : ι → κ) (T : Type) [Fintype T]
    [DecidableEq T] (H : (ι → ℝ) → T) (A : Set T),
    (∀ t, MeasurableSet (H ⁻¹' {t})) → RectRel R blk H →
    (∀ θ b, ∑ j ∈ Rᶜ.filter (fun j => blk j = b), s θ j ^ 2 ≤ 1) →
    ∀ Λ : ℝ, 0 ≤ Λ → SepConst μ s R Λ →
      avgKL μ s (H ⁻¹' A) ≤ rhoG μ s R / 2 + 8 * Λ * Real.log (Fintype.card T) + 17 * V4G μ s R blk

/-! ### Streaming machines over arbitrary data -/

/-- A deterministic streaming machine reading one datum of type `α` per step. -/
structure GMachine (ι α St : Type*) where
  init : St
  step : St → ι → α → St
  accept : St → Bool

namespace GMachine

variable {ι α St : Type*}

/-- One pass over the coordinates in `order`, from state `s`. -/
def pass (M : GMachine ι α St) (order : List ι) (x : ι → α) (s : St) : St :=
  order.foldl (fun s j => M.step s j (x j)) s

/-- The state after `p` passes. -/
def run (M : GMachine ι α St) (order : List ι) (p : ℕ) (x : ι → α) : St :=
  (M.pass order x)^[p] M.init

/-- The acceptance event after `p` passes. -/
def accSet (M : GMachine ι α St) (order : List ι) (p : ℕ) : Set (ι → α) :=
  {x | M.accept (M.run order p x) = true}

/-- Every transition is a measurable function of the datum read. -/
def MeasSteps (M : GMachine ι ℝ St) : Prop :=
  ∀ (s : St) (j : ι) (s' : St), MeasurableSet {a : ℝ | M.step s j a = s'}

/-- Affine closure: the machine run on `x0 + c • y` (public offset `x0`, scale `c`). -/
def affine (M : GMachine ι ℝ St) (x0 : ι → ℝ) (c : ℝ) : GMachine ι ℝ St :=
  ⟨M.init, fun s j a => M.step s j (x0 j + c * a), M.accept⟩

end GMachine

/-- Run blocks of a scan order: coordinate `j` is in block `⌊pos(j)/ℓ⌋`, `pos` = position in `order`. -/
def runBlk {ι : Type*} [DecidableEq ι] (order : List ι) (ℓ : ℕ) (j : ι) : Fin (order.length + 1) :=
  ⟨order.idxOf j / ℓ, Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans List.idxOf_le_length)⟩

end GwExponent.Algebra
