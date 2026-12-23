-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DsumThmE
import GwExponent.Algebra.DsumChirp

/-!
# Sums of statistics on disjoint segments (semi-coherent stacking): headline theorems (package `DsumMain`)

Source: `ATTACK4.md` sect. 3.1 (Prop SC) and the standard independence argument.

Direct-sum lemma. `f = ∑_q f_q`, `f_q` depends only on the letters in `A q`, the `A q` pairwise disjoint; null (uniform) measure on the
sign cube; every real mean vector:
(a) `Var₀ f = ∑_q Var₀ f_q`;  (b) `shift f = ∑_q shift f_q`;
(c) `(shift f)² ≤ (∑_q ρ_q²) Var₀ f` whenever `(shift f_q)² ≤ ρ_q² Var₀ f_q`; with the window chi-square bound per segment
    `(shift f)² ≤ (∑_q (∏_{A q}(1 + μ²) - 1)) Var₀ f`, and this sum is at most the union's `∏_{⋃ A q}(1 + μ²) - 1`:
    a sum over disjoint segments cannot combine the segments' signal coherently (linear in the number of segments, not exponential
    in the total energy).
Thm E per segment: `(shift f)² ≤ (∑_q (exp E_q - 1)) Var₀ f`.
Chirp: a stack of `Q` short segments (at most `L` sample times, or letters, each) that is `(c, K)`-spread needs
`Q (e^(L h²/n) - 1) ≥ c²`: the semi-coherent sensitivity law. No hypothesis on the chirp.

Every proof is `exact` of the package theorem named in the docstring.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*} [Fintype Θ]

/-- (a) `dsum_nullVar`. -/
theorem dsum_main_nullVar {A : κ → Finset ι} (hA : DsumDisj A) {f : κ → (ι → Bool) → ℝ}
    (hf : ∀ q, DepOn (A q) (f q)) : nullVar (dsumF f) = ∑ q, nullVar (f q) := by
  exact dsum_nullVar hA hf

/-- (b) `dsum_shift`. -/
theorem dsum_main_shift (μ : Θ → ι → ℝ) (f : κ → (ι → Bool) → ℝ) (θ : Θ) :
    shift μ (dsumF f) θ = ∑ q, shift μ (f q) θ := by
  exact dsum_shift μ f θ

/-- (c) general `dsum_shift_sq_rho`. -/
theorem dsum_main_rho (μ : Θ → ι → ℝ) {A : κ → Finset ι} (hA : DsumDisj A) {f : κ → (ι → Bool) → ℝ}
    (hf : ∀ q, DepOn (A q) (f q)) (θ : Θ) {ρ : κ → ℝ}
    (hρ : ∀ q, shift μ (f q) θ ^ 2 ≤ ρ q ^ 2 * nullVar (f q)) :
    shift μ (dsumF f) θ ^ 2 ≤ (∑ q, ρ q ^ 2) * nullVar (dsumF f) := by
  exact dsum_shift_sq_rho μ hA hf θ hρ

/-- (c) with the window chi-square per segment: `dsum_window_chi2`. -/
theorem dsum_main_window (μ : Θ → ι → ℝ) {A : κ → Finset ι} (hA : DsumDisj A) {f : κ → (ι → Bool) → ℝ}
    (hf : ∀ q, DepOn (A q) (f q)) (θ : Θ) :
    shift μ (dsumF f) θ ^ 2 ≤ dsumChi2 A (μ θ) * nullVar (dsumF f) := by
  exact dsum_window_chi2 μ hA hf θ

/-- The incoherent sum is at most the coherent window chi-square of the union: `dsum_chi2_le_union`. -/
theorem dsum_main_le_union {A : κ → Finset ι} (hA : DsumDisj A) (y : ι → ℝ) :
    dsumChi2 A y ≤ ∏ i ∈ univ.biUnion A, (1 + y i ^ 2) - 1 := by
  exact dsum_chi2_le_union hA y

/-- Thm E per segment: `dsum_thmE`. -/
theorem dsum_main_thmE (μ : Θ → ι → ℝ) {A : κ → Finset ι} (hA : DsumDisj A) {f : κ → (ι → Bool) → ℝ}
    (hf : ∀ q, DepOn (A q) (f q)) {r : κ → ℕ} {e : ∀ q, Fin (r q) → ι → ℝ} (he : ∀ q, RspOrtho (e q))
    (hfe : ∀ q, RspFormPiece (e q) (f q)) (θ : Θ) :
    shift μ (dsumF f) θ ^ 2 ≤ (∑ q, (Real.exp (rspFormSq (e q) (μ θ)) - 1)) * nullVar (dsumF f) := by
  exact dsum_thmE μ hA hf he hfe θ

/-- Chirp, segments of at most `L` sample times: `dsum_chirp_spread_times`. -/
theorem dsum_main_chirp_times (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {A : κ → Finset (CIdx m)} (hA : DsumDisj A)
    {S : κ → Finset (Fin (m ^ 3))} (hAS : ∀ q, ∀ i ∈ A q, i.1 ∈ S q) {L : ℕ} (hL : ∀ q, (S q).card ≤ L)
    {f : κ → (CIdx m → Bool) → ℝ} (hf : ∀ q, DepOn (A q) (f q)) (hσ : 0 < nullVar (dsumF f))
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) (dsumF f) c K) :
    c ^ 2 ≤ (Fintype.card κ : ℝ) * (Real.exp ((L : ℝ) * h ^ 2 / (m : ℝ) ^ 3) - 1) := by
  exact dsum_chirp_spread_times m hm h hA hAS hL hf hσ hc hsp

/-- Semi-coherent sensitivity law: a stack of `Q` short segments (at most `L` letters each) needs
`Q (e^(L h²/n) - 1) ≥ c²`: `dsum_chirp_spread_letters`. -/
theorem dsum_main_chirp_letters (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {A : κ → Finset (CIdx m)} (hA : DsumDisj A)
    {L : ℕ} (hL : ∀ q, (A q).card ≤ L)
    {f : κ → (CIdx m → Bool) → ℝ} (hf : ∀ q, DepOn (A q) (f q)) (hσ : 0 < nullVar (dsumF f))
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) (dsumF f) c K) :
    c ^ 2 ≤ (Fintype.card κ : ℝ) * (Real.exp ((L : ℝ) * h ^ 2 / (m : ℝ) ^ 3) - 1) := by
  exact dsum_chirp_spread_letters m hm h hA hL hf hσ hc hsp

end GwExponent.Algebra
