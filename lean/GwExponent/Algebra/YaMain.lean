-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs
import GwExponent.Algebra.YaL2
import GwExponent.Algebra.YaProd
import GwExponent.Algebra.YaHolder
import GwExponent.Algebra.YaTrivial
import GwExponent.Algebra.YaPieces

/-!
# Part Ya: generic toolkit for extension operators (interface, frozen by the Ye architect)

Source: `EXTENSION.md` sect. A, first paragraph ("elementary convolution test": fibre
Cauchy-Schwarz + Plancherel), and the norm manipulations used in sect. B2 and C. Brief: the design notes.
The sub-part designer must NOT change the statements below; they are used by Yc, Yh and Yg.
Sub-part design (Ya designer, 2026-12-23): each theorem is a one-line application of a package theorem
(`YaL2`, `YaProd`, `YaHolder`, `YaTrivial`, `YaPieces`).

* `ya_L2_of_density`: if `F_*(ν) ≤ C · Lebesgue` (stated for nonnegative test functions), then
  `∫_{ℝ³} |E_F f|² ≤ C ∫ |f|²`. Plan: the duality proof of `Footprint/OneSided.lean` (`halfResponse_sixth`) with the
  six-fold map replaced by `F`: for `φ ∈ L¹ ∩ L²(ℝ³)`, `∫ E_F f · φ̄ = ∫ f(x) conj(φ̂(F x)) dν` (Fubini),
  Cauchy-Schwarz and `hdens` with `|φ̂|²`, Plancherel (`OneSided.plancherel_kernel`), then `φ = E_F f · 1_{ball 0 R}`
  and monotone convergence.
* `ya_ext_mul`, `ya_ext_conj`: `E_F f · E_{F'} f' = E_{F ⊕ F'} (f ⊗ f')` (Fubini, `integral_prod_mul`) and
  `conj (E_F f) = E_{-F} (conj f)` (`integral_conj`). With `ya_L2_of_density` they give the `L⁴` and `L⁶` tests.
* `ya_holder_two_four`: `‖G‖_q^q ≤ ‖G‖₂^{(1-θ)q} ‖G‖₄^{θq}` for `1/q = (1-θ)/2 + θ/4` (Hölder,
  `ENNReal.lintegral_mul_le_Lp_mul_Lq`; the endpoint cases `θ = 0, 1` separately).
* `ya_box_trivial`: `|E_F f| ≤ ‖f‖₁ ≤ ν(S)^{1/2} ‖f‖₂` on the support `S` of `f`, integrated over `yeBox L`
  (volume `(2L)³`). This discards pieces of small input volume (sect. B2, last paragraph; sect. C).
* `ya_sum_pieces`: Minkowski (`eLpNorm_sum_le`) and Cauchy-Schwarz over a finite decomposition:
  `‖∑_c G_c‖_q^q ≤ K N^{q/2} E^{q/2}` if `‖G_c‖_q^q ≤ K e_c^{q/2}` and `∑ e_c ≤ E`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The `L²` density test: a density bound for `F_*(ν)` bounds `E_F` from `L²(ν)` to `L²(ℝ³)`. -/
theorem ya_L2_of_density {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (F : X → ℝ × ℝ × ℝ) (hF : Measurable F) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hdens : ∀ φ : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable φ → ∫⁻ x, φ (F x) ∂ν ≤ C * ∫⁻ y, φ y)
    (f : X → ℂ) (hf1 : Integrable f ν) (hf2 : MemLp f 2 ν) :
    ∫⁻ lam, ‖yeExtG ν F f lam‖ₑ ^ 2 ≤ C * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  exact yaL2_of_density ν F hF C hdens f hf1

/-- Products of extensions are extensions of the summed map on the product space. -/
theorem ya_ext_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X) (ν' : Measure Y)
    [SigmaFinite ν] [SigmaFinite ν'] (F : X → ℝ × ℝ × ℝ) (F' : Y → ℝ × ℝ × ℝ) (hF : Measurable F)
    (hF' : Measurable F') (f : X → ℂ) (f' : Y → ℂ) (hf : Integrable f ν) (hf' : Integrable f' ν')
    (lam : ℝ × ℝ × ℝ) :
    yeExtG ν F f lam * yeExtG ν' F' f' lam =
      yeExtG (ν.prod ν') (fun p => F p.1 + F' p.2) (fun p => f p.1 * f' p.2) lam := by
  exact yaProd_ext_mul ν ν' F F' f f' lam

/-- Conjugation reverses the map. -/
theorem ya_ext_conj {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ) (f : X → ℂ)
    (lam : ℝ × ℝ × ℝ) :
    starRingEnd ℂ (yeExtG ν F f lam) = yeExtG ν (fun x => -F x) (fun x => starRingEnd ℂ (f x)) lam := by
  exact yaProd_ext_conj ν F f lam

/-- Hölder between `L²` and `L⁴`. -/
theorem ya_holder_two_four {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (G : Z → ℂ)
    (hG : AEMeasurable G ρ) (q θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hq : 1 / q = (1 - θ) / 2 + θ / 4) :
    ∫⁻ z, ‖G z‖ₑ ^ q ∂ρ ≤
      (∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂ρ) ^ ((1 - θ) * q / 2) * (∫⁻ z, ‖G z‖ₑ ^ (4 : ℝ) ∂ρ) ^ (θ * q / 4) := by
  exact yaHolder_two_four ρ G hG q θ hθ0 hθ1 hq

/-- The trivial bound on a bounded source box for a kernel supported on `S`. -/
theorem ya_box_trivial {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ)
    (hF : Measurable F) (f : X → ℂ) (S : Set X) (hS : MeasurableSet S) (hfS : ∀ x, x ∉ S → f x = 0)
    (hf2 : MemLp f 2 ν) (L q : ℝ) (hL : 0 ≤ L) (hq : 0 < q) :
    ∫⁻ lam in yeBox L, ‖yeExtG ν F f lam‖ₑ ^ q ≤
      ENNReal.ofReal ((2 * L) ^ 3) * (ν S * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (q / 2) := by
  exact yaTriv_box_trivial ν F hF f S hS hfS hf2 L q hL hq

/-- Minkowski and Cauchy-Schwarz over a finite decomposition into pieces. -/
theorem ya_sum_pieces {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) {ι : Type*} (s : Finset ι)
    (G : ι → Z → ℂ) (hG : ∀ c, AEMeasurable (G c) ρ) (q : ℝ) (hq : 1 ≤ q) (K : ℝ≥0∞) (e : ι → ℝ≥0∞)
    (hpiece : ∀ c ∈ s, ∫⁻ z, ‖G c z‖ₑ ^ q ∂ρ ≤ K * e c ^ (q / 2)) (E : ℝ≥0∞)
    (hE : ∑ c ∈ s, e c ≤ E) :
    ∫⁻ z, ‖∑ c ∈ s, G c z‖ₑ ^ q ∂ρ ≤ K * (s.card : ℝ≥0∞) ^ (q / 2) * E ^ (q / 2) := by
  exact yaPieces_sum_pieces ρ s G hG q hq K e hpiece E hE

end GwExponent.Algebra
