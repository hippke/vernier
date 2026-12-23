-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Bonami-Beckner level inequality on the sign cube: shared definitions (part BB)

Source: `ROUTING.md`, "Individual test estimate": for `0 ≤ f ≤ 1`,
`(∑_{|S|=j} f̂(S)²)^{1/2} ≤ L^{j/2} ‖f‖_{1+1/L} ≤ e^K L^{j/2} (p + n^{-K})` (Bonami-Beckner at noise `L^{-1/2}`).
Target: the predicate `LevelBound` of `PipeFootInst`.

Route (chosen for Lean). With `r = ρ² ∈ (0,1]` and `p = 1 + r`:
* the `r`-correlated bilinear form `corrForm r f g = ∑_{x,y} corrK r x y f(x) g(y)`, with the product kernel
  `corrK r x y = ∏ᵢ (1 + r sgn xᵢ sgn yᵢ)/4` (the law of an `r`-correlated pair of uniform points), equals
  `∑_S r^{|S|} f̂(S) ĝ(S)` (`BBFourier`);
* **two-function hypercontractivity** `corrForm r f g ≤ ‖f‖_{1+r} ‖g‖_{1+r}` for `f, g ≥ 0` (`BBTensor`). It
  tensorises by plain Fubini (no Minkowski inequality): condition on the last coordinate, apply the induction
  hypothesis to the slices, then the one-bit two-function inequality to the slice norms (`BBOneBit`), whose
  `p`-th powers average to `‖f‖_p^p` exactly;
* the one-bit two-function inequality follows from Cauchy-Schwarz in `ℝ²` and the one-bit, one-function
  inequality `(a² + r b²)^{1/2} ≤ ‖(a+b, a-b)‖_{1+r}` (`BBTwoPoint`, Bonami's two-point inequality), which
  reduces to the scalar inequality `1 + (1+r) r x²/2 ≤ ((1+x)^{1+r} + (1-x)^{1+r})/2` on `[0,1]`
  (`BBCalcEven`, `BBCalcOdd`: two monotonicity arguments) and Bernoulli's inequality;
* the level inequality `r^j ‖f_j‖² ≤ corrForm r f f ≤ ‖f‖²_{1+r}` (`BBLevel`); for `0 ≤ f ≤ 1`,
  `‖f‖_{1+r} ≤ (E₀ f)^{1/(1+r)} ≤ τ^{-r/(1+r)} (E₀ f + τ)` (`BBRelNorm`); with `r = 1/L` this is `LevelBound`
  with `A_j = L^{j/2} τ^{-1/(L+1)}` (`BBMain.levelBound_holds`).

Definitions (all fully defined; `p`-norms use the real power `Real.rpow` and are only used for `f ≥ 0`):
* `cubeNorm p f = (E₀ f^p)^{1/p}` (uniform law `nullLaw`);
* `bitK r a b = (1 + r sgn a sgn b)/4`, `corrK r x y = ∏ᵢ bitK r (xᵢ) (yᵢ)`, `corrForm r f g`;
* `bitNorm p F = ((F true^p + F false^p)/2)^{1/p}` (one-bit `p`-norm);
* `hcEps Klow L τ s = ∑_{1≤j<s} √(K_j/j!) L^{j/2} τ^{-1/(L+1)}`: the relative footprint error (closed formula).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section BB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖f‖_p = (E₀ f^p)^{1/p}` under the uniform law (real power; used for `f ≥ 0`). -/
noncomputable def cubeNorm (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  (expect nullLaw (fun x => f x ^ p)) ^ p⁻¹

/-- One-coordinate `r`-correlated kernel `(1 + r sgn a sgn b)/4` (a probability on `Bool × Bool` for `|r| ≤ 1`). -/
noncomputable def bitK (r : ℝ) (a b : Bool) : ℝ := (1 + r * sgn a * sgn b) / 4

/-- Product kernel of an `r`-correlated pair of uniform points of the cube. -/
noncomputable def corrK (r : ℝ) (x y : ι → Bool) : ℝ := ∏ i, bitK r (x i) (y i)

/-- `E[f(x) g(y)]` for an `r`-correlated pair `(x, y)`. -/
noncomputable def corrForm (r : ℝ) (f g : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, ∑ y, corrK r x y * f x * g y

end BB

/-- One-bit `p`-norm `((F true^p + F false^p)/2)^{1/p}`. -/
noncomputable def bitNorm (p : ℝ) (F : Bool → ℝ) : ℝ := ((F true ^ p + F false ^ p) / 2) ^ p⁻¹

/-- Relative footprint error of an ordered-lift test with the hypercontractive level bound
(`BBPipeFoot`): `ε = ∑_{1 ≤ j < s} √(K_j / j!) · L^{j/2} τ^{-1/(L+1)}`, `K_j` the low-order frame constants. -/
noncomputable def hcEps (Klow : ℕ → ℝ) (L τ : ℝ) (s : ℕ) : ℝ :=
  ∑ j ∈ Ico 1 s, Real.sqrt (Klow j / (j.factorial : ℝ)) * (L ^ ((j : ℝ) / 2) * τ ^ (-(L + 1)⁻¹))

end GwExponent.Algebra
