-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrChi2
import GwExponent.Algebra.XrBasic
import GwExponent.Algebra.XrResample

/-!
# The margin lemma (package `XrMargin`)

Source: G1CORNER.md sect. 2, Lemma M (Lean-ready piece 2), stated there for `X ~ N(0, I)` and `Y = XᵀAX`; here in the
eigenbasis (the matrix form is `xr_margin_matrix` in `XrMatrix`).

`xr_margin`: for every spectrum `a` (any signs, any number of terms), every coordinate `k` with `aₖ > 0`,
every `u ≥ 0` and every `η`, with `v = u/aₖ`:
`P₀(η - u ≤ Y) ≤ exp(v/2 + √v) · P₀(η ≤ Y)`.
(Best with `aₖ = a₊` the largest coefficient; the lemma holds for any positive one.)

Proof plan. `classical`. Write both probabilities with `xr_resample k` (sets measurable by `xrY_measurableSet`).
For fixed `z` put `R = xrY a (update z k 0)`; by `xrY_update` the `y`-sections are
`{y | (η - R) - u ≤ aₖ y²}` and `{y | η - R ≤ aₖ y²}` (`Set.ext`, `linarith`). Apply `xr_chi2_margin` (with `s = η - R`)
pointwise, `lintegral_mono`, `lintegral_const_mul'`/`lintegral_const_mul` (constant `ENNReal.ofReal _ ≠ ⊤`).
Back to reals: `xrP0` unfolds to `toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_ofReal`
(`Real.exp_pos`), `measure_ne_top`. Note `u/(2 aₖ) = v/2`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

/-- The null law is a probability measure (helper instance, as in `XrBasic`). -/
private instance gNull_isProbabilityMeasure' : IsProbabilityMeasure (gNull ι) := by
  unfold gNull
  infer_instance

/-- Pointwise margin bound on the `k`-th coordinate line: with `R` the statistic of `z` with `zₖ := 0`, the two
`y`-sections are the one-term sets `{s - u ≤ aₖ y²}`, `{s ≤ aₖ y²}` with `s = η - R`. -/
private lemma xr_margin_section [DecidableEq ι] (a : ι → ℝ) {k : ι} (hk : 0 < a k) {u : ℝ} (hu : 0 ≤ u)
    (η : ℝ) (z : ι → ℝ) :
    gaussianReal 0 1 {y | η - u ≤ xrY a (Function.update z k y)} ≤
      ENNReal.ofReal (Real.exp (u / (2 * a k) + Real.sqrt (u / a k))) *
        gaussianReal 0 1 {y | η ≤ xrY a (Function.update z k y)} := by
  have h1 : {y : ℝ | η - u ≤ xrY a (Function.update z k y)} =
      {y : ℝ | (η - xrY a (Function.update z k 0)) - u ≤ a k * y ^ 2} := by
    ext y
    have hy := xrY_update a z k y
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have h2 : {y : ℝ | η ≤ xrY a (Function.update z k y)} =
      {y : ℝ | (η - xrY a (Function.update z k 0)) ≤ a k * y ^ 2} := by
    ext y
    have hy := xrY_update a z k y
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [h1, h2]
  exact xr_chi2_margin hk hu _

theorem xr_margin (a : ι → ℝ) {k : ι} (hk : 0 < a k) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) :
    xrP0 a (η - u) ≤ Real.exp (u / (2 * a k) + Real.sqrt (u / a k)) * xrP0 a η := by
  classical
  have hE : MeasurableSet {z : ι → ℝ | η - u ≤ xrY a z} := xrY_measurableSet a _
  have hF : MeasurableSet {z : ι → ℝ | η ≤ xrY a z} := xrY_measurableSet a _
  have hmass : gNull ι {z : ι → ℝ | η - u ≤ xrY a z} ≤
      ENNReal.ofReal (Real.exp (u / (2 * a k) + Real.sqrt (u / a k))) *
        gNull ι {z : ι → ℝ | η ≤ xrY a z} := by
    calc gNull ι {z : ι → ℝ | η - u ≤ xrY a z}
        = ∫⁻ z, gaussianReal 0 1 {y | Function.update z k y ∈ {z : ι → ℝ | η - u ≤ xrY a z}}
            ∂(gNull ι) := xr_resample k hE
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (u / (2 * a k) + Real.sqrt (u / a k))) *
            gaussianReal 0 1 {y | Function.update z k y ∈ {z : ι → ℝ | η ≤ xrY a z}} ∂(gNull ι) :=
          lintegral_mono fun z => xr_margin_section a hk hu η z
      _ = ENNReal.ofReal (Real.exp (u / (2 * a k) + Real.sqrt (u / a k))) *
            ∫⁻ z, gaussianReal 0 1 {y | Function.update z k y ∈ {z : ι → ℝ | η ≤ xrY a z}}
              ∂(gNull ι) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.exp (u / (2 * a k) + Real.sqrt (u / a k))) *
            gNull ι {z : ι → ℝ | η ≤ xrY a z} := by
          rw [xr_resample k hF]
  unfold xrP0 gProb
  calc (gNull ι {z : ι → ℝ | η - u ≤ xrY a z}).toReal
      ≤ (ENNReal.ofReal (Real.exp (u / (2 * a k) + Real.sqrt (u / a k))) *
          gNull ι {z : ι → ℝ | η ≤ xrY a z}).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hmass
    _ = Real.exp (u / (2 * a k) + Real.sqrt (u / a k)) *
          (gNull ι {z : ι → ℝ | η ≤ xrY a z}).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end GwExponent.Algebra
