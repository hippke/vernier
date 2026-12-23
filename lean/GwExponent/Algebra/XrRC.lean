-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrTiltMeas
import GwExponent.Algebra.XrPZ
import GwExponent.Algebra.XrScalarB

/-!
# Reverse Chernoff bound, elementary form (package `XrRC`)

Source: G1RC.md sect. 2 (Lemma RC) and G1CLASS_S.md sect. 2 (extended Lemma RC). The notes use the Berry-Esseen theorem
with Shevtsova's constant (not in Mathlib) to get a loss POLYNOMIAL in `tσ_t`. Here: a self-contained proof with an
EXPONENTIAL loss `e^{40 tσ_t}`, using only closed-form exponential moments (no fourth moments, no Berry-Esseen); valid for
every spectrum (any signs, sizes and number of terms) and every tilt `t ≥ 0` with `2taᵢ < 1`. See
the design report sect. 3 for the consequence (alarm factor `e^{O(√L)}` instead of `O(L)`) and the optional
local-CLT upgrade that would restore the polynomial loss through `xr_rc_window`.

* `xr_rc_window` (interface): for `t ≥ 0`, `2taᵢ < 1`, `h ≥ 0`:
  `exp(-I(t) - t h) · P_t(Λ'(t) ≤ Y ≤ Λ'(t) + h) ≤ P₀(Λ'(t) ≤ Y)`.
* `xr_reverse_chernoff`: if some `aᵢ ≠ 0`, `t ≥ 0`, `2taᵢ < 1`:
  `exp(-I(t) - 40 t σ_t)/9216 ≤ P₀(Λ'(t) ≤ Y)`, `σ_t = √(xrSig2 a t)`.
  (At `t = 0`: `P₀(0 ≤ Y) ≥ 1/9216`, the analogue of Fact PZ.)

Proof plan.
* `xr_rc_window`: `xrTilt_window_le` with `η = Λ'(t)`; `t(η + h) - Λ(t) = I(t) + t h` (`xrRate`); rearrange with
  `Real.exp_neg`/`Real.exp_add` (`mul_le_iff_le_one_left`-style, `Real.exp_pos`).
* `xr_reverse_chernoff`: `σ := √(xrSig2 a t) > 0` (`xrSig2 > 0` since some `aᵢ ≠ 0`: `Finset.sum_pos'`,
  `div_ne_zero`, `1 - 2taᵢ > 0`). `bᵢ = aᵢ/(1 - 2taᵢ)`, `2 bᵢ² ≤ σ²` (`Finset.single_le_sum`), so `|bᵢ| ≤ σ/√2`
  and `|bᵢ|/σ ≤ 1/√2 < 3/4`. `λ := 1/(4σ)`. Then `2(t + λ)aᵢ < 1` and `2(t + 2λ)aᵢ < 1`
  (`1 - 2(t+μ)aᵢ = (1 - 2taᵢ)(1 - 2μbᵢ)`, `2μ|bᵢ| ≤ 1/√2 < 1` for `μ ∈ {λ, 2λ}`).
  `Q := xrTilt a t` (`xrTilt_isProb`), `W := Y - Λ'(t)` (measurable: `xrY_continuous`).
  `E_Q e^{λW} = exp(∑ xrB(2λbᵢ))` and `E_Q e^{2λW} = exp(∑ xrB(4λbᵢ))` (`xrTilt_mgf` with `c = Λ'(t)`, `xr_cgf_shift`).
  `2λbᵢ = bᵢ/(2σ) ∈ [-1/2, 3/4]`: `xrB_ge_sq` gives `∑ xrB(2λbᵢ) ≥ ∑ bᵢ²/(24σ²) = 1/48` and `xrB_le_sq` gives
  `≤ ∑ bᵢ²/(4σ²) = 1/8`; `4λbᵢ = bᵢ/σ ≤ 3/4`: `∑ xrB(4λbᵢ) ≤ ∑ bᵢ²/σ² = 1/2`.
  `xr_window_mgf` with `h = 40σ`: `(e^{1/48} - 1)²/e^{1/2} - e^{-10} e^{1/8} ≥ (1/48)²/2 - 2/18432 = 1/9216`
  (`Real.add_one_le_exp`, `xr_exp_half_le_two`, `xr_exp_eighth_le_two`, `xr_exp_ten_ge`; monotonicity of the left side
  in the three exponential moments: numerator increasing in `E e^{λW} ≥ 1`, denominator decreasing).
  The window `{0 ≤ W ≤ h}` equals `{Λ'(t) ≤ Y ≤ Λ'(t) + h}`. Conclude with `xr_rc_window` (`t h = 40 t σ`).
-/

open MeasureTheory

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

theorem xr_rc_window (a : ι → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ i, 2 * t * a i < 1) {h : ℝ}
    (hh : 0 ≤ h) :
    Real.exp (-xrRate a t - t * h) *
        (xrTilt a t {z | xrCgfD a t ≤ xrY a z ∧ xrY a z ≤ xrCgfD a t + h}).toReal ≤
      xrP0 a (xrCgfD a t) := by
  have hw := xrTilt_window_le a ht0 ht (xrCgfD a t) h
  have hP := xrP0_nonneg a (xrCgfD a t)
  have hexp : Real.exp (-xrRate a t - t * h) * Real.exp (t * (xrCgfD a t + h) - xrCgf a t) = 1 := by
    rw [← Real.exp_add]
    have : -xrRate a t - t * h + (t * (xrCgfD a t + h) - xrCgf a t) = 0 := by
      unfold xrRate; ring
    rw [this, Real.exp_zero]
  calc Real.exp (-xrRate a t - t * h) *
        (xrTilt a t {z | xrCgfD a t ≤ xrY a z ∧ xrY a z ≤ xrCgfD a t + h}).toReal
      ≤ Real.exp (-xrRate a t - t * h) *
        (Real.exp (t * (xrCgfD a t + h) - xrCgf a t) * xrP0 a (xrCgfD a t)) :=
        mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
    _ = xrP0 a (xrCgfD a t) := by rw [← mul_assoc, hexp, one_mul]

/-- The numerical inequality at the end of the reverse-Chernoff argument. -/
private lemma rc_numeric {E1 E2 : ℝ} (h1 : Real.exp (1 / 48) ≤ E1) (h1' : E1 ≤ Real.exp (1 / 8))
    (h2 : E2 ≤ Real.exp (1 / 2)) (h2pos : 0 < E2) :
    1 / 9216 ≤ (E1 - 1) ^ 2 / E2 - Real.exp (-10) * E1 := by
  have e48 : 1 + 1 / 48 ≤ E1 := le_trans (by linarith [Real.add_one_le_exp (1 / 48 : ℝ)]) h1
  have hE2 : E2 ≤ 2 := h2.trans xr_exp_half_le_two
  have hE1 : E1 ≤ 2 := h1'.trans xr_exp_eighth_le_two
  have hsq : 1 / 2304 ≤ (E1 - 1) ^ 2 := by nlinarith
  have hA : 1 / 4608 ≤ (E1 - 1) ^ 2 / E2 := by
    rw [le_div_iff₀ h2pos]; nlinarith
  have hexp : Real.exp (-10) ≤ 1 / 18432 := by
    rw [Real.exp_neg]
    have := xr_exp_ten_ge
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) this
  have hB : Real.exp (-10) * E1 ≤ 1 / 9216 := by
    have : 0 ≤ Real.exp (-10) := (Real.exp_pos _).le
    nlinarith
  linarith

/-- Termwise bounds: with `r = b/σ`, `r² ≤ 1/2`. -/
private lemma rc_abs_le {b σ : ℝ} (hσ : 0 < σ) (h : 2 * b ^ 2 ≤ σ ^ 2) : |b / σ| ≤ 3 / 4 := by
  rw [abs_le]
  have h2 : (b / σ) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]; linarith
  constructor <;> nlinarith [sq_nonneg (b / σ + 3 / 4), sq_nonneg (b / σ - 3 / 4)]

theorem xr_reverse_chernoff (a : ι → ℝ) (ha : ∃ i, a i ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, 2 * t * a i < 1) :
    Real.exp (-xrRate a t - 40 * t * Real.sqrt (xrSig2 a t)) / 9216 ≤ xrP0 a (xrCgfD a t) := by
  classical
  set b : ι → ℝ := fun i => a i / (1 - 2 * t * a i) with hb
  have hc : ∀ i, 0 < 1 - 2 * t * a i := fun i => by linarith [ht i]
  have hS : xrSig2 a t = ∑ i, 2 * b i ^ 2 := rfl
  obtain ⟨i0, hi0⟩ := ha
  have hS0 : 0 < xrSig2 a t := by
    rw [hS]
    refine Finset.sum_pos' (fun i _ => by positivity) ⟨i0, Finset.mem_univ _, ?_⟩
    have : b i0 ≠ 0 := div_ne_zero hi0 (hc i0).ne'
    positivity
  set σ := Real.sqrt (xrSig2 a t) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.mpr hS0
  have hσ2 : σ ^ 2 = xrSig2 a t := Real.sq_sqrt hS0.le
  have hbσ : ∀ i, 2 * b i ^ 2 ≤ σ ^ 2 := fun i => by
    rw [hσ2, hS]
    exact Finset.single_le_sum (f := fun i => 2 * b i ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  have hr : ∀ i, |b i / σ| ≤ 3 / 4 := fun i => rc_abs_le hσ (hbσ i)
  have hsumr : ∑ i, (b i / σ) ^ 2 = 1 / 2 := by
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    rw [div_eq_iff (by positivity)]
    have : ∑ i, b i ^ 2 = σ ^ 2 / 2 := by
      have h2 : ∑ i, 2 * b i ^ 2 = σ ^ 2 := by rw [hσ2, hS]
      rw [← Finset.mul_sum] at h2; linarith
    rw [this]; ring
  set lam : ℝ := 1 / (4 * σ) with hlam
  have hlam0 : 0 < lam := by positivity
  -- the key identity `1 - 2(t+μ)aᵢ = (1 - 2taᵢ)(1 - 2μbᵢ)`
  have hfac : ∀ (μ : ℝ) i, 1 - 2 * (t + μ) * a i = (1 - 2 * t * a i) * (1 - 2 * μ * b i) := by
    intro μ i
    have := (hc i).ne'
    simp only [hb]; field_simp; ring
  have h2lb : ∀ i, 2 * lam * b i = b i / σ / 2 := fun i => by
    rw [hlam]; field_simp; ring
  have h4lb : ∀ i, 2 * (2 * lam) * b i = b i / σ := fun i => by
    rw [hlam]; field_simp; ring
  have htl1 : ∀ i, 2 * (t + lam) * a i < 1 := fun i => by
    have h := hfac lam i
    have hq : 0 < 1 - 2 * lam * b i := by
      rw [h2lb]; have := (abs_le.mp (hr i)).2; have := (abs_le.mp (hr i)).1; linarith
    have := mul_pos (hc i) hq
    linarith
  have htl2 : ∀ i, 2 * (t + 2 * lam) * a i < 1 := fun i => by
    have h := hfac (2 * lam) i
    have hq : 0 < 1 - 2 * (2 * lam) * b i := by
      rw [h4lb]; have := (abs_le.mp (hr i)).2; linarith
    have := mul_pos (hc i) hq
    linarith
  have hQ : IsProbabilityMeasure (xrTilt a t) := xrTilt_isProb a ht
  set W : (ι → ℝ) → ℝ := fun z => xrY a z - xrCgfD a t with hW
  have hWm : Measurable W := ((xrY_continuous a).measurable).sub_const _
  have hi1 : Integrable (fun ω => Real.exp (lam * W ω)) (xrTilt a t) :=
    xrTilt_mgf_integrable a ht htl1 (xrCgfD a t)
  have hi2 : Integrable (fun ω => Real.exp (2 * lam * W ω)) (xrTilt a t) :=
    xrTilt_mgf_integrable a (lam := 2 * lam) ht htl2 (xrCgfD a t)
  have hE1 : ∫ ω, Real.exp (lam * W ω) ∂(xrTilt a t) = Real.exp (∑ i, xrB (b i / σ / 2)) := by
    have h := xrTilt_mgf a ht htl1 (xrCgfD a t)
    have hs := xr_cgf_shift a ht htl1
    have e : xrCgf a (t + lam) - xrCgf a t - lam * xrCgfD a t = ∑ i, xrB (b i / σ / 2) := by
      rw [hs]; exact Finset.sum_congr rfl fun i _ => by rw [← h2lb i]
    simp only [hW]
    rw [h, ← e]
  have hE2 : ∫ ω, Real.exp (2 * lam * W ω) ∂(xrTilt a t) = Real.exp (∑ i, xrB (b i / σ)) := by
    have h := xrTilt_mgf a (lam := 2 * lam) ht htl2 (xrCgfD a t)
    have hs := xr_cgf_shift a (lam := 2 * lam) ht htl2
    have e : xrCgf a (t + 2 * lam) - xrCgf a t - 2 * lam * xrCgfD a t = ∑ i, xrB (b i / σ) := by
      rw [hs]; exact Finset.sum_congr rfl fun i _ => by rw [← h4lb i]
    simp only [hW]
    rw [h, ← e]
  -- bounds on the exponents
  have hlow : 1 / 48 ≤ ∑ i, xrB (b i / σ / 2) := by
    calc (1 : ℝ) / 48 = ∑ i, (b i / σ) ^ 2 / 24 := by rw [← Finset.sum_div, hsumr]; norm_num
      _ ≤ ∑ i, xrB (b i / σ / 2) := Finset.sum_le_sum fun i _ => by
        have h := (abs_le.mp (hr i))
        have := xrB_ge_sq (u := b i / σ / 2) (by linarith) (by linarith)
        nlinarith
  have hup : ∑ i, xrB (b i / σ / 2) ≤ 1 / 8 := by
    calc ∑ i, xrB (b i / σ / 2) ≤ ∑ i, (b i / σ) ^ 2 / 4 := Finset.sum_le_sum fun i _ => by
          have h := (abs_le.mp (hr i))
          have := xrB_le_sq (u := b i / σ / 2) (by linarith)
          nlinarith
      _ = 1 / 8 := by rw [← Finset.sum_div, hsumr]; norm_num
  have hup2 : ∑ i, xrB (b i / σ) ≤ 1 / 2 := by
    calc ∑ i, xrB (b i / σ) ≤ ∑ i, (b i / σ) ^ 2 := Finset.sum_le_sum fun i _ =>
          xrB_le_sq (abs_le.mp (hr i)).2
      _ = 1 / 2 := hsumr
  have hnn2 : 0 ≤ ∑ i, xrB (b i / σ) :=
    Finset.sum_nonneg fun i _ => xrB_nonneg (by linarith [(abs_le.mp (hr i)).2])
  have hmgf := xr_window_mgf (xrTilt a t) W hWm hlam0.le hi1 hi2
    (by rw [hE1]; exact Real.one_le_exp (by linarith)) (40 * σ)
  rw [hE1, hE2] at hmgf
  have hlh : lam * (40 * σ) = 10 := by rw [hlam]; field_simp; norm_num
  rw [hlh] at hmgf
  have hnum := rc_numeric (E1 := Real.exp (∑ i, xrB (b i / σ / 2)))
    (E2 := Real.exp (∑ i, xrB (b i / σ)))
    (Real.exp_le_exp.mpr hlow) (Real.exp_le_exp.mpr hup) (Real.exp_le_exp.mpr hup2)
    (Real.exp_pos _)
  have hwin := xr_rc_window a ht0 ht (h := 40 * σ) (by positivity)
  have hset : {z | xrCgfD a t ≤ xrY a z ∧ xrY a z ≤ xrCgfD a t + 40 * σ} =
      {ω | 0 ≤ W ω ∧ W ω ≤ 40 * σ} := by
    ext z; simp only [hW, Set.mem_ofPred_eq]; constructor <;> rintro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  rw [hset] at hwin
  have hP : 1 / 9216 ≤ (xrTilt a t {ω | 0 ≤ W ω ∧ W ω ≤ 40 * σ}).toReal := hnum.trans hmgf
  have hpos := Real.exp_pos (-xrRate a t - t * (40 * σ))
  calc Real.exp (-xrRate a t - 40 * t * σ) / 9216
      = Real.exp (-xrRate a t - t * (40 * σ)) * (1 / 9216) := by ring_nf
    _ ≤ Real.exp (-xrRate a t - t * (40 * σ)) *
        (xrTilt a t {ω | 0 ≤ W ω ∧ W ω ≤ 40 * σ}).toReal := mul_le_mul_of_nonneg_left hP hpos.le
    _ ≤ _ := hwin

end GwExponent.Algebra
