-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtBesselT
import GwExponent.Algebra.YtKernel

/-!
# Part Yt, package `YtKerL2`: `‖K‖₂² ≤ ‖Kc‖_F²` for the synthesised kernel

Source: THEOREM.md sect. 2 (the tensor square of a contraction is a contraction).

Statement. `ytKernel_l2`: `∫⁻ q, ‖K(q)‖ₑ² ≤ ofReal (∑ⱼₖ ‖Kc j k‖²)` for lattice times with injective `m`.

Plan (Bessel twice + Tonelli). Write `t j = ytTimes t₀ B m j`, `φⱼ = ytPhi B (t j)`.
1. `Measure.volume_eq_prod` and `lintegral_prod_symm'` (Tonelli; measurability from `ytKernel_continuous`
   `.measurable.eNorm.pow_const`): `∫⁻ q, F q = ∫⁻ u, ∫⁻ t, F (t, u)`.
2. For fixed `u`: `K(t, u) = ∑ⱼ cⱼ(u) φⱼ(t)` with `cⱼ(u) = ∑ₖ Kc j k * conj φₖ(u)` (`Finset.sum_mul`,
   `Finset.mul_sum`, ring under `Finset.sum_congr`); `yt_bessel_lintegral` gives the inner integral
   `≤ ofReal (∑ⱼ ‖cⱼ(u)‖²)`.
3. `lintegral_mono`, then `ENNReal.ofReal_sum_of_nonneg` and `lintegral_finset_sum` (measurability: continuous):
   `∑ⱼ ∫⁻ u, ofReal ‖cⱼ(u)‖²`. Since `‖cⱼ(u)‖ = ‖∑ₖ conj (Kc j k) * φₖ(u)‖` (`map_sum`, `map_mul`,
   `Complex.conj_conj`, `RCLike.norm_conj`), `ofReal ‖·‖² = ‖·‖ₑ²` and `yt_bessel_lintegral` again gives
   `≤ ofReal (∑ₖ ‖Kc j k‖²)` (`RCLike.norm_conj`).
4. `← ENNReal.ofReal_sum_of_nonneg`, `ytFrob` (unfold).
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

/-- The coefficient `cⱼ(u) = ∑ₖ Kc j k * conj φₖ(u)` of `K(·, u)` in the basis `φⱼ`. -/
private noncomputable def ytCoef {n : ℕ} (B : ℝ) (t : Fin n → ℝ) (Kc : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) (u : ℝ) : ℂ :=
  ∑ k, Kc j k * (starRingEnd ℂ) (ytPhi B (t k) u)

/-- For fixed `u`, `K(t, u) = ∑ⱼ cⱼ(u) φⱼ(t)`. -/
private lemma ytKernel_eq_coef {n : ℕ} (B : ℝ) (t : Fin n → ℝ) (Kc : Matrix (Fin n) (Fin n) ℂ)
    (q : ℝ × ℝ) :
    ytKernel B t Kc q = ∑ j, ytCoef B t Kc j q.2 * ytPhi B (t j) q.1 := by
  unfold ytKernel ytCoef
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

private lemma ytCoef_continuous {n : ℕ} {B : ℝ} (t : Fin n → ℝ) (Kc : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) : Continuous (ytCoef B t Kc j) := by
  unfold ytCoef
  refine continuous_finsetSum _ (fun k _ => continuous_const.mul ?_)
  exact Complex.continuous_conj.comp (ytPhi_continuous B (t k))

/-- The `u`-integral of the squared coefficient is bounded by the row norm of `Kc`. -/
private lemma ytCoef_lintegral {n : ℕ} {B : ℝ} (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ)
    (hm : Function.Injective m) (Kc : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ∫⁻ u, ‖ytCoef B (ytTimes t₀ B m) Kc j u‖ₑ ^ 2 ≤ ENNReal.ofReal (∑ k, ‖Kc j k‖ ^ 2) := by
  have h := yt_bessel_lintegral hB t₀ m hm (fun k => (starRingEnd ℂ) (Kc j k))
  have hc : ∀ u, ytCoef B (ytTimes t₀ B m) Kc j u =
      (starRingEnd ℂ) (∑ k, (starRingEnd ℂ) (Kc j k) * ytPhi B (ytTimes t₀ B m k) u) := by
    intro u
    unfold ytCoef
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, Complex.conj_conj, mul_comm]
  simp_rw [hc, eNorm_eq_nnNorm, RCLike.nnNorm_conj] at *
  simpa [RCLike.norm_conj] using h

theorem ytKernel_l2 {n : ℕ} {B : ℝ} (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ)
    (hm : Function.Injective m) (Kc : Matrix (Fin n) (Fin n) ℂ) :
    ∫⁻ q, ‖ytKernel B (ytTimes t₀ B m) Kc q‖ₑ ^ 2 ≤ ENNReal.ofReal (ytFrob Kc) := by
  set t := ytTimes t₀ B m with ht
  have hmeas : Measurable fun q : ℝ × ℝ => ‖ytKernel B t Kc q‖ₑ ^ 2 :=
    (ytKernel_continuous B t Kc).measurable.eNorm.pow_const 2
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hmeas]
  calc ∫⁻ u, ∫⁻ t', ‖ytKernel B t Kc (t', u)‖ₑ ^ 2
      ≤ ∫⁻ u, ENNReal.ofReal (∑ j, ‖ytCoef B t Kc j u‖ ^ 2) := by
        refine lintegral_mono (fun u => ?_)
        have := yt_bessel_lintegral hB t₀ m hm (fun j => ytCoef B t Kc j u)
        simpa [ytKernel_eq_coef, ht] using this
    _ = ∑ j, ∫⁻ u, ‖ytCoef B t Kc j u‖ₑ ^ 2 := by
        have : ∀ u, ENNReal.ofReal (∑ j, ‖ytCoef B t Kc j u‖ ^ 2) =
            ∑ j, ‖ytCoef B t Kc j u‖ₑ ^ 2 := by
          intro u
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        simp_rw [this]
        rw [lintegral_finsetSum]
        intro j _
        exact ((ytCoef_continuous t Kc j).measurable.eNorm.pow_const 2)
    _ ≤ ∑ j, ENNReal.ofReal (∑ k, ‖Kc j k‖ ^ 2) :=
        Finset.sum_le_sum (fun j _ => ytCoef_lintegral hB t₀ m hm Kc j)
    _ = ENNReal.ofReal (ytFrob Kc) := by
        unfold ytFrob
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]

end GwExponent.Algebra
