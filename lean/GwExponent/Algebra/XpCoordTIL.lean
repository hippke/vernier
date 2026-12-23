-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpScalar
import GwExponent.Algebra.XpShift
import GwExponent.Algebra.XpSymm
import GwExponent.Algebra.XpMgf
import GwExponent.Algebra.XpHolder

/-!
# Part Xp: Lemma TIL with one-dimensional pieces on the coordinate space (package `XpCoordTIL`)

Source: `CROSSCORR.md` sect. 3 Lemma STIL (= `TREESHARED.md` Lemma TIL with `R_q = 1`), proof as in
`CROSSCORR.md` sect. 2 Step 2.

Statement: for measurable `G : (K → ℝ) → [0,1]` depending only on the squares `yₖ²`, `m : K → ℝ`, `lam > 1` with
`lam mₖ² < 1`:
  `∫ G(y + m) dN(0,I) ≤ (∫ G dN(0,I))^(1 - 1/lam) · exp(∑ₖ lam mₖ⁴ / (4 (1 - lam mₖ²)))`.
This is a statement about the TRUE probability `P_m(G)` (no Chernoff proxy).

Plan (each step one rewrite or one `integral_mono`):
1. `xp_integral_add_stdPi`: `∫ G(y+m) dN(0,I) = ∫ G dN(m,I)`.
2. `xp_integral_shiftPi` (`|G| ≤ 1` from `hG0`, `hG1`): `= ∫ G · xpLR m dN(0,I)`.
3. `xp_integral_LR_symm`: `= ∫ G · ∏ₖ e^{-mₖ²/2} cosh(mₖ yₖ)`.
4. `integral_mono` with `Real.cosh_le_exp_half_sq`: `e^{-m²/2} cosh(m y) ≤ exp((m²/2)(y² - 1))`
   (`Real.exp_add`, `ring_nf`; products of nonnegative factors: `Finset.prod_le_prod`), so with
   `Φ y := ∏ₖ exp((mₖ²/2)(yₖ² - 1))` the integral is `≤ ∫ G Φ`. Integrability of both sides: `G` bounded,
   `Φ` integrable by `xp_integrable_expSq` (with `cₖ = mₖ²/2 < 1/2` since `mₖ² < 1/lam < 1`), the left side by
   `xp_integrable_LR` (cosh form = average of `xpLR ∘ σ_b`, or bound it by `Φ`: `Integrable.mono`).
5. `xp_holder_bound` with this `Φ`: `≤ (∫ G)^(1-1/lam) (∫ Φ^lam)^(1/lam)`; `Φ^lam = ∏ₖ exp(lam (mₖ²/2)(yₖ² - 1))`
   (`Real.finset_prod_rpow`, `← Real.exp_mul`), integrable and with integral `∏ₖ exp(-(cₖ + ½ log(1 - 2cₖ)))`,
   `cₖ = lam mₖ²/2 < 1/2` (`xp_integrable_expSq`, `xp_integral_expSq`).
6. `(∏ₖ exp aₖ)^(1/lam) = exp((1/lam) ∑ aₖ)` (`← Real.exp_sum`, `Real.exp_mul`-rpow identity
   `Real.exp_mul`/`Real.rpow_def_of_pos`); with `xₖ = lam mₖ²`, `xp_gauss_exp_le` gives
   `aₖ = -(xₖ/2 + ½ log(1 - xₖ)) ≤ xₖ²/(4(1 - xₖ))` and `(1/lam) xₖ²/(4(1-xₖ)) = lam mₖ⁴/(4(1 - lam mₖ²))`
   (`field_simp`), i.e. the sum is `xpTilExp lam (fun k => m k ^ 2)` (`unfold xpTilExp`, `Finset.sum_le_sum`,
   `Real.exp_le_exp`). Multiply by `(∫ G)^(1-1/lam) ≥ 0` (`Real.rpow_nonneg`, `integral_nonneg`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- `N(0, I_K)` is a probability measure. -/
private instance xpStdPi_prob (K : Type*) [Fintype K] : IsProbabilityMeasure (xpStdPi K) := by
  unfold xpStdPi; infer_instance

/-- One-dimensional pointwise bound: `e^{-m²/2} cosh (m y) ≤ exp ((m²/2)(y² - 1))`. -/
private lemma xp_coord_cosh_le (m y : ℝ) :
    Real.exp (-(m ^ 2) / 2) * Real.cosh (m * y) ≤ Real.exp ((m ^ 2 / 2) * (y ^ 2 - 1)) := by
  have h := Real.cosh_le_exp_half_sq (m * y)
  calc Real.exp (-(m ^ 2) / 2) * Real.cosh (m * y)
      ≤ Real.exp (-(m ^ 2) / 2) * Real.exp ((m * y) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = Real.exp ((m ^ 2 / 2) * (y ^ 2 - 1)) := by
        rw [← Real.exp_add]; congr 1; ring

theorem xp_coord_til {K : Type*} [Fintype K] (G : (K → ℝ) → ℝ) (hG : Measurable G)
    (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1) (hsq : XpSqInv G) (m : K → ℝ) {lam : ℝ}
    (hlam : 1 < lam) (hm : ∀ k, lam * m k ^ 2 < 1) :
    ∫ y, G (y + m) ∂(xpStdPi K) ≤
      (∫ y, G y ∂(xpStdPi K)) ^ (1 - 1 / lam) * Real.exp (xpTilExp lam fun k => m k ^ 2) := by
  have hGb : ∀ y, |G y| ≤ 1 := fun y => by rw [abs_of_nonneg (hG0 y)]; exact hG1 y
  have hlam0 : 0 < lam := by linarith
  have hm1 : ∀ k, m k ^ 2 < 1 := fun k => by
    have := hm k; nlinarith [sq_nonneg (m k)]
  -- the dominating function
  set Φ : (K → ℝ) → ℝ := fun y => ∏ k, Real.exp ((m k ^ 2 / 2) * (y k ^ 2 - 1)) with hΦdef
  have hc1 : ∀ k, m k ^ 2 / 2 < 1 / 2 := fun k => by linarith [hm1 k]
  have hc2 : ∀ k, lam * m k ^ 2 / 2 < 1 / 2 := fun k => by linarith [hm k]
  have hΦi : Integrable Φ (xpStdPi K) := xp_integrable_expSq (fun k => m k ^ 2 / 2) hc1
  have hΦm : Measurable Φ := by
    refine Finset.measurable_prod _ fun k _ => ?_
    exact Real.measurable_exp.comp (((measurable_pi_apply k).pow_const 2).sub_const 1 |>.const_mul _)
  have hΦ0 : ∀ y, 0 ≤ Φ y := fun y => Finset.prod_nonneg fun k _ => (Real.exp_pos _).le
  have hGΦ : Integrable (fun y => G y * Φ y) (xpStdPi K) := by
    refine hΦi.bdd_mul (c := 1) hG.aestronglyMeasurable ?_ |>.congr ?_
    · exact Filter.Eventually.of_forall fun y => by simpa using hGb y
    · exact Filter.Eventually.of_forall fun y => by simp
  have hcosh_m : Measurable fun y : K → ℝ =>
      ∏ k, (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k)) := by
    refine Finset.measurable_prod _ fun k _ => ?_
    exact measurable_const.mul (Real.continuous_cosh.measurable.comp
      ((measurable_pi_apply k).const_mul _))
  have hcosh_le : ∀ y : K → ℝ,
      ∏ k, (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k)) ≤ Φ y := fun y =>
    Finset.prod_le_prod₀ (fun k _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
      (fun k _ => xp_coord_cosh_le (m k) (y k))
  have hcosh_nn : ∀ y : K → ℝ,
      0 ≤ ∏ k, (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k)) := fun y =>
    Finset.prod_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  have hint2 : Integrable
      (fun y => G y * ∏ k, (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k))) (xpStdPi K) := by
    refine hGΦ.mono' (hG.mul hcosh_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 y) (hcosh_nn y))]
    exact mul_le_mul_of_nonneg_left (hcosh_le y) (hG0 y)
  -- Steps 1-4
  have h1 : ∫ y, G (y + m) ∂(xpStdPi K) ≤ ∫ y, G y * Φ y ∂(xpStdPi K) := by
    rw [xp_integral_add_stdPi m G hG, xp_integral_shiftPi m G hG hGb,
      xp_integral_LR_symm m G hG hGb hsq]
    exact integral_mono hint2 hGΦ fun y => mul_le_mul_of_nonneg_left (hcosh_le y) (hG0 y)
  -- Φ^lam
  have hpow : ∀ y, Φ y ^ lam = ∏ k, Real.exp ((lam * m k ^ 2 / 2) * (y k ^ 2 - 1)) := by
    intro y
    simp only [hΦdef]
    rw [← Real.exp_sum, ← Real.exp_mul, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hΦli : Integrable (fun y => Φ y ^ lam) (xpStdPi K) := by
    simp_rw [hpow]
    exact xp_integrable_expSq (fun k => lam * m k ^ 2 / 2) hc2
  have hΦlint : ∫ y, Φ y ^ lam ∂(xpStdPi K) =
      ∏ k, Real.exp (-(lam * m k ^ 2 / 2 + (1 / 2) * Real.log (1 - 2 * (lam * m k ^ 2 / 2)))) := by
    simp_rw [hpow]
    exact xp_integral_expSq (fun k => lam * m k ^ 2 / 2) hc2
  have h2 := xp_holder_bound (xpStdPi K) G Φ hG hG0 hG1 hΦm hΦ0 hlam hΦli
  rw [hΦlint] at h2
  -- Step 6
  have hG_nn : 0 ≤ (∫ y, G y ∂(xpStdPi K)) ^ (1 - 1 / lam) :=
    Real.rpow_nonneg (integral_nonneg hG0) _
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ hG_nn))
  rw [← Real.exp_sum, ← Real.exp_mul, Real.exp_le_exp, xpTilExp, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hx0 : 0 ≤ lam * m k ^ 2 := by positivity
  have := xp_gauss_exp_le hx0 (hm k)
  have e1 : lam * m k ^ 2 / 2 + 1 / 2 * Real.log (1 - 2 * (lam * m k ^ 2 / 2)) =
      lam * m k ^ 2 / 2 + 1 / 2 * Real.log (1 - lam * m k ^ 2) := by ring_nf
  rw [e1]
  have hden : 0 < 1 - lam * m k ^ 2 := by linarith [hm k]
  calc -(lam * m k ^ 2 / 2 + 1 / 2 * Real.log (1 - lam * m k ^ 2)) * (1 / lam)
      ≤ ((lam * m k ^ 2) ^ 2 / (4 * (1 - lam * m k ^ 2))) * (1 / lam) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = lam * (m k ^ 2) ^ 2 / (4 * (1 - lam * m k ^ 2)) := by
        field_simp

end GwExponent.Algebra
