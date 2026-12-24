-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcHeat
import GwPaper.CcPairCS
import GwPaper.CcLaws
import GwPaper.CcLagBasic

/-!
# CcPairEigen: `E[F(x) L_n(x')] = |g|^{2n} ∫ F L_n w` for the canonical pair (package)

Statement `cc_canon_eigen`: for `|g| ≤ 1`, `F` measurable with `∫ F² w < ∞` and every `n`,
`∫ F(|p.1|²/2) L_n(|p.2|²/2) d(ccPair g) = |g|^{2n} ccCoef F n`.
(Mehler relation in integrated form; no completeness needed.)

## Proof plan
1. Integrability on `ccPair g`: CcPairCS `cc_pair_integrable` with marginals CcLaws `cc_pair_map_fst`,
   `cc_pair_map_snd hg` and `G = lagL n` (`∫ L_n² w < ∞`, CcLagBasic `cc_integrableOn_lag_sq_w`; measurable as continuous).
2. `ccPair g = (eta4.prod eta4).map (ccCanon g)`: `integral_map` (CcCanon `cc_canon_measurable`) and
   `integrable_map_measure` turn both the integral and the integrability into statements on `eta4.prod eta4`, with
   integrand `F(|z|²/2) L_n(|Rcov(g)ᵀ z + s w|²/2)`, `s = √(1-|g|²)`.
3. Fubini `integral_prod` (`eta4` probability, `cc_eta4_isProb`): `∫_z F(|z|²/2) (∫_w L_n(|Rᵀ z + s w|²/2) dη) dη`
   (`integral_mul_left` inside).
4. Inner integral: CcHeat `cc_heat` with `v = Rcov(g)ᵀ z`, `r = ‖g‖`, `s = √(1-‖g‖²)`:
   `hrs`: `‖g‖² + (√(1-‖g‖²))² = 1` (`Real.sq_sqrt`, `0 ≤ 1 - ‖g‖²` from `hg`); `hv`: CcRcov `cc_twoF_rcovT`.
   Result `‖g‖^{2n} L_n(|z|²/2)`.
5. Outer integral: `integral_mul_left` and CcRadial `cc_integral_twoF` with `Φ y = F (y/2) * lagL n (y/2)`
   (measurable), giving `∫_{Ioi 0} F(x) L_n(x) x e^{-x} = ccCoef F n` (`2 * x / 2 = x`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_canon_eigen (g : ℂ) (hg : ‖g‖ ≤ 1) {F : ℝ → ℝ} (hF : Measurable F)
    (hF2 : IntegrableOn (fun x => F x ^ 2 * x * Real.exp (-x)) (Ioi 0)) (n : ℕ) :
    ∫ p, F (twoF p.1 / 2) * lagL n (twoF p.2 / 2) ∂(ccPair g) = ‖g‖ ^ (2 * n) * ccCoef F n := by
  have hP := cc_eta4_isProb
  have hPr := cc_pair_isProb g
  have htw : Measurable (fun z : V4 => twoF z) := by unfold twoF; fun_prop
  have hLm : Measurable (lagL n) := (cc_continuous_lagL n).measurable
  have hI : Measurable (fun p : V4 × V4 => F (twoF p.1 / 2) * lagL n (twoF p.2 / 2)) :=
    (hF.comp ((htw.comp measurable_fst).div_const 2)).mul
      (hLm.comp ((htw.comp measurable_snd).div_const 2))
  have hint : Integrable (fun p : V4 × V4 => F (twoF p.1 / 2) * lagL n (twoF p.2 / 2)) (ccPair g) :=
    cc_pair_integrable (cc_pair_map_fst g) (cc_pair_map_snd g hg) hF hLm hF2
      (cc_integrableOn_lag_sq_w n)
  have hs : Real.sqrt (1 - ‖g‖ ^ 2) ^ 2 = 1 - ‖g‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg g])
  have hrs : ‖g‖ ^ 2 + Real.sqrt (1 - ‖g‖ ^ 2) ^ 2 = 1 := by rw [hs]; ring
  unfold ccPair
  rw [integral_map (cc_canon_measurable g).aemeasurable hI.aestronglyMeasurable]
  rw [integral_prod]
  · have hinner : ∀ z : V4,
        ∫ w, F (twoF (ccCanon g (z, w)).1 / 2) * lagL n (twoF (ccCanon g (z, w)).2 / 2) ∂eta4
          = ‖g‖ ^ (2 * n) * (F (twoF z / 2) * lagL n (twoF z / 2)) := by
      intro z
      simp only [ccCanon]
      rw [integral_const_mul,
        cc_heat (v := (Rcov g).transpose.mulVec z) (z := z) hrs (cc_twoF_rcovT g z) n]
      ring
    simp only [hinner]
    rw [integral_const_mul]
    congr 1
    rw [cc_integral_twoF (Φ := fun y => F (y / 2) * lagL n (y / 2))
      ((hF.comp (measurable_id.div_const 2)).mul (hLm.comp (measurable_id.div_const 2)))]
    unfold ccCoef
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  · have h2 := (integrable_map_measure hI.aestronglyMeasurable
      (cc_canon_measurable g).aemeasurable).1 hint
    exact h2

end GwPaper.Cr
