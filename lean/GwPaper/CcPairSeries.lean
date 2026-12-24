-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcPairEigen
import GwPaper.CcParseval

/-!
# CcPairSeries: `E h(|X|²) h(|Y|²) = Σ_m c_m |g|^{2m}` for the canonical pair (package)

Statement `cc_pair_series`: for `|g| ≤ 1` and `h` measurable with `∫ h(2x)² w < ∞`,
`HasSum (fun m => chaosCoef h m * |g|^{2m}) (∫ h(|p.1|²) h(|p.2|²) d(ccPair g))`.
(U5 Lemma I2: `Cov = Σ_{m ≥ 1} c_m |γ|^{2m}`; the `m = 0` term is `radMean h ^ 2`.)

## Proof plan
Write `H x = h(2x)`, `B(F, G) = ∫ F(|p.1|²/2) G(|p.2|²/2) d(ccPair g)`; `h(|p.i|²) = H(|p.i|²/2)` (`mul_div_cancel₀`).
1. Finite part: `B(H, ccProj H N) = Σ_{m ≤ N} ccCoef H m/(m+1) · B(H, L_m)` (`ccProj`, `Finset.mul_sum`,
   `integral_finsetSum` with integrability from CcPairCS `cc_pair_integrable`, `integral_const_mul`), and
   `B(H, L_m) = |g|^{2m} ccCoef H m` (CcPairEigen `cc_canon_eigen`). Hence
   `B(H, ccProj H N) = Σ_{m ∈ range (N+1)} chaosCoef h m |g|^{2m}` (CcLagBasic `cc_chaosCoef_eq`, `ring`).
2. Error: `B(H, H) - B(H, P_N H) = B(H, H - P_N H)` (`integral_sub`, `mul_sub`), and by CcPairCS `cc_pair_cs`
   (`G = H - ccProj H N`, measurable; `∫ G² w < ∞` from CcProj `cc_integrableOn_proj_err_sq`)
   `|B(H, H - P_N H)| ≤ √(∫ H² w) √(∫ (H - P_N H)² w) → 0` (CcParseval `cc_proj_error_tendsto`,
   `Real.continuous_sqrt`, `Real.sqrt_zero`, `squeeze_zero`).
3. So `Σ_{m < N+1} chaosCoef h m |g|^{2m} → B(H, H)`; shift (`Filter.tendsto_add_atTop_iff_nat 1`) to
   `Σ_{m < N}`; terms are `≥ 0` (CcLagBasic `cc_chaosCoef_nonneg`, `pow_nonneg (norm_nonneg g)`), so
   `hasSum_iff_tendsto_nat_of_nonneg` gives the `HasSum`. Marginals for CcPairCS: CcLaws `cc_pair_map_fst`,
   `cc_pair_map_snd hg`; probability: CcCanon `cc_pair_isProb`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_pair_series (g : ℂ) (hg : ‖g‖ ≤ 1) {h : ℝ → ℝ} (hh : Measurable h)
    (hsq : IntegrableOn (fun x => h (2 * x) ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    HasSum (fun m : ℕ => chaosCoef h m * ‖g‖ ^ (2 * m)) (∫ p, h (twoF p.1) * h (twoF p.2) ∂(ccPair g)) := by
  have hP := cc_pair_isProb g
  have h1 := cc_pair_map_fst g
  have h2 := cc_pair_map_snd g hg
  set H : ℝ → ℝ := fun x => h (2 * x) with hHdef
  have hH : Measurable H := hh.comp (measurable_const_mul 2)
  have hH2 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x)) (Ioi 0) := hsq
  have hL : ∀ m : ℕ, Measurable (lagL m) := fun m => (cc_continuous_lagL m).measurable
  have hPm : ∀ N : ℕ, Measurable (ccProj H N) := by
    intro N
    unfold ccProj
    exact Finset.measurable_sum _ (fun m _ => measurable_const.mul (hL m))
  -- integrability of H * L_m
  have hIL : ∀ m : ℕ, Integrable (fun p : V4 × V4 => H (twoF p.1 / 2) * lagL m (twoF p.2 / 2)) (ccPair g) :=
    fun m => cc_pair_integrable h1 h2 hH (hL m) hH2 (cc_integrableOn_lag_sq_w m)
  have hIP : ∀ N : ℕ, Integrable (fun p : V4 × V4 => H (twoF p.1 / 2) * ccProj H N (twoF p.2 / 2)) (ccPair g) := by
    intro N
    have : (fun p : V4 × V4 => H (twoF p.1 / 2) * ccProj H N (twoF p.2 / 2)) =
        fun p => ∑ m ∈ Finset.range (N + 1),
          ccCoef H m / ((m : ℝ) + 1) * (H (twoF p.1 / 2) * lagL m (twoF p.2 / 2)) := by
      funext p
      unfold ccProj
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    rw [this]
    exact integrable_finsetSum _ (fun m _ => (hIL m).const_mul _)
  have hIH : Integrable (fun p : V4 × V4 => H (twoF p.1 / 2) * H (twoF p.2 / 2)) (ccPair g) :=
    cc_pair_integrable h1 h2 hH hH hH2 hH2
  -- Step 1
  have step1 : ∀ N : ℕ, ∫ p, H (twoF p.1 / 2) * ccProj H N (twoF p.2 / 2) ∂(ccPair g) =
      ∑ m ∈ Finset.range (N + 1), chaosCoef h m * ‖g‖ ^ (2 * m) := by
    intro N
    have : (fun p : V4 × V4 => H (twoF p.1 / 2) * ccProj H N (twoF p.2 / 2)) =
        fun p => ∑ m ∈ Finset.range (N + 1),
          ccCoef H m / ((m : ℝ) + 1) * (H (twoF p.1 / 2) * lagL m (twoF p.2 / 2)) := by
      funext p
      unfold ccProj
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    rw [this, integral_finsetSum _ (fun m _ => (hIL m).const_mul _)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have e : chaosCoef h m = ccCoef H m ^ 2 / ((m : ℝ) + 1) := cc_chaosCoef_eq h m
    rw [integral_const_mul, cc_canon_eigen g hg hH hH2 m, e]
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  -- Step 2
  have step2 : ∀ N : ℕ, |(∫ p, H (twoF p.1 / 2) * H (twoF p.2 / 2) ∂(ccPair g)) -
      ∑ m ∈ Finset.range (N + 1), chaosCoef h m * ‖g‖ ^ (2 * m)| ≤
      Real.sqrt (∫ x in Ioi (0 : ℝ), H x ^ 2 * x * Real.exp (-x)) *
        Real.sqrt (∫ x in Ioi (0 : ℝ), (H x - ccProj H N x) ^ 2 * x * Real.exp (-x)) := by
    intro N
    rw [← step1 N, ← integral_sub hIH (hIP N)]
    have := cc_pair_cs h1 h2 hH ((hH.sub (hPm N))) hH2 (cc_integrableOn_proj_err_sq hH hH2 N)
    simp only [Pi.sub_apply] at this
    convert this using 3
    funext p
    ring
  have hlim : Tendsto (fun N : ℕ => Real.sqrt (∫ x in Ioi (0 : ℝ), H x ^ 2 * x * Real.exp (-x)) *
      Real.sqrt (∫ x in Ioi (0 : ℝ), (H x - ccProj H N x) ^ 2 * x * Real.exp (-x))) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp (cc_proj_error_tendsto hH hH2)).const_mul
      (Real.sqrt (∫ x in Ioi (0 : ℝ), H x ^ 2 * x * Real.exp (-x)))
    simpa using this
  have hT : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N + 1), chaosCoef h m * ‖g‖ ^ (2 * m)) atTop
      (𝓝 (∫ p, H (twoF p.1 / 2) * H (twoF p.2 / 2) ∂(ccPair g))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact step2 N
  have hT' : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, chaosCoef h m * ‖g‖ ^ (2 * m)) atTop
      (𝓝 (∫ p, H (twoF p.1 / 2) * H (twoF p.2 / 2) ∂(ccPair g))) :=
    (tendsto_add_atTop_iff_nat (f := fun N : ℕ => ∑ m ∈ Finset.range N, chaosCoef h m * ‖g‖ ^ (2 * m)) 1).1 hT
  have heq : (∫ p, h (twoF p.1) * h (twoF p.2) ∂(ccPair g)) =
      ∫ p, H (twoF p.1 / 2) * H (twoF p.2 / 2) ∂(ccPair g) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    simp only [hHdef]
    rw [mul_div_cancel₀ _ (two_ne_zero), mul_div_cancel₀ _ (two_ne_zero)]
  rw [heq]
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun m => mul_nonneg (cc_chaosCoef_nonneg h m) (pow_nonneg (norm_nonneg g) _)) _).2 hT'


end GwPaper.Cr
