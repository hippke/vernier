-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbSqSeries
import GwPaper.IbPowInt

/-!
# IbSqInt: series of the truncated second moment (package)

For `t ≥ 0`, termwise integration of `Λ(y)² = e^{-λ} Σ_n cSq n (λ/4)ⁿ (y⁺)ⁿ` (`ib_lr_sq_series`) over `Iic t`, with
`∫_{Iic t} (y⁺)ⁿ dchi4 = 2ⁿ (n+1)! (1 - chiSf (n+1) t)` (`ib_setIntegral_maxpow`), gives
`ibSqInt λ t = e^{-λ} Σ' n, ibSqTerm λ t n`, `ibSqTerm λ t n = cSq n (λ/2)ⁿ (n+1)! (1 - chiSf (n+1) t)`.
* `ib_ibSqTerm_nonneg`, `ib_ibSqTerm_le_exp` (`ibSqTerm ≤ 4 (2λ)ⁿ/n!`), `ib_summable_ibSqTerm`;
* `ib_setIntegral_sqTerm`: `∫_{Iic t} cSq n (λ y⁺/4)ⁿ dchi4 = ibSqTerm λ t n`;
* `ib_sqInt_series`: `ibSqInt λ t = e^{-λ} Σ' n, ibSqTerm λ t n`.

## Proof plan
1. `ib_ibSqTerm_nonneg`: `unfold ibSqTerm`; `mul_nonneg` of `ib_cSq_nonneg n`, `pow_nonneg`, factorial cast,
   `sub_nonneg.2 (GwQ1.chiSf_le_one _ ht)`.
2. `ib_ibSqTerm_le_exp`: `1 - chiSf ≤ 1` (`chiSf_nonneg`), `ib_cSq_le n`, so
   `ibSqTerm ≤ 4^{n+1}/(n!(n+2)!) (λ/2)ⁿ (n+1)!`; `4^{n+1} (λ/2)ⁿ = 4 (2λ)ⁿ` (`mul_pow`, `pow_succ`; `ring`), and
   `(n+1)!/(n+2)! ≤ 1` (`Nat.factorial_le (n+1 ≤ n+2)`, `div_le_one`). `gcongr` chain; then `field_simp`/`div_le_div_iff₀`.
3. `ib_summable_ibSqTerm`: `Summable.of_nonneg_of_le (ib_ibSqTerm_nonneg …) (ib_ibSqTerm_le_exp …)
   ((Real.summable_pow_div_factorial (2*lam)).mul_left 4)` (`mul_div_assoc`).
4. `ib_setIntegral_sqTerm`: `(λ y⁺/4)ⁿ = (λ/4)ⁿ (y⁺)ⁿ` (`mul_div_right_comm`, `mul_pow`), `integral_const_mul` (`integral_mul_left`),
   `ib_setIntegral_maxpow n ht`; `(λ/4)ⁿ 2ⁿ = (λ/2)ⁿ` (`← mul_pow`, `ring_nf`); `unfold ibSqTerm; ring`.
5. `ib_sqInt_series`: `unfold ibSqInt`; `simp_rw [ib_lr_sq_series]` (inside the integral: `integral_congr_ae`/`funext`);
   `integral_const_mul`; then with `μ = chi4.restrict (Iic t)` and `F n y = cSq n (λ y⁺/4)ⁿ`:
   `← integral_tsum_of_summable_integral_norm hF_int hF_sum` where
   `hF_int n = (ib_integrableOn_maxpow n t).const_mul _` (after the rewrite in 4) and
   `hF_sum`: `∫ ‖F n‖ dμ = ∫ F n dμ = ibSqTerm λ t n` (`Real.norm_of_nonneg`, `ib_cSq_nonneg`, `max y 0 ≥ 0`),
   summable by `ib_summable_ibSqTerm`; finish with `tsum_congr (ib_setIntegral_sqTerm …)`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_ibSqTerm_nonneg {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ ibSqTerm lam t n := by
  unfold ibSqTerm
  have h1 := ib_cSq_nonneg n
  have h2 : 0 ≤ 1 - GwQ1.chiSf (n + 1) t := sub_nonneg.2 (GwQ1.chiSf_le_one _ ht)
  have h3 : (0 : ℝ) ≤ ((n + 1).factorial : ℝ) := by positivity
  have h4 : 0 ≤ (lam / 2) ^ n := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h4) h3) h2

theorem ib_ibSqTerm_le_exp {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (n : ℕ) :
    ibSqTerm lam t n ≤ 4 * (2 * lam) ^ n / (n.factorial : ℝ) := by
  unfold ibSqTerm
  have h1 := ib_cSq_nonneg n
  have h1' := ib_cSq_le n
  have h2 : 1 - GwQ1.chiSf (n + 1) t ≤ 1 := by
    linarith [GwQ1.chiSf_nonneg (n + 1) ht]
  have h2' : 0 ≤ 1 - GwQ1.chiSf (n + 1) t := sub_nonneg.2 (GwQ1.chiSf_le_one _ ht)
  have h3 : (0 : ℝ) ≤ ((n + 1).factorial : ℝ) := by positivity
  have h4 : 0 ≤ (lam / 2) ^ n := by positivity
  have h5 : cSq n * (lam / 2) ^ n * ((n + 1).factorial : ℝ) * (1 - GwQ1.chiSf (n + 1) t) ≤
      (4 : ℝ) ^ (n + 1) / ((n.factorial : ℝ) * ((n + 2).factorial : ℝ)) * (lam / 2) ^ n *
        ((n + 1).factorial : ℝ) * 1 := by
    gcongr
  refine h5.trans ?_
  have hf : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have key : (4 : ℝ) ^ (n + 1) / ((n.factorial : ℝ) * ((n + 2).factorial : ℝ)) * (lam / 2) ^ n *
        ((n + 1).factorial : ℝ) * 1 = 4 * (2 * lam) ^ n / ((n.factorial : ℝ) * ((n : ℝ) + 2)) := by
    rw [hf]
    have : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have : ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [mul_pow, div_pow, pow_succ]
    have h44 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]; norm_num
    field_simp
    rw [h44]
    ring
  rw [key]
  have hn : (0 : ℝ) < n.factorial := by positivity
  have h6 : (1 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have : 0 ≤ 4 * (2 * lam) ^ n := by positivity
  rw [div_le_div_iff₀ (by positivity) hn]
  nlinarith [mul_nonneg this hn.le]

theorem ib_summable_ibSqTerm {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    Summable (ibSqTerm lam t) := by
  refine Summable.of_nonneg_of_le (fun n => ib_ibSqTerm_nonneg hlam ht n)
    (fun n => ib_ibSqTerm_le_exp hlam ht n) ?_
  have := (Real.summable_pow_div_factorial (2 * lam)).mul_left 4
  refine this.congr (fun n => ?_)
  rw [mul_div_assoc]

theorem ib_setIntegral_sqTerm (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ y in Set.Iic t, cSq n * ((lam : ℝ) * max y 0 / 4) ^ n ∂GwQ2.chi4 = ibSqTerm lam t n := by
  have : (fun y : ℝ => cSq n * ((lam : ℝ) * max y 0 / 4) ^ n) =
      fun y => (cSq n * ((lam : ℝ) / 4) ^ n) * (max y 0) ^ n := by
    funext y; rw [mul_div_right_comm, mul_pow]; ring
  rw [this, integral_const_mul, ib_setIntegral_maxpow n ht]
  unfold ibSqTerm
  have : ((lam : ℝ) / 4) ^ n * (2 : ℝ) ^ n = ((lam : ℝ) / 2) ^ n := by
    rw [← mul_pow]; congr 1; ring
  calc _ = cSq n * (((lam : ℝ) / 4) ^ n * (2 : ℝ) ^ n) * ((n + 1).factorial : ℝ) *
        (1 - GwQ1.chiSf (n + 1) t) := by ring
    _ = _ := by rw [this]

theorem ib_sqInt_series (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    ibSqInt lam t = Real.exp (-(lam : ℝ)) * ∑' n : ℕ, ibSqTerm lam t n := by
  unfold ibSqInt
  simp_rw [ib_lr_sq_series]
  rw [integral_const_mul]
  congr 1
  have hF_int : ∀ n : ℕ, Integrable (fun y : ℝ => cSq n * ((lam : ℝ) * max y 0 / 4) ^ n)
      (GwQ2.chi4.restrict (Set.Iic t)) := by
    intro n
    have : (fun y : ℝ => cSq n * ((lam : ℝ) * max y 0 / 4) ^ n) =
        fun y => (cSq n * ((lam : ℝ) / 4) ^ n) * (max y 0) ^ n := by
      funext y; rw [mul_div_right_comm, mul_pow]; ring
    rw [this]
    exact (ib_integrableOn_maxpow n t).const_mul _
  have hnorm : ∀ n : ℕ, ∫ y, ‖cSq n * ((lam : ℝ) * max y 0 / 4) ^ n‖
      ∂(GwQ2.chi4.restrict (Set.Iic t)) = ibSqTerm lam t n := by
    intro n
    rw [← ib_setIntegral_sqTerm lam ht n]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    have : 0 ≤ cSq n * ((lam : ℝ) * max y 0 / 4) ^ n :=
      mul_nonneg (ib_cSq_nonneg n) (by positivity)
    exact Real.norm_of_nonneg this
  have hF_sum : Summable (fun n : ℕ => ∫ y, ‖cSq n * ((lam : ℝ) * max y 0 / 4) ^ n‖
      ∂(GwQ2.chi4.restrict (Set.Iic t))) := by
    simp_rw [hnorm]
    exact ib_summable_ibSqTerm lam.2 ht
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr (ib_setIntegral_sqTerm lam ht)

end GwPaper.Ik
