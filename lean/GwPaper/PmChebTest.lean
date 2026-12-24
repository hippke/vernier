-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmChiSum

/-!
# PmChebTest: the threshold test on the incoherent sum, false alarm and power by Chebyshev

Threshold `η = k + √(2k/α)`. Null (`a = 0`): `P(S ≥ η) ≤ P(|S - k| ≥ √(2k/α)) ≤ 2k/(2k/α) = α`.
Signal with `λ = Σ a_j² ≥ K√k`, `K > √(2/α)`, `(2 + 4K)/(K - √(2/α))² ≤ 1 - β`:
`P(S < η) ≤ P(|S - (k+λ)| ≥ λ - √(2k/α)) ≤ (2k + 4λ)/(λ - √(2k/α))² ≤ (2 + 4K)/(K - √(2/α))² ≤ 1 - β`.
The middle step: `λ ↦ (2k+4λ)/(λ - c)²` is decreasing for `λ > c` (derivative `∝ -4(λ + c + k) < 0`; or cross-multiply), so take
`λ = K√k`; then `(2k + 4K√k)/((K - √(2/α))² k) = (2 + 4K/√k)/(K - √(2/α))² ≤ (2+4K)/(K-√(2/α))²` as `√k ≥ 1`.

Proof plan:
* `falseAlarm_le`: `{x | η ≤ S_0 x} ⊆ {x | √(2k/α) ≤ |S_0 x - E S_0|}` (`E S_0 = k`, `PmChiSum.integral_sumSq` with `a = 0`,
  `Finset.sum_const_zero`); `measure_mono`; `ProbabilityTheory.meas_ge_le_variance_div_sq (PmChiSum.memLp_sumSq 0)` with
  `c = √(2k/α) > 0`; `Var S_0 = 2k` (`PmChiSum.variance_sumSq`); `(√(2k/α))² = 2k/α` (`Real.sq_sqrt`); `2k/(2k/α) = α`.
* `power_ge`: complement: `gaussPi k {S ≥ η} = 1 - gaussPi k {S < η}` (`prob_compl_eq_one_sub`, measurability of `sumSq a`:
  `by unfold sumSq; fun_prop` + `measurableSet_le`); `{S < η} ⊆ {λ - √(2k/α) ≤ |S - E S|}` (`E S = k + λ`); Chebyshev; the
  real-number chain above (`√(2k/α) = √(2/α) √k`: `Real.sqrt_mul`, `Real.sqrt_div`); convert with `ENNReal.ofReal_le_ofReal`,
  `ENNReal.ofReal_sub`/`ENNReal.sub_le_sub` (careful with `ℝ≥0∞` subtraction: work with `prob_compl_eq_one_sub` and
  `ENNReal.le_sub_of_add_le_left` or prove `ofReal (1-β) ≥ P(S<η)` and then `ofReal β ≤ 1 - P(S<η)`).

Helper lemmas: `private` or prefix `pmCheb_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

private lemma pmCheb_real (r s K l : ℝ) (hr : 1 ≤ r) (hs : 0 ≤ s) (hK : s < K) (hl : K * r ≤ l) :
    (2 * r ^ 2 + 4 * l) / (l - s * r) ^ 2 ≤ (2 + 4 * K) / (K - s) ^ 2 := by
  have hd : 0 < K - s := by linarith
  have hr0 : 0 < r := by linarith
  have hv : r * (K - s) ≤ l - s * r := by nlinarith
  have hw : 0 < r * (K - s) := mul_pos hr0 hd
  have hvpos : 0 < l - s * r := lt_of_lt_of_le hw hv
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  set v := l - s * r with hvdef
  set d := K - s with hdd
  have hl' : l = v + s * r := by rw [hvdef]; ring
  have hdv : d ≤ v := by nlinarith
  have hK' : K = d + s := by rw [hdd]; ring
  rw [hl', hK']
  have h1 : r * d ≤ v := hv
  have h2 : 0 ≤ v - r * d := by linarith
  have h3 : 0 ≤ v - d := by linarith
  nlinarith [mul_nonneg h2 hd.le, mul_nonneg h2 hvpos.le, mul_nonneg h2 hs, mul_nonneg (mul_nonneg h2 hs) hd.le,
    mul_nonneg (mul_nonneg h2 hs) hvpos.le, mul_nonneg h3 hvpos.le, mul_nonneg (mul_nonneg h3 hvpos.le) hd.le,
    mul_nonneg (mul_nonneg h3 hvpos.le) hs, mul_nonneg h3 hd.le, mul_nonneg (mul_nonneg h3 hd.le) hs,
    mul_nonneg (mul_nonneg h2 hvpos.le) hd.le, mul_nonneg (mul_nonneg h2 hd.le) hd.le]

private lemma pmCheb_meas (k : ℕ) (a : Fin k → ℝ) (η : ℝ) : MeasurableSet {x : Fin k → ℝ | sumSq a x < η} := by
  have hm : Measurable (sumSq a) := by unfold sumSq; fun_prop
  exact measurableSet_lt hm measurable_const

theorem falseAlarm_le (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 < α) :
    gaussPi k {x | chebThr k α ≤ sumSq 0 x} ≤ ENNReal.ofReal α := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc2 : (0 : ℝ) < 2 * k / α := by positivity
  have hc : 0 < √(2 * (k : ℝ) / α) := Real.sqrt_pos.mpr hc2
  have hE : ∫ x, sumSq (0 : Fin k → ℝ) x ∂(gaussPi k) = k := by
    rw [integral_sumSq]; simp
  have hV : variance (sumSq (0 : Fin k → ℝ)) (gaussPi k) = 2 * k := by
    rw [variance_sumSq]; simp
  have hcheb := meas_ge_le_variance_div_sq (μ := gaussPi k) (memLp_sumSq (0 : Fin k → ℝ)) hc
  rw [hE, hV, Real.sq_sqrt hc2.le] at hcheb
  have hval : 2 * (k : ℝ) / (2 * k / α) = α := by field_simp
  rw [hval] at hcheb
  refine le_trans (measure_mono ?_) hcheb
  intro x hx
  simp only [Set.mem_setOf_eq, chebThr] at hx ⊢
  rw [abs_of_nonneg (by linarith [hc])]
  linarith

theorem power_ge (k : ℕ) (hk : 1 ≤ k) (α β K : ℝ) (hα : 0 < α) (hK : √(2 / α) < K)
    (hKβ : (2 + 4 * K) / (K - √(2 / α)) ^ 2 ≤ 1 - β) (a : Fin k → ℝ) (ha : K * √(k : ℝ) ≤ ∑ j, a j ^ 2) :
    ENNReal.ofReal β ≤ gaussPi k {x | chebThr k α ≤ sumSq a x} := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set s := √(2 / α) with hsdef
  set r := √(k : ℝ) with hrdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr1 : 1 ≤ r := by
    rw [hrdef]; exact Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hrsq : r ^ 2 = k := Real.sq_sqrt hk'.le
  have hc0 : √(2 * (k : ℝ) / α) = s * r := by
    rw [hsdef, hrdef, ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  set l := ∑ j, a j ^ 2 with hldef
  have hpos : 0 < (2 + 4 * K) / (K - s) ^ 2 := by
    have : 0 < K - s := by linarith
    have hK0 : 0 < K := by linarith
    positivity
  have hβ1 : β < 1 := by linarith
  have hreal := pmCheb_real r s K l hr1 hs0 hK ha
  rw [hrsq] at hreal
  have hlpos : s * r < l := by
    have : s * r < K * r := by nlinarith
    linarith
  have hcpos : 0 < l - s * r := by linarith
  have hcheb := meas_ge_le_variance_div_sq (μ := gaussPi k) (memLp_sumSq a) hcpos
  rw [integral_sumSq, variance_sumSq] at hcheb
  have hsub : {x : Fin k → ℝ | sumSq a x < chebThr k α} ⊆ {x | l - s * r ≤ |sumSq a x - (k + l)|} := by
    intro x hx
    simp only [Set.mem_setOf_eq, chebThr, hc0] at hx ⊢
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hP : gaussPi k {x | sumSq a x < chebThr k α} ≤ ENNReal.ofReal (1 - β) := by
    refine le_trans (measure_mono hsub) (le_trans hcheb (ENNReal.ofReal_le_ofReal ?_))
    exact le_trans hreal hKβ
  by_cases hb : β ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hb]; exact bot_le
  push_neg at hb
  have hcompl : {x : Fin k → ℝ | chebThr k α ≤ sumSq a x} = {x | sumSq a x < chebThr k α}ᶜ := by
    ext x; simp
  rw [hcompl, prob_compl_eq_one_sub (pmCheb_meas k a _)]
  refine ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) ?_
  calc gaussPi k {x | sumSq a x < chebThr k α} + ENNReal.ofReal β
      ≤ ENNReal.ofReal (1 - β) + ENNReal.ofReal β := by gcongr
    _ = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hb.le]; simp

end GwPaper.Pm
