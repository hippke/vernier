-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: geometric tail bound of the Poisson upper tail `1 - chiSf m (2τ)`

Package `IcPoisTail`.
`ic_one_sub_chiSf_le`: for `0 ≤ τ < m + 2`,
`1 - chiSf m (2τ) = P(Poisson(τ) ≥ m+1) ≤ e^{-τ} τ^{m+1}/(m+1)! / (1 - τ/(m+2))`.

## Proof plan
1. `chiSf m (2τ) = e^{-τ} Σ_{i<m+1} τ^i/i!` (unfold `GwQ1.chiSf`, `GwQ1.tailPoly`; `2τ/2 = τ` by `ring`).
2. Exponential series: `HasSum (fun i => τ^i/i!) (exp τ)` from `NormedSpace.expSeries_div_hasSum_exp ℝ τ` and
   `Real.exp_eq_exp_ℝ` (or `Real.hasSum_exp`/`Real.exp_eq_tsum` if available). With
   `HasSum.sum_add_tsum_nat_add` (or `sum_add_tsum_nat_add`): `exp τ = Σ_{i<m+1} τ^i/i! + Σ'_k τ^{m+1+k}/(m+1+k)!`.
   Hence `1 - chiSf m (2τ) = e^{-τ} Σ'_k τ^{m+1+k}/(m+1+k)!` (`Real.exp_neg`, `mul_inv_cancel₀`).
3. Termwise: `τ^{m+1+k}/(m+1+k)! ≤ τ^{m+1}/(m+1)! · (τ/(m+2))^k` from `Nat.factorial_mul_pow_le_factorial`
   (`(m+1)! (m+2)^k ≤ (m+1+k)!`), `pow_add`, `div_le_div_of_nonneg_left`.
4. Geometric series: `r = τ/(m+2) ∈ [0, 1)`, `tsum_geometric_of_lt_one`, `Summable.tsum_le_tsum`
   (summability of the left side from step 2: `HasSum.summable` and `summable_nat_add_iff`).
5. Combine: `e^{-τ} · (τ^{m+1}/(m+1)!) · (1 - r)⁻¹`, rewrite `/ (1 - r)`.
-/

open Real Finset

namespace GwPaper.Ik

theorem ic_one_sub_chiSf_le (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (hτm : τ < (m : ℝ) + 2) :
    1 - GwQ1.chiSf m (2 * τ) ≤
      Real.exp (-τ) * (τ ^ (m + 1) / ((m + 1).factorial : ℝ)) / (1 - τ / ((m : ℝ) + 2)) := by
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  set r : ℝ := τ / ((m : ℝ) + 2) with hr
  have hr0 : 0 ≤ r := div_nonneg hτ hm2.le
  have hr1 : r < 1 := by rw [hr, div_lt_one hm2]; exact hτm
  have hser : HasSum (fun n : ℕ => τ ^ n / (n.factorial : ℝ)) (Real.exp τ) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) τ
    rwa [← Real.exp_eq_exp_ℝ] at this
  have htail := (hasSum_nat_add_iff' (m + 1)).mpr hser
  set T : ℝ := ∑' k : ℕ, τ ^ (k + (m + 1)) / (((k + (m + 1)).factorial : ℕ) : ℝ) with hT
  have hTsum : HasSum (fun k : ℕ => τ ^ (k + (m + 1)) / (((k + (m + 1)).factorial : ℕ) : ℝ))
      (Real.exp τ - ∑ i ∈ Finset.range (m + 1), τ ^ i / (i.factorial : ℝ)) := htail
  have hTeq : T = Real.exp τ - ∑ i ∈ Finset.range (m + 1), τ ^ i / (i.factorial : ℝ) :=
    hTsum.tsum_eq
  have hchi : 1 - GwQ1.chiSf m (2 * τ) = Real.exp (-τ) * T := by
    unfold GwQ1.chiSf GwQ1.tailPoly
    have h2 : 2 * τ / 2 = τ := by ring
    rw [h2, hTeq, mul_sub, ← Real.exp_add]
    simp
  -- termwise bound
  set c : ℝ := τ ^ (m + 1) / ((m + 1).factorial : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hterm : ∀ k : ℕ, τ ^ (k + (m + 1)) / (((k + (m + 1)).factorial : ℕ) : ℝ) ≤ c * r ^ k := by
    intro k
    have hf : ((m + 1).factorial : ℝ) * ((m : ℝ) + 2) ^ k ≤ ((k + (m + 1)).factorial : ℝ) := by
      have := Nat.factorial_mul_pow_le_factorial (m := m + 1) (n := k)
      have h' : (m + 1).factorial * (m + 1 + 1) ^ k ≤ (m + 1 + k).factorial := this
      have h'' : ((m + 1).factorial : ℝ) * ((m : ℝ) + 2) ^ k ≤ ((m + 1 + k).factorial : ℝ) := by
        exact_mod_cast (by simpa [add_assoc, one_add_one_eq_two] using h')
      rwa [show k + (m + 1) = m + 1 + k by ring]
    have hpos : (0 : ℝ) < ((m + 1).factorial : ℝ) * ((m : ℝ) + 2) ^ k := by positivity
    have : c * r ^ k = τ ^ (k + (m + 1)) / (((m + 1).factorial : ℝ) * ((m : ℝ) + 2) ^ k) := by
      rw [hc, hr, div_pow, pow_add]
      field_simp
      ring
    rw [this]
    exact div_le_div_of_nonneg_left (by positivity) hpos hf
  have hgeo : HasSum (fun k : ℕ => c * r ^ k) (c * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left c
  have hTle : T ≤ c * (1 - r)⁻¹ := by
    rw [hTeq]; exact hasSum_le hterm hTsum hgeo
  rw [hchi, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left hTle (Real.exp_pos _).le

end GwPaper.Ik
