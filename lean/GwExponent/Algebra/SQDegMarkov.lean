-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDegParts
import GwExponent.Algebra.SymWords
import GwExponent.Algebra.ValTensorPow

/-!
# Label count for one degree (package `SQDegMarkov`)

Source: SQ.md sect. 2.2, proof of Theorem 2, cases `r ≥ 8` and `r ≤ 7`: "Spread each coefficient over orderings:
c(w) = P̂(set w)/r! ... ∑ c(w)² = ‖P_r‖²/r!. The tensor power c^{⊗s} ... Markov on Δ_r^{2s} and FB(rs)".
Both cases are one statement here, with an arbitrary tensor exponent `q` and the frame constant `K` at length `q r`.

Statement (`degPart_count`): if `FrameBound μ (q * r) K`, `K ≥ 0`, `τ > 0`, `k > 0` (real), then
`#{θ : τ √(‖f_r‖² / k) < |F_r(μ_θ)|} ≤ |Θ| · K · (k / (r! τ²))^q`.

Proof plan.
* If `degNormSq f r = 0`: `degPart_eq_zero_of_degNormSq` makes every `|F_r(μ_θ)| = 0`, and `τ √0 = 0`, so the filter
  is empty (`Finset.filter_false_of_mem`, `lt_irrefl`); the right side is `≥ 0` (`positivity`).
* Otherwise `D := degNormSq f r > 0` (`degNormSq_nonneg`, `lt_of_le_of_ne`), `t := τ √(D/k) > 0`.
  The strict filter is contained in `{θ : t ≤ |F_r(μ_θ)|}` (`Finset.monotone_filter_right`, `le_of_lt`), and
  `markov_count` (ValLowDeg) with `a = t`, exponent `q` gives `count · t^{2q} ≤ |Θ| eθ (F_r^{2q})`.
* `F_r(μ_θ) = ∑_w symCoef f r w ∏ μ_θ(w t)` (`degPart_eq_symWords`), so `frame_pow μ hK (symCoef f r)` gives
  `eθ (F_r^{2q}) ≤ K (∑ symCoef²)^q = K (D / r!)^q` (`symCoef_normSq`).
* `t^{2q} = τ^{2q} (D/k)^q` (`pow_mul`, `mul_pow`, `Real.sq_sqrt`). Divide: `count ≤ |Θ| K (D/r!)^q / (τ^{2q} (D/k)^q)
  = |Θ| K (k/(r! τ²))^q` (`le_div_iff₀`, `div_pow`, `field_simp`, `ring`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem degPart_count (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {r q : ℕ} {K τ k : ℝ}
    (hK : FrameBound μ (q * r) K) (hK0 : 0 ≤ K) (hτ : 0 < τ) (hk : 0 < k) :
    ((univ.filter (fun θ => τ * Real.sqrt (degNormSq f r / k) < |degPart f r (μ θ)|)).card : ℝ) ≤
      Fintype.card Θ * (K * (k / ((r.factorial : ℝ) * τ ^ 2)) ^ q) := by
  set D := degNormSq f r with hD
  have hD0 : 0 ≤ D := degNormSq_nonneg f r
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  have hN : (0 : ℝ) ≤ Fintype.card Θ := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hD0 with hD00 | hDpos
  · -- zero norm: every `degPart` vanishes, so the filter is empty
    have hempty : univ.filter (fun θ => τ * Real.sqrt (D / k) < |degPart f r (μ θ)|) = ∅ := by
      refine Finset.filter_false_of_mem fun θ _ => ?_
      rw [← hD00, zero_div, Real.sqrt_zero, mul_zero, degPart_eq_zero_of_degNormSq f hD00.symm,
        abs_zero]
      exact lt_irrefl _
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · -- positive norm: Markov on the superset `{t ≤ |F_r(μ_θ)|}`
    set t := τ * Real.sqrt (D / k) with ht
    have htpos : 0 < t := by
      have : 0 < D / k := div_pos hDpos hk
      exact mul_pos hτ (Real.sqrt_pos.2 this)
    have hsub : univ.filter (fun θ => τ * Real.sqrt (D / k) < |degPart f r (μ θ)|)
        ⊆ univ.filter (fun θ => t ≤ |degPart f r (μ θ)|) :=
      fun θ hθ => Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.1 hθ).2⟩
    have hcard : ((univ.filter (fun θ => τ * Real.sqrt (D / k) < |degPart f r (μ θ)|)).card : ℝ)
        ≤ ((univ.filter (fun θ => t ≤ |degPart f r (μ θ)|)).card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card hsub)
    -- Markov: count * t^(2q) ≤ |Θ| * E[F^(2q)]
    have hmk := markov_count (fun θ => degPart f r (μ θ)) htpos q
    -- frame bound on E[F^(2q)]
    have hfr : eθ (fun θ => degPart f r (μ θ) ^ (2 * q)) ≤ K * (D / (r.factorial : ℝ)) ^ q := by
      have h1 : (fun θ => degPart f r (μ θ) ^ (2 * q))
          = fun θ => (∑ w : Fin r → ι, symCoef f r w * ∏ t, μ θ (w t)) ^ (2 * q) := by
        funext θ
        rw [degPart_eq_symWords]
      rw [h1]
      have h2 := frame_pow μ hK (symCoef f r)
      rw [symCoef_normSq] at h2
      exact h2
    have hmain : ((univ.filter (fun θ => t ≤ |degPart f r (μ θ)|)).card : ℝ) * t ^ (2 * q)
        ≤ Fintype.card Θ * (K * (D / (r.factorial : ℝ)) ^ q) :=
      hmk.trans (mul_le_mul_of_nonneg_left hfr hN)
    -- t^(2q) = (τ^2 (D/k))^q
    have ht2 : t ^ (2 * q) = (τ ^ 2 * (D / k)) ^ q := by
      rw [ht, pow_mul, mul_pow, Real.sq_sqrt (div_nonneg hD0 hk.le)]
    -- (D/r!)^q = (k/(r! τ^2))^q * (τ^2 (D/k))^q, so the factor B = (τ^2 (D/k))^q cancels
    have hk0 : k ≠ 0 := hk.ne'
    have hτ0 : τ ≠ 0 := hτ.ne'
    have hf0 : (r.factorial : ℝ) ≠ 0 := hfac.ne'
    have hrw : (D / (r.factorial : ℝ)) ^ q
        = (k / ((r.factorial : ℝ) * τ ^ 2)) ^ q * (τ ^ 2 * (D / k)) ^ q := by
      rw [← mul_pow]
      congr 1
      field_simp
    have hBpos : 0 < (τ ^ 2 * (D / k)) ^ q :=
      pow_pos (mul_pos (pow_pos hτ 2) (div_pos hDpos hk)) q
    rw [ht2, hrw] at hmain
    refine hcard.trans ?_
    have hfin : ((univ.filter (fun θ => t ≤ |degPart f r (μ θ)|)).card : ℝ) * (τ ^ 2 * (D / k)) ^ q
        ≤ (Fintype.card Θ * (K * (k / ((r.factorial : ℝ) * τ ^ 2)) ^ q)) * (τ ^ 2 * (D / k)) ^ q := by
      calc ((univ.filter (fun θ => t ≤ |degPart f r (μ θ)|)).card : ℝ) * (τ ^ 2 * (D / k)) ^ q
          ≤ Fintype.card Θ * (K * ((k / ((r.factorial : ℝ) * τ ^ 2)) ^ q * (τ ^ 2 * (D / k)) ^ q)) :=
            hmain
        _ = (Fintype.card Θ * (K * (k / ((r.factorial : ℝ) * τ ^ 2)) ^ q)) * (τ ^ 2 * (D / k)) ^ q := by
            ring
    exact le_of_mul_le_mul_right hfin hBpos

end GwExponent.Algebra
