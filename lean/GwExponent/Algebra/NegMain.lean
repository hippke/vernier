-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.NegNorms
import GwExponent.Algebra.NegDist
import GwExponent.Algebra.NegC1
import GwExponent.Algebra.NegJ

/-!
# Part `Neg`: headline theorems (three negative statements of 2026-12-22/23)

(A) `LSH3.md` Thm CE: LS_H(3) is false. For `0 < η, s`: `P₁ + P₂ + P₃ = η s e (v + w)` (norm `√2 η s`), `‖P₁‖, ‖P₂‖ ≥ 1`, `‖P₃‖ = √2 s`,
    each `P_t` a term along `π_t`, and every exact configuration `Q₁ + Q₂ + Q₃ = 0` (`Q_t` along `π_t`) has `‖P₁ - Q₁‖ ≥ min(η, s)`.
    `neg_ce_ratio`: with `η = s = 1/K`, `K ≥ 2`, all `‖P_t‖ ≥ K δ` (δ = ‖∑ P_t‖) and `‖P₁ - Q₁‖ ≥ (K/√2) δ`: no constant `C` works.
(B) `FORMULA.md` Prop C1: every Boolean function on the cube is the sign of `H(∑ 3^l x_l)` for a univariate polynomial `H`.
(C) `RESPFORM.md` Prop J: `χ_S` and `χ_S D` have responses `∏_{S} μ` and `(∏_{S} μ) E_θ D`, their product is `D`.

Plan. `neg_ce_main`: `⟨neg_sum_eq η s, negP1_along η s, negP2_along η s, negP3_along s, negNorm_sum hη.le hs.le, one_le_negNorm_P1 η s,
one_le_negNorm_P2 η s, negNorm_P3 hs.le, fun _ _ _ h1 h2 h3 h0 => neg_dist hη.le hs.le h1 h2 h3 h0⟩`.
`neg_ce_ratio`: put `t = 1/K > 0`; `δ = √2 t²` (`negNorm_sum`), `K t = 1`. Norm claims: `K δ = √2 t ≤ √2/2 < 1 ≤ ‖P₁‖, ‖P₂‖`
(`Real.sqrt_lt'`/`Real.sqrt_le_sqrt` with `√2 ≤ 2`, i.e. `Real.sqrt_le_left`/`nlinarith [Real.sq_sqrt (show 0 ≤ 2 by norm_num)]`); `K δ = √2 t = ‖P₃‖`.
Distance: `(K/√2) δ = K t² = t = min t t ≤ ‖P₁ - Q₁‖` by `neg_dist`; `field_simp` with `Real.sqrt_ne_zero'`.
`neg_C1_main`, `neg_J_main`: `exact neg_threshold_sign n g`, `exact neg_J hSB hS hD μ θ`.
-/

open MvPolynomial GwExponent.Streaming

namespace GwExponent.Algebra

/-- Thm CE (a)-(c). -/
theorem neg_ce_main {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    negP1 η s + negP2 η s + negP3 s = monomial (negMon 1 3) (η * s) + monomial (negMon 1 4) (η * s) ∧
    NegAlong negPi1 (negP1 η s) ∧ NegAlong negPi2 (negP2 η s) ∧ NegAlong negPi3 (negP3 s) ∧
    negNorm (negP1 η s + negP2 η s + negP3 s) = Real.sqrt 2 * (η * s) ∧
    1 ≤ negNorm (negP1 η s) ∧ 1 ≤ negNorm (negP2 η s) ∧ negNorm (negP3 s) = Real.sqrt 2 * s ∧
    ∀ Q₁ Q₂ Q₃ : MvPolynomial (Fin 5) ℝ, NegAlong negPi1 Q₁ → NegAlong negPi2 Q₂ → NegAlong negPi3 Q₃ →
      Q₁ + Q₂ + Q₃ = 0 → min η s ≤ negNorm (negP1 η s - Q₁) := by
  exact ⟨neg_sum_eq η s, negP1_along η s, negP2_along η s, negP3_along s, negNorm_sum hη.le hs.le,
    one_le_negNorm_P1 η s, one_le_negNorm_P2 η s, negNorm_P3 hs.le,
    fun _ _ _ h1 h2 h3 h0 => neg_dist hη.le hs.le h1 h2 h3 h0⟩

/-- Thm CE, the family `η = s = 1/K`: the configuration lies in `H(K)` and its distance to exact configurations is `≥ (K/√2) δ`. -/
theorem neg_ce_ratio {K : ℝ} (hK : 2 ≤ K) :
    let δ := negNorm (negP1 (1 / K) (1 / K) + negP2 (1 / K) (1 / K) + negP3 (1 / K))
    0 < δ ∧ K * δ ≤ negNorm (negP1 (1 / K) (1 / K)) ∧ K * δ ≤ negNorm (negP2 (1 / K) (1 / K)) ∧
    K * δ ≤ negNorm (negP3 (1 / K)) ∧
    ∀ Q₁ Q₂ Q₃ : MvPolynomial (Fin 5) ℝ, NegAlong negPi1 Q₁ → NegAlong negPi2 Q₂ → NegAlong negPi3 Q₃ →
      Q₁ + Q₂ + Q₃ = 0 → K / Real.sqrt 2 * δ ≤ negNorm (negP1 (1 / K) (1 / K) - Q₁) := by
  intro δ
  have hK0 : 0 < K := by linarith
  have hinv : 0 < 1 / K := one_div_pos.mpr hK0
  have ht : 0 ≤ 1 / K := hinv.le
  have ht2 : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK
  have hsq : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsq0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsne : Real.sqrt 2 ≠ 0 := hsq0.ne'
  have hKinv : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  -- δ = √2 t² with t = 1/K
  have hδ : δ = Real.sqrt 2 * (1 / K * (1 / K)) := negNorm_sum ht ht
  have hδpos : 0 < δ := by
    rw [hδ]
    exact mul_pos hsq0 (mul_pos hinv hinv)
  -- K δ = √2 t
  have hKδ : K * δ = Real.sqrt 2 * (1 / K) := by
    rw [hδ]
    linear_combination (Real.sqrt 2 * (1 / K)) * hKinv
  have hle1 : K * δ ≤ 1 := by
    rw [hKδ]
    nlinarith [mul_nonneg (sub_nonneg.2 hsq.le) ht]
  refine ⟨hδpos, ?_, ?_, ?_, ?_⟩
  · exact hle1.trans (one_le_negNorm_P1 _ _)
  · exact hle1.trans (one_le_negNorm_P2 _ _)
  · exact le_of_eq (by rw [negNorm_P3 ht, hKδ])
  · intro Q₁ Q₂ Q₃ h1 h2 h3 h0
    have hd := neg_dist ht ht h1 h2 h3 h0
    rw [min_self] at hd
    -- (K/√2) δ = K t² = t
    have hc : K / Real.sqrt 2 * δ = 1 / K := by
      rw [hδ]
      have hdiv := div_self hsne
      linear_combination (K * (1 / K) * (1 / K)) * hdiv + (1 / K) * hKinv
    rw [hc]
    exact hd

/-- Prop C1. -/
theorem neg_C1_main (n : ℕ) (g : (Fin n → Bool) → Bool) :
    ∃ H : Polynomial ℝ, ∀ x : Fin n → Bool,
      (0 ≤ H.eval (∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * sgn (x l)) ↔ g x = true) := by
  exact neg_threshold_sign n g

/-- Prop J. -/
theorem neg_J_main {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ] {S B : Finset ι} (hSB : Disjoint S B)
    (hS : S.Nonempty) {D : (ι → Bool) → ℝ} (hD : DepOn B D) (μ : Θ → ι → ℝ) (θ : Θ) :
    shift μ (chi S) θ = ∏ i ∈ S, μ θ i ∧
    shift μ (fun x => chi S x * D x) θ = (∏ i ∈ S, μ θ i) * mlExt D (μ θ) ∧
    (∀ x, chi S x * (chi S x * D x) = D x) ∧
    (∀ a : ℝ, (∀ i, |μ θ i| ≤ a) → |∏ i ∈ S, μ θ i| ≤ a ^ S.card) := by
  exact neg_J hSB hS hD μ θ

end GwExponent.Algebra
