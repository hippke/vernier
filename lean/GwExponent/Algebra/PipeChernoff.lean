-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeDefs
import GwExponent.Algebra.PipeHoeffding

/-!
# Chernoff bound for a linear statistic of independent signs (package `PipeChernoff`)

For independent signs with means `μ` (`|μ_i| ≤ 1`), a weight vector `w` with `‖w‖² ≤ 1` and a threshold
`t ≥ ⟨w, μ⟩`:
  `P_μ(⟨w, sgn x⟩ ≥ t) ≤ exp(-(t - ⟨w, μ⟩)²/2)`.

Proof plan. Put `λ = t - ⟨w, μ⟩ ≥ 0`, `S x = ∑ w_i sgn(x_i)`.
1. Markov: `1[t ≤ S x] ≤ exp(λ (S x - t))` (`Real.add_one_le_exp`, or `Real.one_le_exp` for the nonneg exponent),
   so `evProb (prodLaw μ) _ ≤ e^{-λ t} ∑_x prodLaw μ x · e^{λ S x}` (prodLaw ≥ 0 since `|μ| ≤ 1`).
2. Factorise: `∑_x ∏_i (1 + μ_i sgn x_i)/2 · ∏_i e^{λ w_i sgn x_i} = ∏_i ((1+μ_i)/2 e^{λ w_i} + (1-μ_i)/2 e^{-λ w_i})`
   (`Real.exp_sum`, `Finset.prod_mul_distrib`, `Fintype.prod_sum` as in `prodLaw_sum'` of
   `GwExponent/Streaming/Truncate.lean`, `Fintype.sum_bool`).
3. `sign_mgf_le (λ w_i) μ_i` termwise (`Finset.prod_le_prod`, factors `≥ 0`), `∏ exp = exp ∑`:
   `≤ exp(λ ⟨w, μ⟩ + λ² ‖w‖²/2) ≤ exp(λ ⟨w, μ⟩ + λ²/2)`.
4. `-λ t + λ ⟨w, μ⟩ + λ²/2 = -λ²/2`; `Real.exp_le_exp`, `Real.exp_add`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Each sign weight `(1 + μ sgn s)/2` is nonnegative when `|μ| ≤ 1`. -/
private lemma chern_factor_nonneg {ι : Type*} (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1) (j : ι) (s : Bool) :
    0 ≤ (1 + μ j * sgn s) / 2 := by
  have h := abs_le.mp (hμ j)
  cases s <;> simp [sgn] <;> linarith [h.1, h.2]

/-- The sign law `prodLaw μ` is nonnegative when `|μ i| ≤ 1`. -/
private lemma chern_prodLaw_nonneg {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1)
    (x : ι → Bool) : 0 ≤ prodLaw μ x :=
  Finset.prod_nonneg (fun j _ => chern_factor_nonneg μ hμ j (x j))

/-- Tilted mass of the signs: `∑_x prodLaw μ x · exp(c · ∑_i w_i sgn x_i)` factorises over coordinates. -/
private lemma chern_mgf_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (μ w : ι → ℝ) (c : ℝ) :
    ∑ x : ι → Bool, prodLaw μ x * Real.exp (c * ∑ i, w i * sgn (x i)) =
      ∏ i, ((1 + μ i) / 2 * Real.exp (c * w i) + (1 - μ i) / 2 * Real.exp (-(c * w i))) := by
  have h1 : ∀ x : ι → Bool, prodLaw μ x * Real.exp (c * ∑ i, w i * sgn (x i)) =
      ∏ i, ((1 + μ i * sgn (x i)) / 2 * Real.exp (c * (w i * sgn (x i)))) := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum, prodLaw, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun i (s : Bool) => (1 + μ i * sgn s) / 2 * Real.exp (c * (w i * sgn s)))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_bool]
  simp [sgn]
  ring_nf

/-- Product of the one-coordinate moment bounds: `∏ E e^{c w_i sgn} ≤ exp(c ⟨w, μ⟩ + c² ‖w‖²/2)`. -/
private lemma chern_mgf_bound {ι : Type*} [Fintype ι] (μ w : ι → ℝ) (hμ : ∀ i, |μ i| ≤ 1) (c : ℝ) :
    ∏ i, ((1 + μ i) / 2 * Real.exp (c * w i) + (1 - μ i) / 2 * Real.exp (-(c * w i))) ≤
      Real.exp (c * ∑ i, w i * μ i + c ^ 2 / 2 * ∑ i, w i ^ 2) := by
  have hsum : ∑ i, (c * w i * μ i + (c * w i) ^ 2 / 2) =
      c * ∑ i, w i * μ i + c ^ 2 / 2 * ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [← hsum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    have h := abs_le.mp (hμ i)
    have hp : 0 ≤ (1 + μ i) / 2 := by linarith [h.1]
    have hq : 0 ≤ (1 - μ i) / 2 := by linarith [h.2]
    exact add_nonneg (mul_nonneg hp (Real.exp_pos _).le) (mul_nonneg hq (Real.exp_pos _).le)
  · intro i _
    exact sign_mgf_le (c * w i) (μ i) (hμ i)

theorem prodLaw_lin_tail {ι : Type*} [Fintype ι] [DecidableEq ι] (μ w : ι → ℝ)
    (hμ : ∀ i, |μ i| ≤ 1) (hw : ∑ i, w i ^ 2 ≤ 1) (t : ℝ) (ht : ∑ i, w i * μ i ≤ t) :
    evProb (prodLaw μ) (fun x => decide (t ≤ ∑ i, w i * sgn (x i))) ≤
      Real.exp (-(t - ∑ i, w i * μ i) ^ 2 / 2) := by
  have hlam : 0 ≤ t - ∑ i, w i * μ i := by linarith
  -- Step 1: Markov with the tilt `λ = t - ⟨w, μ⟩ ≥ 0`.
  have step1 : evProb (prodLaw μ) (fun x => decide (t ≤ ∑ i, w i * sgn (x i))) ≤
      (∑ x, prodLaw μ x * Real.exp ((t - ∑ i, w i * μ i) * ∑ i, w i * sgn (x i))) *
        Real.exp (-((t - ∑ i, w i * μ i) * t)) := by
    rw [Finset.sum_mul]
    unfold evProb
    apply Finset.sum_le_sum
    intro x _
    have hK : Real.exp ((t - ∑ i, w i * μ i) * ∑ i, w i * sgn (x i)) *
        Real.exp (-((t - ∑ i, w i * μ i) * t)) =
        Real.exp ((t - ∑ i, w i * μ i) * (∑ i, w i * sgn (x i) - t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hp := chern_prodLaw_nonneg μ hμ x
    by_cases h : t ≤ ∑ i, w i * sgn (x i)
    · have h1 : 1 ≤ Real.exp ((t - ∑ i, w i * μ i) * (∑ i, w i * sgn (x i) - t)) :=
        Real.one_le_exp (mul_nonneg hlam (by linarith))
      have hmul : prodLaw μ x ≤ prodLaw μ x * Real.exp ((t - ∑ i, w i * μ i) * (∑ i, w i * sgn (x i) - t)) := by
        nlinarith
      simpa [h, mul_assoc, hK] using hmul
    · have hnn : 0 ≤ prodLaw μ x * Real.exp ((t - ∑ i, w i * μ i) * ∑ i, w i * sgn (x i)) *
          Real.exp (-((t - ∑ i, w i * μ i) * t)) := by
        have h2 := Real.exp_pos ((t - ∑ i, w i * μ i) * ∑ i, w i * sgn (x i))
        have h3 := Real.exp_pos (-((t - ∑ i, w i * μ i) * t))
        positivity
      simpa [h] using hnn
  -- Step 2: factorise and bound each coordinate by Hoeffding.
  have step2 := chern_mgf_factor μ w (t - ∑ i, w i * μ i)
  have step3 := chern_mgf_bound μ w hμ (t - ∑ i, w i * μ i)
  have step4 : Real.exp ((t - ∑ i, w i * μ i) * ∑ i, w i * μ i +
      (t - ∑ i, w i * μ i) ^ 2 / 2 * ∑ i, w i ^ 2) ≤
      Real.exp ((t - ∑ i, w i * μ i) * ∑ i, w i * μ i + (t - ∑ i, w i * μ i) ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (t - ∑ i, w i * μ i) ^ 2 / 2 := by positivity
    nlinarith
  have hfin : Real.exp ((t - ∑ i, w i * μ i) * ∑ i, w i * μ i + (t - ∑ i, w i * μ i) ^ 2 / 2) *
      Real.exp (-((t - ∑ i, w i * μ i) * t)) = Real.exp (-(t - ∑ i, w i * μ i) ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc _ ≤ _ := step1
    _ = (∏ i, ((1 + μ i) / 2 * Real.exp ((t - ∑ i, w i * μ i) * w i) +
          (1 - μ i) / 2 * Real.exp (-((t - ∑ i, w i * μ i) * w i)))) *
          Real.exp (-((t - ∑ i, w i * μ i) * t)) := by rw [step2]
    _ ≤ Real.exp ((t - ∑ i, w i * μ i) * ∑ i, w i * μ i + (t - ∑ i, w i * μ i) ^ 2 / 2 * ∑ i, w i ^ 2) *
          Real.exp (-((t - ∑ i, w i * μ i) * t)) :=
        mul_le_mul_of_nonneg_right step3 (Real.exp_pos _).le
    _ ≤ Real.exp ((t - ∑ i, w i * μ i) * ∑ i, w i * μ i + (t - ∑ i, w i * μ i) ^ 2 / 2) *
          Real.exp (-((t - ∑ i, w i * μ i) * t)) :=
        mul_le_mul_of_nonneg_right step4 (Real.exp_pos _).le
    _ = Real.exp (-(t - ∑ i, w i * μ i) ^ 2 / 2) := hfin

end GwExponent.Algebra
