-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdInterp

/-!
# FACTORS Lemma 2.1 (d): spread as a lower bound on the `1/k` quasi-norm (package `ProdSpreadQ`)

If `E u ≥ Δ > 0` and `E u² ≤ K Δ²`, then for every integer `k ≥ 1`: `Δ ≤ K^{k-1} ‖u‖_{1/k}`.
(Here `K ≥ 1` follows: `Δ² ≤ (E u)² ≤ E u²`.) Also the `IsSpread` reading for a detector `f`:
`gap ≤ K^{k-1} ‖u_f‖_{1/k}` when `IsSpread μ f c K` with `c > 0` and `σ_f > 0`.
Source: FACTORS.md sect. 2, Lemma 2.1 (d). Tightness (`u = P 1_E`) noted in the source; not formalised.

Proof plan.
1. `delta_le_qNorm`: `Δ ≤ E u ≤ E|u|` (`le_abs_self`, monotonicity of `eθ`; `Θ ≠ ∅` because `eθ u ≥ Δ > 0`
   forces `card Θ ≠ 0`). By `interp_holder`: `Δ^{2k-1} ≤ (E|u|)^{2k-1} ≤ M^k S^{k-1} ≤ M^k (K Δ²)^{k-1}`
   (`pow_le_pow_left₀`; `S = E u² ≥ 0`, `M = qMass (1/k) u ≥ 0`). Since `Δ^{2k-1} = Δ · (Δ²)^{k-1}` and
   `Δ > 0`, cancel `(Δ²)^{k-1}` (`mul_le_mul_right`, `pow_pos`): `Δ ≤ M^k K^{k-1}`. Finally
   `qNorm (1/k) u = M^{(k:ℝ)} = M^k` (`one_div_one_div`, `Real.rpow_natCast`).
2. `gap_le_qNorm`: `IsSpread` gives `c σ ≤ gap` and `E shift² ≤ K gap²`; `gap ≥ c σ > 0`; step 1 with
   `u = shift μ f`, `Δ = gap μ f` (`gap` is `eθ (shift μ f)` by definition).
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ]

/-- `eθ` of a nonnegative function is nonnegative. -/
private lemma spreadq_eθ_nonneg (φ : Θ → ℝ) (h : ∀ θ, 0 ≤ φ θ) : 0 ≤ eθ φ :=
  div_nonneg (Finset.sum_nonneg fun θ _ => h θ) (Nat.cast_nonneg _)

/-- `qMass p v = E_θ |v|^p` is nonnegative (real power of a nonnegative base). -/
private lemma spreadq_qMass_nonneg (p : ℝ) (v : Θ → ℝ) : 0 ≤ qMass p v :=
  spreadq_eθ_nonneg _ fun _ => Real.rpow_nonneg (abs_nonneg _) _

/-- Core of Lemma 2.1 (d): with `Δ = E u`, `E u² ≤ K Δ²` and `Δ > 0`, the mean bound `Δ ≤ K^{j} ‖u‖_{1/(j+1)}`
(written with `k = j + 1`, so that the exponent `k - 1` is `j`). -/
private lemma spreadq_core {j : ℕ} (u : Θ → ℝ) {Δ K : ℝ} (hΔ : 0 < Δ)
    (hmean : Δ ≤ eθ u) (hsq : eθ (fun θ => u θ ^ 2) ≤ K * Δ ^ 2) :
    Δ ≤ K ^ j * qMass (1 / ((j + 1 : ℕ) : ℝ)) u ^ (j + 1) := by
  -- Step 1: `Δ ≤ E u ≤ E |u|`.
  have hA : Δ ≤ eθ (fun θ => |u θ|) := by
    refine hmean.trans ?_
    unfold eθ
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun θ _ => le_abs_self _) (Nat.cast_nonneg _)
  have hS0 : 0 ≤ eθ (fun θ => u θ ^ 2) := spreadq_eθ_nonneg _ fun θ => sq_nonneg _
  have hM0 : 0 ≤ qMass (1 / ((j + 1 : ℕ) : ℝ)) u := spreadq_qMass_nonneg _ _
  -- Step 2: interpolation inequality, then monotonicity in the two factors.
  have hI := interp_holder (by omega : 1 ≤ j + 1) u
  have hpow1 : Δ ^ (2 * (j + 1) - 1) ≤ eθ (fun θ => |u θ|) ^ (2 * (j + 1) - 1) :=
    pow_le_pow_left₀ hΔ.le hA _
  have hpow2 : eθ (fun θ => u θ ^ 2) ^ (j + 1 - 1) ≤ (K * Δ ^ 2) ^ (j + 1 - 1) :=
    pow_le_pow_left₀ hS0 hsq _
  have hchain : Δ ^ (2 * (j + 1) - 1) ≤
      qMass (1 / ((j + 1 : ℕ) : ℝ)) u ^ (j + 1) * (K * Δ ^ 2) ^ (j + 1 - 1) :=
    hpow1.trans (hI.trans (mul_le_mul_of_nonneg_left hpow2 (pow_nonneg hM0 _)))
  -- Step 3: rewrite the exponents as `2j + 1` and `j`, and factor out `P = (Δ²)^j > 0`.
  have hexp : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [hexp, Nat.add_sub_cancel] at hchain
  have hΔpow : Δ ^ (2 * j + 1) = Δ * (Δ ^ 2) ^ j := by
    rw [pow_succ, pow_mul]; ring
  have hP : 0 < (Δ ^ 2) ^ j := pow_pos (pow_pos hΔ 2) j
  rw [hΔpow, mul_pow] at hchain
  have hmul : Δ * (Δ ^ 2) ^ j ≤ (K ^ j * qMass (1 / ((j + 1 : ℕ) : ℝ)) u ^ (j + 1)) * (Δ ^ 2) ^ j := by
    linarith [hchain]
  exact le_of_mul_le_mul_right hmul hP

theorem delta_le_qNorm {k : ℕ} (hk : 1 ≤ k) (u : Θ → ℝ) {Δ K : ℝ} (hΔ : 0 < Δ)
    (hmean : Δ ≤ eθ u) (hsq : eθ (fun θ => u θ ^ 2) ≤ K * Δ ^ 2) :
    Δ ≤ K ^ (k - 1) * qNorm (1 / (k : ℝ)) u := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
  have hq : qNorm (1 / ((j + 1 : ℕ) : ℝ)) u = qMass (1 / ((j + 1 : ℕ) : ℝ)) u ^ (j + 1) := by
    unfold qNorm
    rw [one_div_one_div, Real.rpow_natCast]
  rw [hsub, hq]
  exact spreadq_core u hΔ hmean hsq

theorem gap_le_qNorm {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) (μ : Θ → ι → ℝ)
    (f : (ι → Bool) → ℝ) {c K : ℝ} (hc : 0 < c) (hσ : 0 < nullVar f) (hsp : IsSpread μ f c K) :
    gap μ f ≤ K ^ (k - 1) * qNorm (1 / (k : ℝ)) (shift μ f) := by
  obtain ⟨h1, h2⟩ := hsp
  have hsqrt : 0 < Real.sqrt (nullVar f) := Real.sqrt_pos.mpr hσ
  have hpos : 0 < gap μ f := lt_of_lt_of_le (mul_pos hc hsqrt) h1
  exact delta_le_qNorm hk (shift μ f) hpos le_rfl h2

end GwExponent.Algebra
