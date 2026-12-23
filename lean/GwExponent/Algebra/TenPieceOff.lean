-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenThmT

/-!
# DETQ Cor T.1: a tensor piece is weak where all its rows are weak (package `TenPieceOff`)

In the setting of Theorem T with at most `J` rows, if every row constant satisfies `e r ≤ log(1 + τ²)/J`, then
  `(E_y Φ - E₀ Φ)² ≤ τ² · Var₀ Φ`.
Hence `{θ : |ρ_Φ(θ)| > τ}` lies in the union over rows of `{θ : e_r(θ) > log(1 + τ²)/J}` (DETQ Cor T.1, there with
`j` = the number of rows; any `J ≥ #rows` works, which lets one threshold serve pieces with different row counts).
Degenerate cases: no rows (`J` arbitrary, the piece is constant, both sides `≥ 0`), `Var₀ Φ = 0`.
Source: DETQ.md sect. 1, Cor T.1 ("because 1 + e ≤ exp(e)"). Checked (`check_exp_step`).

Proof plan. `tensor_chi2` gives `(…)² ≤ Var₀ Φ · (P - 1)`, `P = ∏ (1 + e r)`. `ten_prod_le_exp` with
`L = log(1 + τ²) ≥ 0` (`Real.log_nonneg`, `1 ≤ 1 + τ²`) gives `P ≤ exp L = 1 + τ²` (`Real.exp_log`, `1 + τ² > 0`).
So `P - 1 ≤ τ²`; multiply by `Var₀ Φ ≥ 0` (`nullVar_nonneg`, `mul_le_mul_of_nonneg_left`).
`ten_piece_off_shift`: the same at `y = μ θ` (`shift` unfolds, `rfl`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ] {Θ : Type*} [Fintype Θ]

omit [DecidableEq κ] in
/-- Under the small-row hypothesis, the product `∏ (1 + e r)` exceeds `1` by at most `τ²`
(`1 + e ≤ exp e` and `∑ e ≤ log(1 + τ²)`, so the product is at most `1 + τ²`). -/
private theorem ten_prod_sub_one_le_tau (s : Finset κ) (e : κ → ℝ) {J : ℕ} (hJ : s.card ≤ J)
    (he0 : ∀ r ∈ s, 0 ≤ e r) {τ : ℝ} (hsmall : ∀ r ∈ s, e r ≤ Real.log (1 + τ ^ 2) / J) :
    (∏ r ∈ s, (1 + e r)) - 1 ≤ τ ^ 2 := by
  have hpos : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have hL : 0 ≤ Real.log (1 + τ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg τ])
  have hP := ten_prod_le_exp s e hL hJ he0 hsmall
  rw [Real.exp_log hpos] at hP
  linarith

theorem ten_piece_off (s : Finset κ) (C : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint C)
    (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hdep : RowDep s C W) (hone : ConstIn s W) (y : ι → ℝ)
    (e : κ → ℝ) (he0 : ∀ r ∈ s, 0 ≤ e r) (hrow : ∀ r ∈ s, RowBound (W r) y (e r))
    {J : ℕ} (hJ : s.card ≤ J) {τ : ℝ} (hsmall : ∀ r ∈ s, e r ≤ Real.log (1 + τ ^ 2) / J)
    {Φ : (ι → Bool) → ℝ} (hΦ : Φ ∈ tenSpan s W) :
    (mlExt Φ y - mlExt Φ 0) ^ 2 ≤ τ ^ 2 * nullVar Φ := by
  have h := tensor_chi2 s C hdisj W hdep hone y e he0 hrow hΦ
  have hP := ten_prod_sub_one_le_tau s e hJ he0 hsmall
  calc (mlExt Φ y - mlExt Φ 0) ^ 2 ≤ nullVar Φ * ((∏ r ∈ s, (1 + e r)) - 1) := h
    _ ≤ nullVar Φ * τ ^ 2 := mul_le_mul_of_nonneg_left hP (nullVar_nonneg Φ)
    _ = τ ^ 2 * nullVar Φ := mul_comm _ _

theorem ten_piece_off_shift (μ : Θ → ι → ℝ) (θ : Θ) (s : Finset κ) (C : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint C) (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hdep : RowDep s C W)
    (hone : ConstIn s W) (e : κ → ℝ) (he0 : ∀ r ∈ s, 0 ≤ e r) (hrow : ∀ r ∈ s, RowBound (W r) (μ θ) (e r))
    {J : ℕ} (hJ : s.card ≤ J) {τ : ℝ} (hsmall : ∀ r ∈ s, e r ≤ Real.log (1 + τ ^ 2) / J)
    {Φ : (ι → Bool) → ℝ} (hΦ : Φ ∈ tenSpan s W) :
    shift μ Φ θ ^ 2 ≤ τ ^ 2 * nullVar Φ := by
  have h := tensor_chi2_shift μ θ s C hdisj W hdep hone e he0 hrow hΦ
  have hP := ten_prod_sub_one_le_tau s e hJ he0 hsmall
  calc shift μ Φ θ ^ 2 ≤ nullVar Φ * ((∏ r ∈ s, (1 + e r)) - 1) := h
    _ ≤ nullVar Φ * τ ^ 2 := mul_le_mul_of_nonneg_left hP (nullVar_nonneg Φ)
    _ = τ ^ 2 * nullVar Φ := mul_comm _ _

end GwExponent.Algebra
