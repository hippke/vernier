-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs

/-!
# Label-mass bound: degrees 8 to k (package `SQEpsHigh`)

Source: SQ.md sect. 2.2, Theorem 2, second display: "for k ≤ h²/2 the second is ≤ 2 C_0 k λ_k / τ²
(λ_{r+1}/λ_r = h²/(r+1) ≥ 2)", `λ_r = h^{2r}/(r! n²)`.

Statements.
* `qExp_eq_one`: `qExp r = 1` for `r ≥ 8`.
* `sum_lam_le`: for `k ≥ 8` and `2k ≤ x`: `∑_{r ∈ [8,k]} x^r / r! ≤ 2 x^k / k!`.
* `sqEps_high_le`: with `K r = C h^{2 q_r r} / N`, `C ≥ 0`, `N > 0`, `τ > 0`, `k ≥ 8`, `2k ≤ h²`:
  `∑_{r ∈ [8,k]} K r (k/(r! τ²))^{q_r} ≤ (C/N) · 2 k h^{2k} / (k! τ²)`.

Proof plan.
* `qExp_eq_one`: `qExp r = (r+7)/r`; `Nat.div_eq_of_lt_le` (`1 * r ≤ r + 7 < 2 * r`), `omega`.
* `sum_lam_le`: induction on `k` from `8` (`Nat.le_induction`). Base: `Icc 8 8 = {8}`, `x^8/8! ≤ 2 x^8/8!`
  (`x ≥ 16 > 0`). Step `k → k+1` (hypothesis `2(k+1) ≤ x`, so also `2k ≤ x`): `Finset.sum_Icc_succ_top`,
  IH, and `2 x^k/k! ≤ x^{k+1}/(k+1)!` since `x^{k+1}/(k+1)! = (x^k/k!) · x/(k+1)` and `x/(k+1) ≥ 2`
  (`Nat.factorial_succ`, `field_simp`, `nlinarith`/`div_le_div_iff₀`). Then `2x^k/k! + x^{k+1}/(k+1)! ≤ 2 x^{k+1}/(k+1)!`.
* `sqEps_high_le`: rewrite each term with `qExp_eq_one` (`Finset.sum_congr`, `pow_one`, `mul_one`), so the term is
  `(C/N)(k/τ²) (h²)^r / r!` (`pow_mul`); factor out (`Finset.mul_sum`), apply `sum_lam_le` with `x = h²`, `ring`.
-/

open Finset

namespace GwExponent.Algebra

theorem qExp_eq_one {r : ℕ} (hr : 8 ≤ r) : qExp r = 1 := by
  unfold qExp
  apply Nat.div_eq_of_lt_le
  · omega
  · omega

theorem sum_lam_le {x : ℝ} {k : ℕ} (hk : 8 ≤ k) (hkx : 2 * (k : ℝ) ≤ x) :
    ∑ r ∈ Icc 8 k, x ^ r / (r.factorial : ℝ) ≤ 2 * (x ^ k / (k.factorial : ℝ)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hx : (0 : ℝ) ≤ x := by norm_num at hkx; linarith
    have h8 : Icc 8 8 = {8} := rfl
    rw [h8, Finset.sum_singleton]
    have : 0 ≤ x ^ 8 / ((Nat.factorial 8 : ℕ) : ℝ) := div_nonneg (pow_nonneg hx 8) (Nat.cast_nonneg _)
    linarith
  | succ k hk ih =>
    have hx : (0 : ℝ) ≤ x := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast at hkx
      linarith
    have hA : 0 ≤ x ^ k / (k.factorial : ℝ) := div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg _)
    have hS : ∑ r ∈ Icc 8 (k + 1), x ^ r / (r.factorial : ℝ)
        = ∑ r ∈ Icc 8 k, x ^ r / (r.factorial : ℝ) + x ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hkx' : 2 * (k : ℝ) ≤ x := by push_cast at hkx; linarith
    have ih' := ih hkx'
    have hfac : x ^ (k + 1) / ((k + 1).factorial : ℝ) = x ^ k / (k.factorial : ℝ) * (x / ((k : ℝ) + 1)) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have ht : 2 ≤ x / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      push_cast at hkx
      linarith
    have hmul : x ^ k / (k.factorial : ℝ) * 2 ≤ x ^ k / (k.factorial : ℝ) * (x / ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left ht hA
    rw [hS, hfac]
    linarith

theorem sqEps_high_le {C N h τ : ℝ} (hC : 0 ≤ C) (hN : 0 < N) (hτ : 0 < τ) {k : ℕ} (hk : 8 ≤ k)
    (hkh : 2 * (k : ℝ) ≤ h ^ 2) :
    ∑ r ∈ Icc 8 k, C * h ^ (2 * (qExp r * r)) / N * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ qExp r ≤
      C / N * (2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * τ ^ 2)) := by
  have hterm : ∀ r ∈ Icc 8 k,
      C * h ^ (2 * (qExp r * r)) / N * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ qExp r
        = (C / N) * ((k : ℝ) / τ ^ 2) * ((h ^ 2) ^ r / (r.factorial : ℝ)) := by
    intro r hr
    rw [qExp_eq_one (mem_Icc.1 hr).1, one_mul, pow_one, pow_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hs := sum_lam_le (x := h ^ 2) hk (by linarith)
  have hcoef : 0 ≤ C / N * ((k : ℝ) / τ ^ 2) :=
    mul_nonneg (div_nonneg hC hN.le) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hmain := mul_le_mul_of_nonneg_left hs hcoef
  have hrhs : C / N * ((k : ℝ) / τ ^ 2) * (2 * ((h ^ 2) ^ k / (k.factorial : ℝ)))
      = C / N * (2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * τ ^ 2)) := by
    rw [show h ^ (2 * k) = (h ^ 2) ^ k from pow_mul h 2 k]
    field_simp
  linarith

end GwExponent.Algebra
