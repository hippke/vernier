-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs

/-!
# Label-mass bound: degrees 1 to 7 (package `SQEpsLow`)

Source: SQ.md sect. 2.2, Theorem 2, second display: "For h ≥ 1 the first sum is ≤ 7 k^8 h^28 max(1, τ^-16) / n²";
proof, last sentence: "h^(2 r s_r) ≤ h^28 (r s_r ≤ 14) and (k/τ²)^(s_r) ≤ k^8 max(1, τ^-16)".
Degrees `r ≤ 7` use the frame bound at word length `q_r r ∈ {8, 8, 9, 8, 10, 12, 14}` (`q_r = 8, 4, 3, 2, 2, 2, 2`).
This is how the notes treat low degrees: tensor powers, not the low-order (one-slot) bound; the price is the
factor `k^{q_r} τ^{-2 q_r}` instead of `k/τ²`, still with `n^{-2}` in front.

Statements.
* `qExp_le_eight`, `qExp_mul_le` : for `1 ≤ r ≤ 7`, `qExp r ≤ 8` and `qExp r * r ≤ 14`; `one_le_qExp` for `r ≥ 1`.
* `sqEps_split`: `sqEps K k τ = ∑_{r ∈ [1, min k 7]} ... + ∑_{r ∈ [8, k]} ...` (any `K`).
* `sqEps_low_le`: with `K r = C h^{2 q_r r} / N`, `C ≥ 0`, `N > 0`, `h ≥ 1`, `τ > 0`, `k ≥ 1`:
  `∑_{r ∈ [1, min k 7]} K r (k/(r! τ²))^{q_r} ≤ (C/N) · 7 k^8 h^28 max(1, 1/τ^16)`.

Proof plan.
* `qExp` facts: `interval_cases r <;> decide` (or `simp [qExp]`/`norm_num [qExp]`); `one_le_qExp`: `Nat.le_div_iff_mul_le`.
* `sqEps_split`: `Icc 1 k = Icc 1 (min k 7) ∪ Icc 8 k`, disjoint (`Finset.disjoint_left`, `Finset.mem_Icc`, `omega`);
  `Finset.sum_union`; the set equality by `ext; simp [Finset.mem_Icc]; omega`.
* `sqEps_low_le`: termwise bound then `Finset.sum_le_card_nsmul` with `card (Icc 1 (min k 7)) ≤ 7`
  (`Nat.card_Icc`, `omega`). Termwise, with `q = qExp r` (`1 ≤ q ≤ 8`, `q r ≤ 14`):
  `h^{2qr} ≤ h^28` (`pow_le_pow_right₀ hh`), `k^q ≤ k^8` (`pow_le_pow_right₀`, `1 ≤ (k:ℝ)`), `(1/r!)^q ≤ 1`
  (`Nat.one_le_cast.2 (Nat.factorial_pos r)`), `(1/τ²)^q = 1/τ^{2q} ≤ max 1 (1/τ^16)`: if `τ ≥ 1` then
  `1/τ^{2q} ≤ 1` (`one_le_pow₀`), else `τ^16 ≤ τ^{2q}` (`pow_le_pow_of_le_one`, `2q ≤ 16`) so `1/τ^{2q} ≤ 1/τ^16`
  (`one_div_le_one_div_of_le`). Combine with `mul_le_mul` and `div_pow`, `mul_pow`.
-/

open Finset

namespace GwExponent.Algebra

/-- For `r ≥ 1`, `qExp r = ⌊(r + 7) / r⌋ ≥ 1` (the quotient is at least `1` since `r + 7 ≥ r`). -/
theorem one_le_qExp {r : ℕ} (hr : 1 ≤ r) : 1 ≤ qExp r := by
  unfold qExp
  exact Nat.div_pos (by omega) (by omega)

/-- For `1 ≤ r ≤ 7`, `qExp r ≤ 8` (check the seven values `8, 4, 3, 2, 2, 2, 2`). -/
theorem qExp_le_eight {r : ℕ} (hr : 1 ≤ r) (hr7 : r ≤ 7) : qExp r ≤ 8 := by
  interval_cases r <;> decide

/-- For `1 ≤ r ≤ 7`, `qExp r * r ≤ 14` (the products are `8, 8, 9, 8, 10, 12, 14`). -/
theorem qExp_mul_le {r : ℕ} (hr : 1 ≤ r) (hr7 : r ≤ 7) : qExp r * r ≤ 14 := by
  interval_cases r <;> decide

theorem sqEps_split (K : ℕ → ℝ) (k : ℕ) (τ : ℝ) :
    sqEps K k τ =
      (∑ r ∈ Icc 1 (min k 7), K r * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ qExp r) +
        ∑ r ∈ Icc 8 k, K r * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ qExp r := by
  have hset : Icc 1 k = Icc 1 (min k 7) ∪ Icc 8 k := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Icc 1 (min k 7)) (Icc 8 k) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  unfold sqEps
  rw [hset, Finset.sum_union hdisj]

/-- Termwise bound for the degrees `1 ≤ r ≤ 7`: the `r`-th summand is at most
`(C/N) k^8 h^28 max(1, τ^{-16})`. Uses `q = qExp r ≤ 8`, `q r ≤ 14`, `r! ≥ 1` and `τ^{-2q}`. -/
private theorem sqEps_low_term {C N h τ : ℝ} (hC : 0 ≤ C) (hN : 0 < N) (hh : 1 ≤ h) (hτ : 0 < τ) {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hr7 : r ≤ 7) :
    C * h ^ (2 * (qExp r * r)) / N * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ qExp r ≤
      C / N * ((k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16)) := by
  set q := qExp r with hq_def
  have hq8 : q ≤ 8 := qExp_le_eight hr hr7
  have hqr : q * r ≤ 14 := qExp_mul_le hr hr7
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- rewrite the summand as `C/N * (h^(2qr) * k^q * (1/r!)^q * (1/τ^2)^q)`
  have e1 : C * h ^ (2 * (q * r)) / N * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ q
      = C / N * (h ^ (2 * (q * r)) * ((k : ℝ) ^ q * (1 / (r.factorial : ℝ)) ^ q * (1 / τ ^ 2) ^ q)) := by
    have : (k : ℝ) / ((r.factorial : ℝ) * τ ^ 2) = (k : ℝ) * (1 / (r.factorial : ℝ)) * (1 / τ ^ 2) := by
      ring
    rw [this, mul_pow, mul_pow]
    ring
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hC hN.le)
  -- factor bounds
  have hH : h ^ (2 * (q * r)) ≤ h ^ 28 :=
    pow_le_pow_right₀ hh (by linarith)
  have hK : (k : ℝ) ^ q ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 hq8
  have hF : (1 / (r.factorial : ℝ)) ^ q ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by positivity)]
    exact Nat.one_le_cast.2 (Nat.factorial_pos r)
  have hG : (1 / τ ^ 2) ^ q ≤ max 1 (1 / τ ^ 16) := by
    rw [one_div_pow, ← pow_mul]
    rcases le_total 1 τ with hτ1 | hτ1
    · have : 1 ≤ τ ^ (2 * q) := one_le_pow₀ hτ1
      exact le_trans ((div_le_one (by positivity)).2 this) (le_max_left _ _)
    · have h16 : τ ^ 16 ≤ τ ^ (2 * q) := pow_le_pow_of_le_one hτ.le hτ1 (by omega)
      have : 1 / τ ^ (2 * q) ≤ 1 / τ ^ 16 :=
        one_div_le_one_div_of_le (by positivity) h16
      exact le_trans this (le_max_right _ _)
  have hK0 : (0 : ℝ) ≤ (k : ℝ) ^ q := by positivity
  have hF0 : (0 : ℝ) ≤ (1 / (r.factorial : ℝ)) ^ q := by positivity
  have hG0 : (0 : ℝ) ≤ (1 / τ ^ 2) ^ q := by positivity
  have hX : (k : ℝ) ^ q * (1 / (r.factorial : ℝ)) ^ q * (1 / τ ^ 2) ^ q
      ≤ (k : ℝ) ^ 8 * 1 * max 1 (1 / τ ^ 16) :=
    mul_le_mul (mul_le_mul hK hF hF0 (by positivity)) hG hG0 (by positivity)
  calc h ^ (2 * (q * r)) * ((k : ℝ) ^ q * (1 / (r.factorial : ℝ)) ^ q * (1 / τ ^ 2) ^ q)
      ≤ h ^ 28 * ((k : ℝ) ^ 8 * 1 * max 1 (1 / τ ^ 16)) := mul_le_mul hH hX (by positivity) (by positivity)
    _ = (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16) := by ring

theorem sqEps_low_le {C N h τ : ℝ} (hC : 0 ≤ C) (hN : 0 < N) (hh : 1 ≤ h) (hτ : 0 < τ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∑ r ∈ Icc 1 (min k 7), C * h ^ (2 * (qExp r * r)) / N * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ qExp r ≤
      C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16)) := by
  have hB0 : 0 ≤ C / N * ((k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16)) := by
    have : (0 : ℝ) ≤ max 1 (1 / τ ^ 16) := le_trans zero_le_one (le_max_left _ _)
    have hk8 : (0 : ℝ) ≤ (k : ℝ) ^ 8 := by positivity
    have hh28 : (0 : ℝ) ≤ h ^ 28 := pow_nonneg (le_trans zero_le_one hh) _
    exact mul_nonneg (div_nonneg hC hN.le) (mul_nonneg (mul_nonneg hk8 hh28) this)
  have hcard : ((Icc 1 (min k 7)).card : ℝ) ≤ 7 := by
    rw [Nat.card_Icc]
    have : min k 7 ≤ 7 := min_le_right _ _
    exact_mod_cast (by omega : min k 7 + 1 - 1 ≤ 7)
  calc ∑ r ∈ Icc 1 (min k 7), C * h ^ (2 * (qExp r * r)) / N * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ qExp r
      ≤ (Icc 1 (min k 7)).card • (C / N * ((k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16))) := by
        apply Finset.sum_le_card_nsmul
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hr7 : r ≤ 7 := le_trans hr.2 (min_le_right _ _)
        exact sqEps_low_term hC hN hh hτ hk hr.1 hr7
    _ = ((Icc 1 (min k 7)).card : ℝ) * (C / N * ((k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16))) :=
        nsmul_eq_mul _ _
    _ ≤ 7 * (C / N * ((k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16))) :=
        mul_le_mul_of_nonneg_right hcard hB0
    _ = C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16)) := by ring

end GwExponent.Algebra
