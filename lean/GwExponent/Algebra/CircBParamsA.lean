-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDefs
import GwExponent.Algebra.CircJBounds

/-!
# Order facts at the critical window for `η < 1/2` (package `CircBParamsA`)

For fixed `a > 1/2`, `0 < η < 1/2` and all large `m` (`h = hPow a m`, `J = J_crit`, `D_max = ⌊(1 + η) J⌋`):
`25 ≤ J`, `J ≤ h²`, `J - 1 ≤ D_max`, `2 D_max + 54 ≤ 3 (J - 1)` (Lemma X's gap condition on the whole window; this is
CANCEL's `η ≤ 1/2 - 30/J`, which holds for large `m` because `J → ∞`), and `D_max² ≤ m³` (Lemma X's `n ≥ (d_a+d_b)²`).
Source: CANCEL.md sect. 3 Thm B ("`j ≥ J ≥ (2/3)(1 + η) J + 18 ≥ 2D/3 + 18` (this uses `η ≤ 1/2 - 30/J`)").

Proof plan.
1. `Jcrit_bounds` (CircJBounds) with `K = max 25 (⌈60 / (1 - 2η)⌉₊ + 1)` and `δ = 1`: `K ≤ J ≤ L = log m³`.
2. `J ≤ h²`: `J ≤ L ≤ L^{2a} = h²` for `L ≥ 1` (as in `circ_params` step 1: `hPow`, `Real.rpow_natCast`,
   `← Real.rpow_mul`, `Real.rpow_le_rpow_of_exponent_le`). `L ≥ 1` for `m ≥ 2` (`Real.log` of `8 > e`).
3. `J - 1 ≤ ⌊(1+η) J⌋₊`: `Nat.le_floor`, `(J : ℝ) ≤ (1 + η) J`.
4. `2 D_max + 54 ≤ 3 (J - 1)`: `D_max ≤ (1+η) J` (`Nat.floor_le`), so it suffices that `(1 - 2η) J ≥ 57`, true since
   `J ≥ 60/(1 - 2η)` (`Nat.le_ceil`, `div_le_iff₀`); cast to `ℕ` with `Nat.cast_le` and `omega`-free real arithmetic
   (`linarith` after `push_cast`, `J ≥ 1`).
5. `D_max² ≤ m³`: `D_max ≤ 2J ≤ 2L = 6 log m ≤ 6 √m` (`Real.log_le_sub_one_of_pos`-type bound
   `log m ≤ √m`, e.g. `Real.log_le_rpow_div` or `Real.add_one_le_exp`), so `D_max² ≤ 36 m ≤ m³` for `m ≥ 6`.
6. `N0 = max (thresholds) 6`.
-/

open Finset

namespace GwExponent.Algebra

theorem circB_params_order {a η : ℝ} (ha : 1 / 2 < a) (hη : 0 < η) (hη2 : η < 1 / 2) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      25 ≤ Jcrit m (hPow a m) ∧ (Jcrit m (hPow a m) : ℝ) ≤ hPow a m ^ 2 ∧
      Jcrit m (hPow a m) - 1 ≤ jTop η (Jcrit m (hPow a m)) ∧
      2 * jTop η (Jcrit m (hPow a m)) + 54 ≤ 3 * (Jcrit m (hPow a m) - 1) ∧
      (jTop η (Jcrit m (hPow a m)) : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
  have h12 : (0 : ℝ) < 1 - 2 * η := by linarith
  obtain ⟨N1, hN1⟩ := Jcrit_bounds ha (max 25 (⌈60 / (1 - 2 * η)⌉₊ + 1)) one_pos
  refine ⟨max N1 36, fun m hm => ?_⟩
  have hmN1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hm36 : 36 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨hKJ, hJL'⟩ := hN1 m hmN1
  have hm36R : (36 : ℝ) ≤ m := by exact_mod_cast hm36
  have hm0 : (0 : ℝ) < m := by linarith
  have hLeq : Real.log ((m : ℝ) ^ 3) = 3 * Real.log m := by
    rw [Real.log_pow]; norm_num
  set L : ℝ := Real.log ((m : ℝ) ^ 3) with hLdef
  set J := Jcrit m (hPow a m) with hJdef
  -- lower bound 25 and the window facts
  have hJ25 : 25 ≤ J := le_trans (le_max_left _ _) hKJ
  have hJ1 : 1 ≤ J := by omega
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJ25R : (25 : ℝ) ≤ J := by exact_mod_cast hJ25
  have hJL : (J : ℝ) ≤ L := by linarith
  have hL1R : (1 : ℝ) ≤ L := by linarith
  -- J ≤ h²
  have hh : hPow a m = L ^ a := rfl
  have hsq : (hPow a m) ^ 2 = L ^ (2 * a) := by
    have hL0 : 0 ≤ L := by linarith
    rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    congr 1
    push_cast
    ring
  have hJh : (J : ℝ) ≤ hPow a m ^ 2 := by
    rw [hsq]
    have h1 : L ^ (1 : ℝ) ≤ L ^ (2 * a) := Real.rpow_le_rpow_of_exponent_le hL1R (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  -- the top of the window D = ⌊(1 + η) J⌋
  have hjTopJ : J ≤ jTop η J := by
    unfold jTop
    exact Nat.le_floor (le_mul_of_one_le_left hJpos.le (by linarith))
  have hD_le : (jTop η J : ℝ) ≤ (1 + η) * J := by
    unfold jTop
    exact Nat.floor_le (mul_nonneg (by linarith) hJpos.le)
  -- J ≥ 60 / (1 - 2η), from the choice of the threshold
  have hJ60 : 60 ≤ (J : ℝ) * (1 - 2 * η) := by
    have hc : 60 / (1 - 2 * η) ≤ (⌈60 / (1 - 2 * η)⌉₊ : ℝ) := Nat.le_ceil _
    have hKc' : ⌈60 / (1 - 2 * η)⌉₊ + 1 ≤ J := le_trans (le_max_right _ _) hKJ
    have hKc : ((⌈60 / (1 - 2 * η)⌉₊ : ℕ) : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast hKc'
    have h60 : 60 / (1 - 2 * η) ≤ (J : ℝ) := by linarith
    exact (div_le_iff₀ h12).1 h60
  have hJm : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub hJ1, Nat.cast_one]
  refine ⟨hJ25, hJh, by omega, ?_, ?_⟩
  · -- 2 D + 54 ≤ 3 (J - 1), i.e. (1 - 2η) J ≥ 57
    have hcast : 2 * (jTop η J : ℝ) + 54 ≤ 3 * ((J - 1 : ℕ) : ℝ) := by
      rw [hJm]
      linarith [hD_le, hJ60]
    exact_mod_cast hcast
  · -- D² ≤ m³ via D ≤ 2J ≤ 2L = 6 log m ≤ 6 m
    have h2 : (1 + η) * (J : ℝ) ≤ 2 * J :=
      mul_le_mul_of_nonneg_right (by linarith) hJpos.le
    have hDle : (jTop η J : ℝ) ≤ 6 * Real.log m := by
      linarith [hD_le, hJL, hLeq]
    have hlogm : Real.log m ≤ m := by
      have := Real.log_le_sub_one_of_pos hm0
      linarith
    have hD0 : (0 : ℝ) ≤ jTop η J := Nat.cast_nonneg _
    have hDm : (jTop η J : ℝ) ≤ 6 * m := by linarith
    have hsq6 : (jTop η J : ℝ) ^ 2 ≤ (6 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ hD0 hDm 2
    have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
    nlinarith [hsq6, mul_le_mul_of_nonneg_right hm36R hm2]

end GwExponent.Algebra
