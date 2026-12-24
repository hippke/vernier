-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbCdfAlg`: rescaling c-space volumes to the normalised form of `bccCdfLb`

Statements:
* `tb_capVol_scale`: `capVol (R r) (R d) = R³ capVol r d` for `R ≥ 0`;
* `tb_cdf_alg`: for `t ≥ 0`, with `ρ_c = √(5t/4)` (c-space radius; covering radius `R = √5/2`, square faces at
  distance 1, hexagonal faces at `√3/2`, cell volume 4),
  `(4π/3 ρ_c³ - 6 capVol ρ_c 1 - 8 capVol ρ_c (√3/2)) / 4`
  equals the normalised expression inside `bccCdfLb t`:
  `(4π/3 √t³ - 8 capVol √t √(3/5) - 6 capVol √t (2/√5)) / (32/(5√5))` (with `max t 0 = t`).

Proof plan.
1. `tb_capVol_scale`: `unfold capVol`; `R r - R d = R (r - d)` and `max 0 (R x) = R max 0 x` for `R ≥ 0`
   (`max_mul_of_nonneg` / `mul_max_of_nonneg` with `mul_zero`); `ring`.
2. `tb_cdf_alg`: `max_eq_left ht0`; put `R := √5/2`, `s := √t`. Facts: `√(5/4 · t) = R s` (`Real.sqrt_mul'`,
   `Real.sqrt_div'`, `Real.sqrt_four`-style `√4 = 2` via `Real.sqrt_eq_iff`/`show (4:ℝ) = 2^2`), `1 = R (2/√5)`,
   `√3/2 = R √(3/5)` (`Real.sqrt_div'`, `field_simp`, `Real.sq_sqrt`, `Real.sqrt_mul_self`), `√5 > 0`. Rewrite the
   three `capVol` terms with `tb_capVol_scale R`, factor `R³`, and use `R³ / 4 = 1 / (32/(5√5))`
   (`R³ = 5√5/8`: `(√5)³ = 5 √5` from `Real.sq_sqrt`). Close with `field_simp` then `ring_nf` and
   `Real.sq_sqrt`/`Real.sqrt_nonneg` rewriting (`nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]` if needed).
   Numerically checked (identity holds to 50 digits at t = 0.3, 0.7, 0.95).
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_capVol_scale (R r d : ℝ) (hR : 0 ≤ R) : capVol (R * r) (R * d) = R ^ 3 * capVol r d := by
  unfold capVol
  have h : max 0 (R * r - R * d) = R * max 0 (r - d) := by
    rw [← mul_sub, ← mul_zero R, ← mul_max_of_nonneg _ _ hR, mul_zero]
  rw [h]
  ring

theorem tb_cdf_alg (t : ℝ) (ht0 : 0 ≤ t) :
    (4 * π / 3 * Real.sqrt (5 / 4 * t) ^ 3 - 6 * capVol (Real.sqrt (5 / 4 * t)) 1
        - 8 * capVol (Real.sqrt (5 / 4 * t)) (Real.sqrt 3 / 2)) / 4 =
      (4 * π / 3 * Real.sqrt (max t 0) ^ 3 - 8 * capVol (Real.sqrt (max t 0)) (Real.sqrt (3 / 5))
        - 6 * capVol (Real.sqrt (max t 0)) (2 / Real.sqrt 5)) / (32 / (5 * Real.sqrt 5)) := by
  rw [max_eq_left ht0]
  have h5 : (0:ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (0:ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  set R : ℝ := Real.sqrt 5 / 2 with hRdef
  have hR : 0 ≤ R := by positivity
  set s : ℝ := Real.sqrt t with hs
  have e1 : Real.sqrt (5 / 4 * t) = R * s := by
    have : Real.sqrt (5 / 4) = R := by
      rw [Real.sqrt_div (by norm_num)]
      have : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [this]
    rw [Real.sqrt_mul (by norm_num), this]
  have e2 : (1:ℝ) = R * (2 / Real.sqrt 5) := by
    rw [hRdef]; field_simp
  have e3 : Real.sqrt 3 / 2 = R * Real.sqrt (3 / 5) := by
    rw [Real.sqrt_div (by norm_num), hRdef]
    field_simp
  rw [e1, e3]
  rw [show capVol (R * s) 1 = capVol (R * s) (R * (2 / Real.sqrt 5)) by rw [← e2]]
  rw [tb_capVol_scale R _ _ hR, tb_capVol_scale R _ _ hR]
  have hR3 : R ^ 3 = 5 * Real.sqrt 5 / 8 := by
    rw [hRdef]
    have : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5sq]
    calc (Real.sqrt 5 / 2) ^ 3 = Real.sqrt 5 ^ 3 / 8 := by ring
      _ = _ := by rw [this]
  have hmul : (R * s) ^ 3 = R ^ 3 * s ^ 3 := by ring
  rw [hmul, hR3]
  field_simp
  ring

end GwPaper.Ct
