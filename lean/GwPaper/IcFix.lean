-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: fixed-point primitives (exponentials at scale `2^512`, the checked square root)

Package `IcFix`. Statements:
* `ic_exp_El`: `icEl / 2^512 ≤ exp(-2^-40)`.
* `ic_expDn_sound`: `icExpDn a B / 2^512 ≤ exp(-a/B)`.
* `ic_expUp_sound`: `exp(-a/B) ≤ icExpUp a B / 2^512`.
* `ic_e2_sound`: `exp(-2(a/B)) ≤ icE2 a B / 2^512`.
* `ic_sqrtUp_spec`, `ic_sqrt_le_sqrtUp`: `U ≤ r²` and `√U ≤ r` for `r = icSqrtUp U`.

## Proof plan
* `ic_exp_El`: copy `GwQ9.exp_El` (GwQ9/Node.lean): `Real.add_one_le_exp (-(1/2^40))`, then
  `GwQ5.sP_eq` (`(sP : ℝ) = 2^512`); unfold `icEl`; the cast of `Nat.sub`/`Nat.div` of powers of two:
  `GwQ5.sP = 2^512` as naturals (`unfold GwQ5.sP; rw [Nat.pow_eq]`), so `icEl = 2^512 - 2^472` (`norm_num`),
  then `Nat.cast_sub` and `norm_num`.
* `ic_expDn_sound`: exactly the `hx` block of `GwQ9.node_sound` (GwQ9/Node.lean, "the starting value") with
  `sX` replaced by `GwQ5.sP`, `El` by `icEl`, `exp_El` by `ic_exp_El`, `μ` by `a/B`: put `m = a·2^40/B + 1`;
  `a/B ≤ m/2^40` from `GwQ9.le_div_succ`; `GwQ9.powDown_sound GwQ5.sP_pos 64 icEl m GwQ5.sP (σ := 1/2^40) (z := 1)`;
  finish with `Real.exp_le_exp`.
* `ic_expUp_sound`: the `hx` block of `GwQ5.node_soundG` (GwQ5/Node.lean) with `μ = a/B`:
  `m = a·2^28/B`, `m/2^28 ≤ a/B` (`GwQ5.div_le_div'`), `GwQ5.powUp_sound GwQ5.sP_pos 40 GwQ5.Ed m GwQ5.sP
  (σ := 1/2^28) (z := 1) … GwQ5.exp_delta (by rw [div_self])`.
* `ic_e2_sound`: `exp(-2x) = exp(-x)·exp(-x)` (`← Real.exp_add`), `mul_le_mul` with `ic_expUp_sound` twice,
  `(u/s)(u/s) = (u·u)/s/s ≤ (u·u/s + 1)/s` (`GwQ5.le_div_succ`), as in the proof of `GwQ5.powUp_sound`.
* `ic_sqrtUp_spec`: unfold `icSqrtUp`; `cases h : Nat.ble U (r*r)`; `true`: `Nat.le_of_ble_eq_true`;
  `false`: `U ≤ (U+1)*(U+1)` by `nlinarith`.
* `ic_sqrt_le_sqrtUp`: `Real.sqrt_le_sqrt` of the cast of `ic_sqrtUp_spec`, then `Real.sqrt_mul_self`.
-/

open Real

set_option exponentiation.threshold 2048

namespace GwPaper.Ik

/-- `icEl = 2^512 - 2^472`, so `icEl / 2^512 = 1 - 2^-40`. -/
private lemma icEl_eq : icEl = 2 ^ 512 - 2 ^ 472 := by
  unfold icEl GwQ5.sP
  decide +kernel

theorem ic_exp_El : (icEl : ℝ) / (GwQ5.sP : ℝ) ≤ Real.exp (-(1 / 2 ^ 40 : ℝ)) := by
  have h := Real.add_one_le_exp (-(1 / 2 ^ 40 : ℝ))
  refine le_trans (le_of_eq ?_) h
  rw [GwQ5.sP_eq, icEl_eq, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by norm_num))]
  push_cast
  norm_num

theorem ic_expDn_sound (a B : ℕ) (hB : 0 < B) :
    (icExpDn a B : ℝ) / (GwQ5.sP : ℝ) ≤ Real.exp (-((a : ℝ) / B)) := by
  have hs' : (0 : ℝ) < (GwQ5.sP : ℝ) := by exact_mod_cast GwQ5.sP_pos
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hdm : (a : ℝ) / B ≤ (1 / 2 ^ 40 : ℝ) * ((a * 2 ^ 40 / B + 1 : ℕ) : ℝ) := by
    have h1 : ((a * 2 ^ 40 : ℕ) : ℝ) / (B : ℝ) ≤ ((a * 2 ^ 40 / B + 1 : ℕ) : ℝ) :=
      GwQ9.le_div_succ _ _ hB
    calc (a : ℝ) / B = (1 / 2 ^ 40 : ℝ) * (((a * 2 ^ 40 : ℕ) : ℝ) / (B : ℝ)) := by
          push_cast; ring
      _ ≤ (1 / 2 ^ 40 : ℝ) * ((a * 2 ^ 40 / B + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have key := GwQ9.powDown_sound GwQ5.sP_pos 64 icEl (a * 2 ^ 40 / B + 1) GwQ5.sP
    (σ := 1 / 2 ^ 40) (z := 1) (by positivity) (by norm_num) ic_exp_El
    (by rw [div_self hs'.ne'])
  unfold icExpDn
  calc (GwQ9.powDown GwQ5.sP 64 icEl (a * 2 ^ 40 / B + 1) GwQ5.sP : ℝ) / (GwQ5.sP : ℝ)
      ≤ 1 * Real.exp (-(1 / 2 ^ 40 * ((a * 2 ^ 40 / B + 1 : ℕ) : ℝ))) := key
    _ = Real.exp (-(1 / 2 ^ 40 * ((a * 2 ^ 40 / B + 1 : ℕ) : ℝ))) := one_mul _
    _ ≤ Real.exp (-((a : ℝ) / B)) := Real.exp_le_exp.2 (by linarith)

theorem ic_expUp_sound (a B : ℕ) (hB : 0 < B) :
    Real.exp (-((a : ℝ) / B)) ≤ (icExpUp a B : ℝ) / (GwQ5.sP : ℝ) := by
  have hs' : (0 : ℝ) < (GwQ5.sP : ℝ) := by exact_mod_cast GwQ5.sP_pos
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hdm : (1 / 2 ^ 28 : ℝ) * ((a * 2 ^ 28 / B : ℕ) : ℝ) ≤ (a : ℝ) / B := by
    have h1 : ((a * 2 ^ 28 / B : ℕ) : ℝ) ≤ ((a * 2 ^ 28 : ℕ) : ℝ) / (B : ℝ) :=
      GwQ5.div_le_div' _ _
    calc (1 / 2 ^ 28 : ℝ) * ((a * 2 ^ 28 / B : ℕ) : ℝ)
        ≤ (1 / 2 ^ 28 : ℝ) * (((a * 2 ^ 28 : ℕ) : ℝ) / (B : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (a : ℝ) / B := by push_cast; field_simp; ring
  have key := GwQ5.powUp_sound GwQ5.sP_pos 40 GwQ5.Ed (a * 2 ^ 28 / B) GwQ5.sP
    (σ := 1 / 2 ^ 28) (z := 1) (by positivity) (by norm_num) GwQ5.exp_delta
    (by rw [div_self hs'.ne'])
  unfold icExpUp
  calc Real.exp (-((a : ℝ) / B)) ≤ Real.exp (-(1 / 2 ^ 28 * ((a * 2 ^ 28 / B : ℕ) : ℝ))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 1 * Real.exp (-(1 / 2 ^ 28 * ((a * 2 ^ 28 / B : ℕ) : ℝ))) := (one_mul _).symm
    _ ≤ (GwQ5.powUp GwQ5.sP 40 GwQ5.Ed (a * 2 ^ 28 / B) GwQ5.sP : ℝ) / (GwQ5.sP : ℝ) := key

theorem ic_e2_sound (a B : ℕ) (hB : 0 < B) :
    Real.exp (-(2 * ((a : ℝ) / B))) ≤ (icE2 a B : ℝ) / (GwQ5.sP : ℝ) := by
  have hs' : (0 : ℝ) < (GwQ5.sP : ℝ) := by exact_mod_cast GwQ5.sP_pos
  have hu := ic_expUp_sound a B hB
  have e2 : Real.exp (-(2 * ((a : ℝ) / B))) =
      Real.exp (-((a : ℝ) / B)) * Real.exp (-((a : ℝ) / B)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : ((icExpUp a B : ℕ) : ℝ) * ((icExpUp a B : ℕ) : ℝ) / (GwQ5.sP : ℝ) ≤
      ((icExpUp a B * icExpUp a B / GwQ5.sP + 1 : ℕ) : ℝ) := by
    have := GwQ5.le_div_succ (icExpUp a B * icExpUp a B) GwQ5.sP GwQ5.sP_pos
    push_cast at this ⊢
    exact this
  unfold icE2
  calc Real.exp (-(2 * ((a : ℝ) / B)))
      = Real.exp (-((a : ℝ) / B)) * Real.exp (-((a : ℝ) / B)) := e2
    _ ≤ ((icExpUp a B : ℝ) / (GwQ5.sP : ℝ)) * ((icExpUp a B : ℝ) / (GwQ5.sP : ℝ)) :=
        mul_le_mul hu hu (Real.exp_pos _).le (by positivity)
    _ = ((icExpUp a B : ℝ) * (icExpUp a B : ℝ)) / (GwQ5.sP : ℝ) / (GwQ5.sP : ℝ) := by ring
    _ ≤ ((icExpUp a B * icExpUp a B / GwQ5.sP + 1 : ℕ) : ℝ) / (GwQ5.sP : ℝ) :=
        div_le_div_of_nonneg_right h1 hs'.le

theorem ic_sqrtUp_spec (U : ℕ) : U ≤ icSqrtUp U * icSqrtUp U := by
  dsimp only [icSqrtUp]
  generalize Nat.succ (icNewton U 300 (Nat.succ U)) = r
  cases hb : Nat.ble U (r * r)
  · simp only [Bool.cond_false]
    nlinarith
  · simp only [Bool.cond_true]
    exact Nat.le_of_ble_eq_true hb

theorem ic_sqrt_le_sqrtUp (U : ℕ) : Real.sqrt (U : ℝ) ≤ (icSqrtUp U : ℝ) := by
  have h : (U : ℝ) ≤ (icSqrtUp U : ℝ) * (icSqrtUp U : ℝ) := by
    exact_mod_cast ic_sqrtUp_spec U
  calc Real.sqrt (U : ℝ) ≤ Real.sqrt ((icSqrtUp U : ℝ) * (icSqrtUp U : ℝ)) :=
        Real.sqrt_le_sqrt h
    _ = (icSqrtUp U : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)

end GwPaper.Ik
