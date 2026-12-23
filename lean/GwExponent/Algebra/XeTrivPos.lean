-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeDefs

/-!
# The unconditional bound is positive for large `m` (package `XeTrivPos`)

Statements.
* `hPow_sq_eq a m hm`: for `m ≥ 2`, `hPow a m ^ 2 = (log m³)^(2a)` (real power) and `0 < hPow a m`.
* `trivLB_pos a hc`: for every real `a` and `c > 0` there is `N0` with `0 < trivLB m (hPow a m) c` for all `m ≥ N0`,
  i.e. `m³ log(1 + c²) > 2 (log m³)^(2a)`.

Purpose: non-vacuity of the transfer theorem (`XeMain.xe_transfer_nonvacuous`): the open hypothesis `SpreadLB` holds
at the positive bound `trivLB` (`XeTrivial.spreadLB_triv`), so it is satisfiable at a non-trivial bound.

Proof plan.
* `hPow_sq_eq`: `L = log(m³) > 0` (`Real.log_pos`, `1 < m³` from `m ≥ 2`); `hPow a m = L^a`
  (`unfold hPow`); `(L^a)^2 = L^(a*2)` (`← Real.rpow_natCast`, `← Real.rpow_mul hL.le`, `ring_nf`);
  positivity `Real.rpow_pos_of_pos`.
* `trivLB_pos`: `κ := log(1 + c²) > 0` (`Real.log_pos`, `1 < 1 + c²`).
  `(isLittleO_log_rpow_rpow_atTop (2 * a) one_pos).bound (by positivity : 0 < κ / 4)` gives, via
  `Filter.eventually_atTop`, `X` with `‖log x ^ (2a)‖ ≤ κ/4 · ‖x ^ (1:ℝ)‖` for `x ≥ X`.
  `N0 = ⌈X⌉₊ + 2`. For `m ≥ N0`: `x = m³ ≥ m ≥ X` (`Nat.le_ceil`, `le_self_pow₀`), `x ≥ 8 > 0`;
  norms are the values (`Real.norm_of_nonneg`, `Real.rpow_nonneg`, `Real.rpow_one`), so
  `(log m³)^(2a) ≤ κ m³/4`. With `hPow_sq_eq`: `h² = (log m³)^(2a) > 0` and `2h² ≤ κ m³/2 < κ m³`, so
  `m³ κ/(2h²) > 1` (`lt_div_iff₀`), `trivLB > 0` (`unfold trivLB; linarith`).
  Mathlib name check: `isLittleO_log_rpow_rpow_atTop` (Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics);
  if its form differs, `isLittleO_log_rpow_atTop` or `tendsto_log_rpow_div...` give the same inequality.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem hPow_sq_eq (a : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    hPow a m ^ 2 = Real.log ((m : ℝ) ^ 3) ^ (2 * a) ∧ 0 < hPow a m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 < Real.log ((m : ℝ) ^ 3) :=
    Real.log_pos (by nlinarith [sq_nonneg (m : ℝ)])
  have h1 : hPow a m = Real.log ((m : ℝ) ^ 3) ^ a := by unfold hPow; rfl
  refine ⟨?_, ?_⟩
  · rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  · rw [h1]; exact Real.rpow_pos_of_pos hL a

theorem trivLB_pos (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → 0 < trivLB m (hPow a m) c := by
  set κ := Real.log (1 + c ^ 2) with hκ
  have hκpos : 0 < κ := Real.log_pos (by nlinarith [sq_pos_of_pos hc])
  have hb := (isLittleO_log_rpow_rpow_atTop (s := 1) (2 * a) one_pos).bound
    (by positivity : 0 < κ / 4)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hb
  refine ⟨⌈X⌉₊ + 2, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := by omega
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hXm : X ≤ (m : ℝ) := by
    have : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have : ((⌈X⌉₊ + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at this
    linarith
  have hx : X ≤ (m : ℝ) ^ 3 := le_trans hXm (le_self_pow₀ (by linarith) (by norm_num))
  have hx8 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hLpos : 0 < Real.log ((m : ℝ) ^ 3) :=
    Real.log_pos (by nlinarith [sq_nonneg (m : ℝ)])
  obtain ⟨hsq, hpos⟩ := hPow_sq_eq a m hm2
  have hbd := hX _ hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx8.le _), Real.rpow_one] at hbd
  have hhpos : 0 < hPow a m ^ 2 := by positivity
  unfold trivLB
  rw [hsq] at hhpos ⊢
  have h3 : 1 < (m : ℝ) ^ 3 * κ / (2 * Real.log ((m : ℝ) ^ 3) ^ (2 * a)) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  linarith

end GwExponent.Algebra
