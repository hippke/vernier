-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuGWResp
import GwExponent.Algebra.YuPhaseSum
import GwExponent.Algebra.YuMismatch
import GwExponent.Algebra.YuGrid

/-!
# Part Yu, package `YuSignalLB`: every source in the box is seen by some gate with response `≥ κT/(8√2 D²)`

Source: THEOREM.md sect. 8 ("the signal noncentrality is at least a positive multiple of T/D²").
Samples `tⱼ` in the centred interval `|tⱼ| ≤ T/2`, at least `BT/2` of them (`B T ≤ 2n`); any threshold `b ≥ 0`.

Statement.
* `yu_signal_lb`.

Proof plan.
* `yu_grid_near lo hi hT lam hlam` gives `k` with `Δ = lam - yuPoint lo hi T k` inside the cell.
* For every `j`: `|2π dot3 Δ (cubicp (t j))| ≤ 1` by `yu_phase_mismatch hT (ht j) Δ`.
* `yu_phase_sum` with `x j = dot3 Δ (cubicp (t j))`: `‖Σ‖ ≥ n/2`, so `‖Σ‖² ≥ n²/4` (`pow_le_pow_left₀`).
* `yu_gw_response` (the bank gate is `yuGate U hU hn t (yuPoint lo hi T k) b hb`, `rfl`):
  `ν = κ/(√2 n D² B) ‖Σ‖² ≥ κ/(√2 n D² B) · n²/4 = κ n /(4√2 D² B) ≥ κ T/(8√2 D²)`, the last step from `B T ≤ 2n`
  (`div_le_div_iff₀`, `mul_le_mul_of_nonneg_left`, positivity of `√2`, `D²`, `B`, `n`; `nlinarith`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

variable {n d : ℕ}

theorem yu_signal_lb (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (hn : 0 < n) (t : Fin n → ℝ) (lo hi : ℝ × ℝ × ℝ) {T B D κ b : ℝ} (hb : 0 ≤ b) (hT : 0 < T)
    (hB : 0 < B) (hD : 0 < D) (hκ : 0 ≤ κ) (ht : ∀ j, |t j| ≤ T / 2) (hnB : B * T ≤ 2 * n)
    (lam : ℝ × ℝ × ℝ) (hlam : lam ∈ Set.Icc lo hi) :
    ∃ k : yuIdx lo hi T, κ * T / (8 * Real.sqrt 2 * D ^ 2) ≤
      response (yuBank U hU hn t lo hi T b hb k) (gwSignal U t B D κ lam) := by
  obtain ⟨k, h1, h2, h3⟩ := yu_grid_near lo hi hT lam hlam
  refine ⟨k, ?_⟩
  -- response of the gate of the nearest grid point (the bank gate is `yuGate` at `yuPoint lo hi T k`)
  have hresp : response (yuBank U hU hn t lo hi T b hb k) (gwSignal U t B D κ lam) =
      κ / (Real.sqrt 2 * n * D ^ 2 * B) *
        ‖∑ j, Complex.exp (2 * Real.pi * Complex.I *
          (dot3 (lam - yuPoint lo hi T k) (cubicp (t j)) : ℂ))‖ ^ 2 :=
    yu_gw_response U hU hn t hB hD hκ (yuPoint lo hi T k) lam b hb
  -- all phases are at most `1` in absolute value after the factor `2π`
  have hx : ∀ j, |2 * Real.pi * dot3 (lam - yuPoint lo hi T k) (cubicp (t j))| ≤ 1 :=
    fun j => yu_phase_mismatch hT (ht j) _ h1 h2 h3
  -- hence the phasor sum has modulus at least `n/2`
  have hsum : (n : ℝ) / 2 ≤ ‖∑ j, Complex.exp (2 * Real.pi * Complex.I *
      (dot3 (lam - yuPoint lo hi T k) (cubicp (t j)) : ℂ))‖ :=
    yu_phase_sum (fun j => dot3 (lam - yuPoint lo hi T k) (cubicp (t j))) hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : ((n : ℝ) / 2) ^ 2 ≤ ‖∑ j, Complex.exp (2 * Real.pi * Complex.I *
      (dot3 (lam - yuPoint lo hi T k) (cubicp (t j)) : ℂ))‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  rw [hresp]
  have hpos1 : 0 < Real.sqrt 2 * n * D ^ 2 * B :=
    mul_pos (mul_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) hn') (pow_pos hD 2)) hB
  have hpos2 : 0 < 8 * Real.sqrt 2 * D ^ 2 :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))) (pow_pos hD 2)
  have hkey : κ * T * (Real.sqrt 2 * n * D ^ 2 * B) ≤
      κ * ‖∑ j, Complex.exp (2 * Real.pi * Complex.I *
        (dot3 (lam - yuPoint lo hi T k) (cubicp (t j)) : ℂ))‖ ^ 2 * (8 * Real.sqrt 2 * D ^ 2) := by
    have hc : 0 ≤ κ * (8 * Real.sqrt 2 * D ^ 2) := mul_nonneg hκ hpos2.le
    have hstep1 : κ * ((n : ℝ) / 2) ^ 2 * (8 * Real.sqrt 2 * D ^ 2) ≤
        κ * ‖∑ j, Complex.exp (2 * Real.pi * Complex.I *
          (dot3 (lam - yuPoint lo hi T k) (cubicp (t j)) : ℂ))‖ ^ 2 * (8 * Real.sqrt 2 * D ^ 2) := by
      have := mul_le_mul_of_nonneg_left hM hc
      nlinarith
    have hstep2 : κ * T * (Real.sqrt 2 * n * D ^ 2 * B) ≤
        κ * ((n : ℝ) / 2) ^ 2 * (8 * Real.sqrt 2 * D ^ 2) := by
      have hTB : B * T ≤ 2 * n := hnB
      have hq : 0 ≤ κ * Real.sqrt 2 * n * D ^ 2 := by positivity
      calc κ * T * (Real.sqrt 2 * n * D ^ 2 * B)
          = (κ * Real.sqrt 2 * n * D ^ 2) * (B * T) := by ring
        _ ≤ (κ * Real.sqrt 2 * n * D ^ 2) * (2 * n) := mul_le_mul_of_nonneg_left hTB hq
        _ = κ * ((n : ℝ) / 2) ^ 2 * (8 * Real.sqrt 2 * D ^ 2) := by ring
    linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos2 hpos1]
  linarith [hkey]

end GwExponent.Algebra
