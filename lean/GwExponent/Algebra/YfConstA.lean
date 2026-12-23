-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfBasic
import GwExponent.Algebra.YtBasic

/-!
# Part Yf, package `YfConstA`: the relative pointwise error `yfErrE` is `O(L (1+T) / B²)`

Source: EXTENSION.md sect. D ("relative pairing error `O(T^{-3})`"; Ye architect's correction 7). Numerics:
`check_yf.py` (random tests of all inequalities of this file and `YfConstB`).

Statements (`L ≥ 1`, `T ≥ 0`, `8 L (1+T)² ≤ B`; `δ = ytDelta L (2T) B = 2π L ((1+2T) m₂/B² + m₃/B³)`):
* `yf_delta_bounds`: `0 ≤ δ`, `δ ≤ yfDel1 = π (m₂+m₃)/16`, `δ ≤ 4π (m₂+m₃) · L(1+T)/B²`.
* `yf_exp_sub_one_le`: `exp x - 1 ≤ x exp x` for `x ≥ 0`.
* `yfErrE_nonneg`: `0 ≤ yfErrE k L T B`.
* `yf_errE_le`: `yfErrE k L T B ≤ yfC2 k · L(1+T)/B²`.

Plan.
* Facts: `1 ≤ B` (`B ≥ 8`), `0 < B`, `B² ≥ 64 L² (1+T)⁴` (`pow_le_pow_left₀` on the guard), hence
  `L (1+T) / B² ≤ 1/64` (`div_le_iff₀`, `nlinarith` with `L(1+T) ≥ 1`, `L (1+T)³ ≥ 1`).
* `yf_delta_bounds`: `ytDelta_nonneg` (Yt) or `positivity` with `ytMom_nonneg`; `m₃ / B³ ≤ m₃ / B²`
  (`div_le_div_of_nonneg_left`, `B² ≤ B³`), `(1 + 2T) ≤ 2 (1 + T)`, so `δ ≤ 4π L (1+T) (m₂ + m₃) / B²`
  (`unfold ytDelta`, `gcongr`/`nlinarith`); then `≤ 4π (m₂+m₃)/64` by the fact above.
* `yf_exp_sub_one_le`: `Real.add_one_le_exp (-x)`: `1 - x ≤ exp(-x)`; multiply by `exp x > 0`
  (`Real.exp_neg`, `mul_inv_cancel₀`), `nlinarith [Real.exp_pos x]`.
* `yfErrE_nonneg`: `Real.one_le_exp (k δ ≥ 0)` (`Real.add_one_le_exp` or `Real.one_le_exp_iff`), the second summand by
  `positivity` (`ytMom_nonneg`).
* `yf_errE_le`: `exp (kδ) - 1 ≤ kδ exp(kδ) ≤ k δ exp (k yfDel1)` (`Real.exp_le_exp`, `mul_le_mul`) `≤ k exp(k yfDel1)
  4π(m₂+m₃) L(1+T)/B²`; second summand: `k m₀^{k-1} m₂ / B² ≤ k m₀^{k-1} m₂ · L(1+T)/B²` (`L (1+T) ≥ 1`,
  `le_mul_of_one_le_right`); unfold `yfC2`, `add_mul`, `add_le_add`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The guard `8 L (1+T)² ≤ B` gives `8 L (1+T) ≤ B`, hence `8 ≤ B`, `0 < B` and `64 L (1+T) ≤ B²`. -/
private lemma yfA_guard {L T B : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T) (hB : 8 * L * (1 + T) ^ 2 ≤ B) :
    8 ≤ B ∧ 64 * (L * (1 + T)) ≤ B ^ 2 ∧ 0 < B := by
  have hsq : 1 ≤ 1 + T := by linarith
  have hu : 1 ≤ L * (1 + T) := by nlinarith
  have hB8 : 8 * (L * (1 + T)) ≤ B := by nlinarith
  have h0 : 0 ≤ 8 * (L * (1 + T)) := by linarith
  refine ⟨by linarith, ?_, by linarith⟩
  nlinarith [mul_le_mul hB8 hB8 h0 (by linarith)]

/-- The ratio `L (1+T) / B²` is at most `1/64` under the guard. -/
private lemma yfA_ratio {L T B : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T) (hB : 8 * L * (1 + T) ^ 2 ≤ B) :
    L * (1 + T) / B ^ 2 ≤ 1 / 64 := by
  obtain ⟨-, h64, hB0⟩ := yfA_guard hL hT hB
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- `1 ≤ L (1+T)` under `1 ≤ L` and `0 ≤ T`. -/
private lemma yfA_u_ge {L T : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T) : 1 ≤ L * (1 + T) := by
  nlinarith

/-- Upper bound `ytDelta L (2T) B ≤ 4π (m₂+m₃) L(1+T)/B²` under the guard. -/
private lemma yfA_delta_le {L T B : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T) (hB : 8 * L * (1 + T) ^ 2 ≤ B) :
    ytDelta L (2 * T) B ≤ 4 * Real.pi * (ytMom 2 + ytMom 3) * (L * (1 + T) / B ^ 2) := by
  obtain ⟨hB8, -, hB0⟩ := yfA_guard hL hT hB
  have ha : 0 ≤ ytMom 2 := ytMom_nonneg 2
  have hc : 0 ≤ ytMom 3 := ytMom_nonneg 3
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hL0 : 0 ≤ L := by linarith
  have hB2 : 0 < B ^ 2 := by positivity
  have hB1 : 1 ≤ B := by linarith
  -- the cubic term is at most the quadratic one, times `1 / B ≤ 1`
  have hcub : ytMom 3 / B ^ 3 ≤ 2 * (1 + T) * ytMom 3 / B ^ 2 := by
    have e : ytMom 3 / B ^ 3 = (ytMom 3 / B ^ 2) / B := by
      field_simp
    rw [e]
    have h1 : (ytMom 3 / B ^ 2) / B ≤ ytMom 3 / B ^ 2 :=
      div_le_self (div_nonneg hc hB2.le) hB1
    have h2 : ytMom 3 / B ^ 2 ≤ 2 * (1 + T) * ytMom 3 / B ^ 2 := by
      gcongr
      nlinarith
    linarith
  have hquad : (1 + 2 * T) * ytMom 2 / B ^ 2 ≤ 2 * (1 + T) * ytMom 2 / B ^ 2 := by
    gcongr
    linarith
  unfold ytDelta
  have hsum : (1 + 2 * T) * ytMom 2 / B ^ 2 + ytMom 3 / B ^ 3
      ≤ 2 * (1 + T) * (ytMom 2 + ytMom 3) / B ^ 2 := by
    have e : 2 * (1 + T) * (ytMom 2 + ytMom 3) / B ^ 2
        = 2 * (1 + T) * ytMom 2 / B ^ 2 + 2 * (1 + T) * ytMom 3 / B ^ 2 := by
      ring
    rw [e]
    have h3 : 2 * (1 + T) * ytMom 3 / B ^ 2 ≥ 0 := by positivity
    linarith
  have hfin : 2 * Real.pi * L * ((1 + 2 * T) * ytMom 2 / B ^ 2 + ytMom 3 / B ^ 3)
      ≤ 2 * Real.pi * L * (2 * (1 + T) * (ytMom 2 + ytMom 3) / B ^ 2) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have e2 : 4 * Real.pi * (ytMom 2 + ytMom 3) * (L * (1 + T) / B ^ 2)
      = 2 * Real.pi * L * (2 * (1 + T) * (ytMom 2 + ytMom 3) / B ^ 2) := by
    ring
  rw [e2]
  exact hfin

theorem yf_delta_bounds {L T B : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T) (hB : 8 * L * (1 + T) ^ 2 ≤ B) :
    0 ≤ ytDelta L (2 * T) B ∧ ytDelta L (2 * T) B ≤ yfDel1 ∧
      ytDelta L (2 * T) B ≤ 4 * Real.pi * (ytMom 2 + ytMom 3) * (L * (1 + T) / B ^ 2) := by
  obtain ⟨hB8, -, hB0⟩ := yfA_guard hL hT hB
  have hδ0 : 0 ≤ ytDelta L (2 * T) B := ytDelta_nonneg (by linarith) (by linarith) hB0.le
  refine ⟨hδ0, ?_, yfA_delta_le hL hT hB⟩
  have hR := yfA_ratio hL hT hB
  have hS : 0 ≤ 4 * Real.pi * (ytMom 2 + ytMom 3) :=
    mul_nonneg (by positivity) (add_nonneg (ytMom_nonneg 2) (ytMom_nonneg 3))
  calc ytDelta L (2 * T) B ≤ 4 * Real.pi * (ytMom 2 + ytMom 3) * (L * (1 + T) / B ^ 2) :=
        yfA_delta_le hL hT hB
    _ ≤ 4 * Real.pi * (ytMom 2 + ytMom 3) * (1 / 64) := mul_le_mul_of_nonneg_left hR hS
    _ = yfDel1 := by unfold yfDel1; ring

theorem yf_exp_sub_one_le {x : ℝ} (hx : 0 ≤ x) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hpos := Real.exp_pos x
  have hmul : Real.exp x * (-x + 1) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left h hpos.le
  have hinv : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith

theorem yfErrE_nonneg (k : ℕ) {L T B : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T) (hB : 8 * L * (1 + T) ^ 2 ≤ B) :
    0 ≤ yfErrE k L T B := by
  obtain ⟨hB8, -, hB0⟩ := yfA_guard hL hT hB
  have hδ0 : 0 ≤ ytDelta L (2 * T) B := ytDelta_nonneg (by linarith) (by linarith) hB0.le
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 1 ≤ Real.exp (k * ytDelta L (2 * T) B) :=
    Real.one_le_exp (mul_nonneg hk hδ0)
  have h2 : 0 ≤ (k : ℝ) * ytMom 0 ^ (k - 1) * ytMom 2 / B ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hk (pow_nonneg (ytMom_nonneg 0) _)) (ytMom_nonneg 2))
      (sq_nonneg B)
  unfold yfErrE
  linarith

theorem yf_errE_le (k : ℕ) {L T B : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T) (hB : 8 * L * (1 + T) ^ 2 ≤ B) :
    yfErrE k L T B ≤ yfC2 k * (L * (1 + T) / B ^ 2) := by
  obtain ⟨hB8, -, hB0⟩ := yfA_guard hL hT hB
  have hu : 1 ≤ L * (1 + T) := yfA_u_ge hL hT
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hδ0 : 0 ≤ ytDelta L (2 * T) B := ytDelta_nonneg (by linarith) (by linarith) hB0.le
  have hδD : ytDelta L (2 * T) B ≤ yfDel1 := (yf_delta_bounds hL hT hB).2.1
  have hδ1 := yfA_delta_le hL hT hB
  have hS : 0 ≤ 4 * Real.pi * (ytMom 2 + ytMom 3) :=
    mul_nonneg (by positivity) (add_nonneg (ytMom_nonneg 2) (ytMom_nonneg 3))
  have hkδ0 : 0 ≤ (k : ℝ) * ytDelta L (2 * T) B := mul_nonneg hk hδ0
  -- the exponential part: exp(kδ) - 1 ≤ kδ exp(kδ) ≤ k exp(k yfDel1) · 4π(m₂+m₃) L(1+T)/B²
  have hE1 : Real.exp ((k : ℝ) * ytDelta L (2 * T) B) - 1
      ≤ (k : ℝ) * ytDelta L (2 * T) B * Real.exp ((k : ℝ) * ytDelta L (2 * T) B) :=
    yf_exp_sub_one_le hkδ0
  have hE2 : Real.exp ((k : ℝ) * ytDelta L (2 * T) B) ≤ Real.exp ((k : ℝ) * yfDel1) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hδD hk)
  have hE3 : (k : ℝ) * ytDelta L (2 * T) B * Real.exp ((k : ℝ) * ytDelta L (2 * T) B)
      ≤ (k : ℝ) * ytDelta L (2 * T) B * Real.exp ((k : ℝ) * yfDel1) :=
    mul_le_mul_of_nonneg_left hE2 hkδ0
  have hE4 : (k : ℝ) * ytDelta L (2 * T) B * Real.exp ((k : ℝ) * yfDel1)
      ≤ (k : ℝ) * Real.exp ((k : ℝ) * yfDel1)
          * (4 * Real.pi * (ytMom 2 + ytMom 3) * (L * (1 + T) / B ^ 2)) := by
    have hk' : 0 ≤ (k : ℝ) * Real.exp ((k : ℝ) * yfDel1) :=
      mul_nonneg hk (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left hδ1 hk'
    linarith
  have hE : Real.exp ((k : ℝ) * ytDelta L (2 * T) B) - 1
      ≤ (k : ℝ) * Real.exp ((k : ℝ) * yfDel1)
          * (4 * Real.pi * (ytMom 2 + ytMom 3) * (L * (1 + T) / B ^ 2)) := by
    linarith
  -- the moment part: K / B² ≤ K · L(1+T)/B²
  have hK : 0 ≤ (k : ℝ) * ytMom 0 ^ (k - 1) * ytMom 2 :=
    mul_nonneg (mul_nonneg hk (pow_nonneg (ytMom_nonneg 0) _)) (ytMom_nonneg 2)
  have hM : (k : ℝ) * ytMom 0 ^ (k - 1) * ytMom 2 / B ^ 2
      ≤ (k : ℝ) * ytMom 0 ^ (k - 1) * ytMom 2 * (L * (1 + T) / B ^ 2) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg B)
    exact le_mul_of_one_le_right hK hu
  unfold yfErrE yfC2
  rw [add_mul]
  linarith

end GwExponent.Algebra
