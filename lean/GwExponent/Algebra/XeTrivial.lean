-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeVars
import GwExponent.Algebra.XeEss

/-!
# The unconditional (linear) lower bound for every circuit that detects (package `XeTrivial`)

Statements.
* `circuit_log_le_size` (generic): every circuit `C` whose cube function has `0 < nullVar` and
  `c √nullVar ≤ gap μ (cubeFn C)` (`c > 0`) satisfies `log(1 + c²) ≤ (2 · size C + 1) · M2` when every
  `μ_θ(i)² ≤ M2` (`0 ≤ M2`).
* `chirpMean_sq_le m h θ j`: `chirpMean m h θ j ² ≤ h²/m³` (no hypothesis).
* `chirp_depOn_card_lb`: for the chirp (`m ≥ 1`): `f` depending only on `A`, `0 < nullVar f`,
  `c √nullVar f ≤ gap` imply `m³ log(1 + c²) ≤ |A| h²`.
* `chirp_circuit_lb`: for the chirp (`m ≥ 1`): every such circuit has `m³ log(1 + c²) ≤ (2 · size + 1) h²`.
* `spreadLB_triv`: for `m ≥ 1`, `h ≠ 0`, `c > 0` and every `K`: `SpreadLB (chirpMean m h) c K (trivLB m h c)`,
  `trivLB m h c = m³ log(1 + c²)/(2h²) - 1` (the hypothesis of the transfer theorem holds at this bound).

Source: brief item 4 ("size ≥ number of variables it depends on"); the essential-variable bound is `XeEss`.

Proof plan.
* `circuit_log_le_size`: `log_one_add_sq_le_card μ (cubeFn C) (cubeFn_depOn_varsOf C) hσ hc hgap hM` gives
  `log(1+c²) ≤ |varsOf C| M2`; `card_varsOf_le C` cast to `ℝ` (`Nat.cast_le`, `push_cast`) and
  `mul_le_mul_of_nonneg_right _ hM0`.
* `chirpMean_sq_le`: `unfold chirpMean`; `mul_pow`, `div_pow`, `Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)^3)`;
  the trigonometric factor squared is `≤ 1` (`split_ifs`; `Real.cos_sq_le_one`, `Real.sin_sq_le_one`);
  `mul_le_of_le_one_right (by positivity)`.
* `chirp_depOn_card_lb`: `M2 = h²/m³` in `log_one_add_sq_le_card` with `chirpMean_sq_le`; multiply by `m³ > 0`
  (`div_mul_cancel₀`, `le_div_iff₀`, `ring_nf`).
* `chirp_circuit_lb`: the same with `circuit_log_le_size`.
* `spreadLB_triv`: `intro C hσ hsp`; `chirp_circuit_lb m hm h C hσ hc hsp.1` gives `m³ L ≤ (2s+1) h²`
  (`L = log(1+c²)`); with `h² > 0` (`pow_pos`/`sq_pos_of_ne_zero`): `m³ L/(2h²) ≤ s + 1/2` (`div_le_iff₀`), so
  `trivLB = m³ L/(2h²) - 1 < s` (`unfold trivLB; linarith`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem circuit_log_le_size (μ : Θ → ι → ℝ) (C : Circuit ι) (hσ : 0 < nullVar (cubeFn C)) {c M2 : ℝ}
    (hc : 0 < c) (hgap : c * Real.sqrt (nullVar (cubeFn C)) ≤ gap μ (cubeFn C))
    (hM : ∀ θ i, μ θ i ^ 2 ≤ M2) (hM0 : 0 ≤ M2) :
    Real.log (1 + c ^ 2) ≤ (2 * (C.size : ℝ) + 1) * M2 := by
  have h1 := log_one_add_sq_le_card μ (cubeFn C) (cubeFn_depOn_varsOf C) hσ hc hgap hM
  have h2 : ((varsOf C).card : ℝ) ≤ 2 * (C.size : ℝ) + 1 := by
    have := Nat.cast_le (α := ℝ) |>.mpr (card_varsOf_le C)
    push_cast at this
    exact this
  calc Real.log (1 + c ^ 2) ≤ ((varsOf C).card : ℝ) * M2 := h1
    _ ≤ (2 * (C.size : ℝ) + 1) * M2 := mul_le_mul_of_nonneg_right h2 hM0

end Generic

/-- Each chirp sign mean is bounded by `h / m^{3/2}` in absolute value, so its square by `h² / m³`. -/
theorem chirpMean_sq_le (m : ℕ) (h : ℝ) (θ : Label m) (j : CIdx m) :
    chirpMean m h θ j ^ 2 ≤ h ^ 2 / (m : ℝ) ^ 3 := by
  unfold chirpMean
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3)]
  apply mul_le_of_le_one_right (by positivity)
  split_ifs
  · exact Real.cos_sq_le_one _
  · exact Real.sin_sq_le_one _

/-- Depending only on `A` forces `|A| ≥ m³ log(1 + c²)/h²` for a chirp detector with spread `c`. -/
theorem chirp_depOn_card_lb (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {f : (CIdx m → Bool) → ℝ} {A : Finset (CIdx m)}
    (hA : DepOn A f) (hσ : 0 < nullVar f) {c : ℝ} (hc : 0 < c)
    (hgap : c * Real.sqrt (nullVar f) ≤ gap (chirpMean m h) f) :
    (m : ℝ) ^ 3 * Real.log (1 + c ^ 2) ≤ (A.card : ℝ) * h ^ 2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmpos 3
  have key := log_one_add_sq_le_card (chirpMean m h) f hA hσ hc hgap (M2 := h ^ 2 / (m : ℝ) ^ 3)
    (fun θ i => chirpMean_sq_le m h θ i)
  calc (m : ℝ) ^ 3 * Real.log (1 + c ^ 2)
      ≤ (m : ℝ) ^ 3 * ((A.card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left key hm3.le
    _ = (A.card : ℝ) * h ^ 2 := by field_simp

/-- The chirp version of `circuit_log_le_size`: every circuit detecting the chirp with spread `c` has
`m³ log(1 + c²) ≤ (2 · size + 1) h²`. -/
theorem chirp_circuit_lb (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) (hσ : 0 < nullVar (cubeFn C))
    {c : ℝ} (hc : 0 < c) (hgap : c * Real.sqrt (nullVar (cubeFn C)) ≤ gap (chirpMean m h) (cubeFn C)) :
    (m : ℝ) ^ 3 * Real.log (1 + c ^ 2) ≤ (2 * (C.size : ℝ) + 1) * h ^ 2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmpos 3
  have key := circuit_log_le_size (chirpMean m h) C hσ hc hgap (M2 := h ^ 2 / (m : ℝ) ^ 3)
    (fun θ i => chirpMean_sq_le m h θ i) (by positivity)
  calc (m : ℝ) ^ 3 * Real.log (1 + c ^ 2)
      ≤ (m : ℝ) ^ 3 * ((2 * (C.size : ℝ) + 1) * (h ^ 2 / (m : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left key hm3.le
    _ = (2 * (C.size : ℝ) + 1) * h ^ 2 := by field_simp

/-- The unconditional bound `trivLB m h c = m³ log(1 + c²)/(2h²) - 1` is a valid `SpreadLB` for the chirp. -/
theorem spreadLB_triv (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) {c K : ℝ} (hc : 0 < c) :
    SpreadLB (chirpMean m h) c K (trivLB m h c) := by
  intro C hσ hsp
  have h1 := chirp_circuit_lb m hm h C hσ hc hsp.1
  have hh2 : 0 < h ^ 2 := lt_of_le_of_ne (sq_nonneg h) (Ne.symm (pow_ne_zero 2 hh))
  unfold trivLB
  have h3 : (m : ℝ) ^ 3 * Real.log (1 + c ^ 2) / (2 * h ^ 2) ≤ (C.size : ℝ) + 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

end GwExponent.Algebra
