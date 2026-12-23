-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LwExp
import GwExponent.Algebra.ProdChi2Chirp
import GwExponent.Algebra.WchSpread

/-!
# Prop LW for the chirp: pointwise bound and spread corollary (package `LwChirp`)

Normalisation (`Streaming.Defs`): `n = m³` sample times, two letters per time, the two letters of one time carry
`μ² = h²/n` together (`chirp_sq_sum_le` in `ProdChi2Chirp`).

Statements (`m ≥ 1`, `f` depends only on letters `W` whose times lie in `S`, `r > 0`; no hypothesis on the chirp):
* `lw_chirp_shift_sq`: at every label `θ`, `ΔF(θ)² ≤ Stab_r(f) (exp(|S| h²/(r m³)) - 1)`.
* `lw_chirp_spread_times`: if moreover `Var₀ f > 0`, `Stab_r(f) ≤ s Var₀ f` and `f` is `(c, K)`-spread (`c > 0`), then
  `c² ≤ s (exp(|S| h²/(r m³)) - 1)`.
At `r = 1`, `s = 1` this is `wch_chirp_spread_times` (`ln(1 + c²) ≤ |S| h²/m³`).

Source: SIGNDET.md sect. 2, Prop LW (b) and the remark after Thm H ("noise-unstable statistics of a window are dead").

Proof plan.
1. `lw_chirp_shift_sq`: `unfold shift`; `lw_shift_sq_le_exp hW (chirpMean m h θ) hr`; then
   `chirp_sq_sum_le m hm h θ W S hWS : ∑_{i∈W} μ² ≤ |S| h²/m³`; divide by `r` (`div_le_div_of_nonneg_right _ hr.le`),
   rewrite `|S| h²/m³ / r = |S| h²/(r m³)` (`div_div`, `mul_comm`; or `field_simp`), `Real.exp_le_exp.2`,
   `sub_le_sub_right`, and `mul_le_mul_of_nonneg_left _ (lw_noiseStab_nonneg f hr.le)`.
2. `lw_chirp_spread_times`: `by_contra hlt; push_neg at hlt` (`s E < c²`, `E := exp(…) - 1 ≥ 0` by
   `Real.add_one_le_exp` and nonnegativity of the exponent: `div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg h)) (by positivity)`).
   For every `θ`: `ΔF(θ)² ≤ Stab_r E ≤ s σ² E < c² σ²` (step 1; `mul_le_mul_of_nonneg_right hstab hE`;
   `σ² := nullVar f > 0`; `nlinarith` or `mul_lt_mul_of_pos_left`). Hence `ΔF(θ) < c √σ²`:
   `abs_lt_of_sq_lt_sq' ` / `lt_of_pow_lt_pow_left₀ 2` with `(c √σ²)² = c² σ²` (`mul_pow`, `Real.sq_sqrt`) and
   `0 ≤ c √σ²`; `ΔF ≤ |ΔF|` (`le_abs_self`). Then `wch_eθ_lt (by positivity) this : gap < c √σ²` contradicts `hsp.1`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem lw_chirp_shift_sq (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) {S : Finset (Fin (m ^ 3))}
    {W : Finset (CIdx m)} (hWS : ∀ i ∈ W, i.1 ∈ S) {f : (CIdx m → Bool) → ℝ} (hW : DepOn W f)
    {r : ℝ} (hr : 0 < r) :
    shift (chirpMean m h) f θ ^ 2 ≤
      noiseStab f r * (Real.exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1) := by
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  -- the chirp means on the window `W` have total squared size at most `|S| h² / m³`
  have hsum := chirp_sq_sum_le m hm h θ W S hWS
  have harg : (∑ i ∈ W, chirpMean m h θ i ^ 2) / r ≤
      (S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3) := by
    calc (∑ i ∈ W, chirpMean m h θ i ^ 2) / r
        ≤ ((S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3) / r := div_le_div_of_nonneg_right hsum hr.le
      _ = (S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3) := by
        rw [div_div, mul_comm ((m : ℝ) ^ 3) r]
  have hE := Real.exp_le_exp.2 harg
  unfold shift
  refine (lw_shift_sq_le_exp hW (chirpMean m h θ) hr).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hE 1) (lw_noiseStab_nonneg f hr.le)

theorem lw_chirp_spread_times (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {S : Finset (Fin (m ^ 3))}
    {W : Finset (CIdx m)} (hWS : ∀ i ∈ W, i.1 ∈ S) {f : (CIdx m → Bool) → ℝ} (hW : DepOn W f)
    (hσ : 0 < nullVar f) {r s : ℝ} (hr : 0 < r) (hstab : noiseStab f r ≤ s * nullVar f)
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) f c K) :
    c ^ 2 ≤ s * (Real.exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1) := by
  by_contra hlt
  rw [not_le] at hlt
  -- the exponent is nonnegative, so `E = exp(…) - 1 ≥ 0`
  have hx : 0 ≤ (S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3) := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg h)) (by positivity)
  have hE : 0 ≤ Real.exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1 := by
    linarith [Real.add_one_le_exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3))]
  -- every mean shift is below `c √σ²`
  have hbound : ∀ θ, shift (chirpMean m h) f θ < c * Real.sqrt (nullVar f) := by
    intro θ
    have h1 := lw_chirp_shift_sq m hm h θ hWS hW hr
    have h2 : noiseStab f r * (Real.exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1) ≤
        (s * nullVar f) * (Real.exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1) :=
      mul_le_mul_of_nonneg_right hstab hE
    have h3 : (s * nullVar f) * (Real.exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1) <
        c ^ 2 * nullVar f := by
      calc (s * nullVar f) * (Real.exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1)
          = nullVar f * (s * (Real.exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1)) := by ring
        _ < nullVar f * c ^ 2 := mul_lt_mul_of_pos_left hlt hσ
        _ = c ^ 2 * nullVar f := by ring
    have hsq : shift (chirpMean m h) f θ ^ 2 < (c * Real.sqrt (nullVar f)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hσ.le]
      linarith
    exact lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq hsq (by positivity))
  -- the spread lower bound on the average gap contradicts the uniform bound
  have hgap : gap (chirpMean m h) f < c * Real.sqrt (nullVar f) := by
    unfold gap
    exact wch_eθ_lt (by positivity) hbound
  unfold IsSpread at hsp
  linarith [hsp.1]

end GwExponent.Algebra
