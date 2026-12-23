-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXTails
import GwExponent.Algebra.SpXParams

/-!
# The low-degree tail for the chirp at `h = L^a` (package `SrTailLow`)

Source: ORDERED (2) / LOWER Lemma 1.5 low part, as used in TREE Thm B hypothesis (L8); discharged for every cube
function with the per-degree chirp frame bound of part `SpX` (`spx_low_tail`: `E_θ ∑_{1 ≤ j < j0} |f_j| ≤
σ · winErr m h j0`; `winErr` from CircBDefs).

Statement. For `a > 0`, `c > 0` there is `N0` such that for `m ≥ N0` and EVERY `f : (CIdx m → Bool) → ℝ`,
`E_θ ∑_{1 ≤ j < 8} |f_j(μ_θ)| ≤ c σ / 8` (labels `chirpMean m (hPow a m)`).

Proof plan. `spx_low_tail m hm (hPow a m) f 8` reduces to `winErr m (hPow a m) 8 ≤ c/8` (multiply by `σ ≥ 0`).
`winErr m h 8 = ∑_{j ∈ Ico 1 8} √(260 h^{2j}/(m j!)) + ∑_{j ∈ Ico 8 8} … ` (`min 8 8 = 8`, `Finset.Ico_self`,
`sum_empty`). For `h ≥ 1` each term is `≤ √(260 h^{14}/m)` (`pow_le_pow_right₀`, `j! ≥ 1`,
`Real.sqrt_le_sqrt`, `div_le_div`), so `winErr ≤ 7 √(260 h^{14}/m)` (`Finset.sum_le_card_nsmul`, `card_Ico`).
Asymptotics with `L = log m³`, `m = e^{L/3}` (`spx_m_exp`), `h^{14} = L^{14a}` (`Real.rpow_natCast`,
`Real.rpow_mul`): `49 · 260 · L^{14a} ≤ (c/8)² e^{L/3}` eventually, from
`isLittleO_rpow_exp_pos_mul_atTop (14 a) (1/3 > 0)` (`.bound` with constant `(c/8)²/(49·260)`, as in TreeParams),
transferred from `L → ∞` to `m → ∞` (`Real.tendsto_log_atTop.comp`, `eventually_atTop`). `h = L^a ≥ 1` for
`L ≥ 1` (`Real.one_le_rpow`). Then `√(260 h^{14}/m) ≤ c/56` (`Real.sqrt_le_sqrt`, `Real.sqrt_sq`).
-/

open Finset Filter Topology

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- For `m ≥ 1` and `h ≥ 1` the degree-window error factor of order `8` is at most `7 √(260 h^14 / m)`. -/
private lemma sr_winErr_le {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h) :
    winErr m h 8 ≤ 7 * Real.sqrt (260 * h ^ 14 / (m : ℝ)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  unfold winErr
  rw [min_self, Ico_self, sum_empty, add_zero]
  have hterm : ∀ j ∈ Ico 1 8,
      Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) ≤
        Real.sqrt (260 * h ^ 14 / (m : ℝ)) := by
    intro j hj
    have hj8 : j ≤ 7 := by
      have := (mem_Ico.1 hj).2
      omega
    have hpow : h ^ (2 * j) ≤ h ^ 14 := pow_le_pow_right₀ hh (by omega)
    have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
    apply Real.sqrt_le_sqrt
    apply div_le_div₀ (by positivity) (by linarith) hm0
    exact le_mul_of_one_le_right hm0.le hfac
  calc ∑ j ∈ Ico 1 8, Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)))
      ≤ ∑ _j ∈ Ico 1 8, Real.sqrt (260 * h ^ 14 / (m : ℝ)) := sum_le_sum hterm
    _ = 7 * Real.sqrt (260 * h ^ 14 / (m : ℝ)) := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      norm_num

/-- Eventually in `m`, the degree-window error factor of order `8` is at most `c / 8`. -/
private lemma sr_winErr_small {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → winErr m (hPow a m) 8 ≤ c / 8 := by
  have hε : (0 : ℝ) < (c / 56) ^ 2 / 260 := by positivity
  have hasym := (isLittleO_rpow_exp_pos_mul_atTop (a * 14) (b := 1 / 3) (by norm_num)).bound hε
  have hev : ∀ᶠ L in atTop,
      1 ≤ L ∧ L ^ (a * 14) ≤ (c / 56) ^ 2 / 260 * Real.exp (1 / 3 * L) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hasym] with L hL1 hL
    have hL' : ‖L ^ (a * 14)‖ ≤ (c / 56) ^ 2 / 260 * ‖Real.exp (1 / 3 * L)‖ := hL
    have hLp : 0 ≤ L ^ (a * 14) := Real.rpow_nonneg (by linarith) _
    have hexp : 0 ≤ Real.exp (1 / 3 * L) := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hLp, Real.norm_of_nonneg hexp] at hL'
    exact ⟨hL1, hL'⟩
  have hLt : Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hLt.eventually hev)
  refine ⟨max N1 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ 1) hm
  have hmN1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hLb : 1 ≤ Real.log ((m : ℝ) ^ 3) ∧
      Real.log ((m : ℝ) ^ 3) ^ (a * 14) ≤
        (c / 56) ^ 2 / 260 * Real.exp (1 / 3 * Real.log ((m : ℝ) ^ 3)) := hN1 m hmN1
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := by linarith [hLb.1]
  -- `m = exp (L / 3)` with `L = log (m^3)`
  have hmE : (m : ℝ) = Real.exp (1 / 3 * Real.log ((m : ℝ) ^ 3)) := by
    rw [show (1 / 3 : ℝ) * Real.log ((m : ℝ) ^ 3) = Real.log ((m : ℝ) ^ 3) / 3 by ring]
    exact (spx_m_exp hm1 rfl).2
  -- `h ^ 14 = L ^ (14 a)`
  have hh14 : hPow a m ^ 14 = Real.log ((m : ℝ) ^ 3) ^ (a * 14) := by
    unfold hPow
    rw [← Real.rpow_natCast (Real.log ((m : ℝ) ^ 3) ^ a) 14, ← Real.rpow_mul hL0]
    norm_num
  have hbd : 260 * hPow a m ^ 14 / (m : ℝ) ≤ (c / 56) ^ 2 := by
    rw [div_le_iff₀ hm0, hh14]
    calc 260 * Real.log ((m : ℝ) ^ 3) ^ (a * 14)
        ≤ 260 * ((c / 56) ^ 2 / 260 * Real.exp (1 / 3 * Real.log ((m : ℝ) ^ 3))) :=
          mul_le_mul_of_nonneg_left hLb.2 (by norm_num)
      _ = (c / 56) ^ 2 * (m : ℝ) := by
          conv_rhs => rw [hmE]
          ring
  have hsq : Real.sqrt (260 * hPow a m ^ 14 / (m : ℝ)) ≤ c / 56 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hbd⟩
  have hh1 : 1 ≤ hPow a m := Real.one_le_rpow hLb.1 ha.le
  have h1 := sr_winErr_le hm1 hh1
  linarith

theorem sr_low_tail {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ f : (CIdx m → Bool) → ℝ,
      eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart f j (chirpMean m (hPow a m) θ)|) ≤
        c * Real.sqrt (nullVar f) / 8 := by
  obtain ⟨N0, hN0⟩ := sr_winErr_small ha hc
  refine ⟨max N0 1, fun m hm f => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ 1) hm
  have hmN0 : N0 ≤ m := le_trans (le_max_left _ _) hm
  have h1 := spx_low_tail m hm1 (hPow a m) f 8
  have hw := hN0 m hmN0
  have hσ : 0 ≤ Real.sqrt (nullVar f) := Real.sqrt_nonneg _
  calc _ ≤ Real.sqrt (nullVar f) * winErr m (hPow a m) 8 := h1
    _ ≤ Real.sqrt (nullVar f) * (c / 8) := mul_le_mul_of_nonneg_left hw hσ
    _ = c * Real.sqrt (nullVar f) / 8 := by ring

end GwExponent.Algebra
