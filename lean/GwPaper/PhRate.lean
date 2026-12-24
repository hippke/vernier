-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDefs

/-!
# Ph: rate limits only shift bounds in time; local exponents of powers

Statements:
* `rate_floor`: a fixed-resource machine (`RateMachine`: clock, Margolus-Levitin, Landauer as visible fields) has
  `T ≥ W · max (1/rate) (max (h/(4E)) (β kB Θ log 2 / Pw))`: a floor of the form `κ · W` with `κ` fixed by the machine.
* `localExp_const_mul`: multiplying by a constant `κ > 0` does not change the local exponent (a pure shift on log axes).
* `localExp_rpow`: the local exponent of `f^e` is `e` times that of `f` (so the parallel light-cone floor `∝ M^{1/3}` and
  the serial floor `∝ M^{4/3}` have one third and four thirds of the data-access exponent).
* `localExp_power_law`: the local exponent of `A D^p` is `p`.

Source: paper ("clock rates, the quantum speed limit and Landauer dissipation only shift bounds in time");
the physical-limits notes sect. 2.1 ("Class A: rate limits give rigid horizontal shifts, β = 1").
Remark (report): with `β = 0` (reversible logic, Bennett 1973) the Landauer term gives no bound at all.

Proof plan (~110 lines):
* `rate_floor`: case `0 ≤ W`: `mul_max_of_nonneg` twice, then `max_le` with the three bounds `W * (1/rate) ≤ T`
  (`m.clock`, `div_le_iff₀` with `m.hrate`), `m.ml`, and `W * (β kB Θ log 2 / Pw) ≤ T` (`m.landauer`, `div_le_iff₀`
  with `m.hPw`). Case `W < 0`: `W * max(...) ≤ W * (1/rate)` (`mul_le_mul_of_nonpos_left`, `le_max_left`) `≤ T`.
* `localExp_const_mul`: unfold `localExp`; `Real.log_mul` (κ ≠ 0, f ≠ 0) twice; `ring_nf`/`congr 1; ring`.
* `localExp_rpow`: `Real.log_rpow h1`, `Real.log_rpow h2`; `mul_sub`, `mul_div_assoc`.
* `localExp_power_law`: `Real.log_mul`, `Real.log_rpow hD1/hD2`; the difference is `p (log D₂ - log D₁)`, nonzero
  denominator from `Real.log_injOn_pos` (`D₁ ≠ D₂`); `mul_div_cancel_right₀`.
-/

noncomputable section

namespace GwPaper.Ph

theorem rate_floor (m : RateMachine) :
    m.W * max (1 / m.rate) (max (m.h / (4 * m.E)) (m.β * (m.kB * m.Θ * Real.log 2) / m.Pw)) ≤ m.T := by
  have hc : m.W * (1 / m.rate) ≤ m.T := by
    rw [mul_one_div, div_le_iff₀ m.hrate]
    linarith [m.clock]
  have hl : m.W * (m.β * (m.kB * m.Θ * Real.log 2) / m.Pw) ≤ m.T := by
    have e : m.W * (m.β * (m.kB * m.Θ * Real.log 2) / m.Pw)
        = (m.W * (m.β * (m.kB * m.Θ * Real.log 2))) / m.Pw := by ring
    rw [e, div_le_iff₀ m.hPw]
    linarith [m.landauer]
  rcases le_or_gt 0 m.W with hW | hW
  · rw [mul_max_of_nonneg _ _ hW, mul_max_of_nonneg _ _ hW]
    refine max_le hc (max_le m.ml hl)
  · exact le_trans (mul_le_mul_of_nonpos_left (le_max_left _ _) hW.le) hc

theorem localExp_const_mul (f : ℝ → ℝ) (κ D₁ D₂ : ℝ) (hκ : 0 < κ) (h1 : 0 < f D₁) (h2 : 0 < f D₂) :
    localExp (fun D => κ * f D) D₁ D₂ = localExp f D₁ D₂ := by
  simp only [localExp]
  rw [Real.log_mul hκ.ne' h2.ne', Real.log_mul hκ.ne' h1.ne']
  ring

theorem localExp_rpow (f : ℝ → ℝ) (e D₁ D₂ : ℝ) (h1 : 0 < f D₁) (h2 : 0 < f D₂) :
    localExp (fun D => f D ^ e) D₁ D₂ = e * localExp f D₁ D₂ := by
  simp only [localExp]
  rw [Real.log_rpow h2, Real.log_rpow h1]
  ring

theorem localExp_power_law (A p D₁ D₂ : ℝ) (hA : 0 < A) (hD1 : 0 < D₁) (hD2 : 0 < D₂) (hne : D₁ ≠ D₂) :
    localExp (fun D => A * D ^ p) D₁ D₂ = p := by
  have hL : Real.log D₂ - Real.log D₁ ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne (Real.log_injOn_pos (Set.mem_Ioi.mpr hD1) (Set.mem_Ioi.mpr hD2) h.symm))
  simp only [localExp]
  rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hD2 p).ne', Real.log_mul hA.ne' (Real.rpow_pos_of_pos hD1 p).ne',
    Real.log_rpow hD2, Real.log_rpow hD1, div_eq_iff hL]
  ring

end GwPaper.Ph
