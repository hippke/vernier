-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmGenScale
import GwPaper.PmGenPos

/-!
# PmGenDet: coherent template counts grow as `L^q`, `q = (s+1)(s+2)/2`, with `det G > 0`

Source: paper Sect. 6.2 ("for s unknown frequency derivatives, coherent template counts grow as T^q with
q = (s+1)(s+2)/2"), Sect. 2.2 (`q = 6` for `s = 2`).

Proof plan:
* `det_Gcoh_pos`: `rw [det_Gcoh_scale s L hL]; exact mul_pos (pow_pos hL _) (det_Gcoh_one_pos s)`.
* `sqrt_det_Gcoh_pow`: `rw [det_Gcoh_scale s L hL, Real.sqrt_mul' _ (det_Gcoh_one_pos s).le]` (or `Real.sqrt_mul` with
  `pow_nonneg`), `L^((s+1)(s+2)) = (L^((s+1)(s+2)/2))^2` (Nat: `2 * ((s+1)(s+2)/2) = (s+1)(s+2)`, `Nat.even_mul_succ_self`),
  `Real.sqrt_sq (pow_nonneg hL.le _)`, `mul_comm`.
* `q_eq`: `Nat` arithmetic: `(s+1)(s+2)` is even (`Nat.even_mul_succ_self (s+1)`), then `Nat.div_mul_cancel` / `omega`-free
  `Nat.two_mul_div_two_of_even`.

Helper lemmas: `private` or prefix `pmGenDet_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem det_Gcoh_pos (s : ℕ) (L : ℝ) (hL : 0 < L) : 0 < (Gcoh s L).det := by
  rw [det_Gcoh_scale s L hL]
  exact mul_pos (pow_pos hL _) (det_Gcoh_one_pos s)

theorem sqrt_det_Gcoh_pow (s : ℕ) (L : ℝ) (hL : 0 < L) :
    √((Gcoh s L).det) = √((Gcoh s 1).det) * L ^ ((s + 1) * (s + 2) / 2) := by
  have hq : (s + 1) * (s + 2) = (s + 1) * (s + 2) / 2 * 2 := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (s + 1)
    have e : (s + 1) * (s + 2) = k + k := hk
    rw [e]
    omega
  have hL2 : L ^ ((s + 1) * (s + 2)) = (L ^ ((s + 1) * (s + 2) / 2)) ^ 2 := by
    rw [← pow_mul, ← hq]
  rw [det_Gcoh_scale s L hL, hL2, Real.sqrt_mul' _ (det_Gcoh_one_pos s).le,
    Real.sqrt_sq (pow_nonneg hL.le _), mul_comm]

theorem q_eq (s : ℕ) : 2 * ((s + 1) * (s + 2) / 2) = (s + 1) * (s + 2) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (s + 1)
  have e : (s + 1) * (s + 2) = k + k := hk
  rw [e]
  omega

end GwPaper.Pm
