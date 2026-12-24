-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaDefs

/-!
# SaSignal: checkpoint normalisation, `Ack`, `lamGW` monotone

Statements:
* `sa_epsInst_pos : 0 < epsInst`.
* `sa_Wck_eq`: `Wck mb θ p i = rotMat (phase θ p.1) p.2 i / √mb` for `mb > 0` (the `√εInst` cancels).
* `sa_signal_ck` (= SaMain `signal_ck`, the Q11 hypothesis `hsig`), `sa_Ack_measurable`, `sa_Ack_smul`.
* `sa_gOrient_monotoneOn`, `sa_lamGW_monotoneOn` (= SaMain `lamGW_monotoneOn`).
Source: `SgDefs.lean` (`uGW`, `Wck`, `Ack`, `gOrient`, `lamGW`).

## Proof plan
* `sa_epsInst_pos`: `unfold epsInst; norm_num`.
* `sa_Wck_eq`: `unfold Wck uGW`; `Real.sqrt_mul sa_epsInst_pos.le (mb : ℝ)` rewrites
  `√(ε mb) = √ε √mb`; `√ε > 0` (`Real.sqrt_pos.2`), then `field_simp` (or `mul_div_mul_left`).
* `sa_signal_ck`: `funext p; unfold GwQ7.signal Wck Ack`; `Pi.smul_apply, smul_eq_mul`; each summand
  `uGW θ p i / √(ε mb) * (√(ε mb) * m i) = uGW θ p i * m i` because `√(ε mb) ≠ 0`
  (`Real.sqrt_pos.2 (mul_pos sa_epsInst_pos (Nat.cast_pos.2 hmb))`); `Finset.sum_congr rfl`, `field_simp`.
* `sa_Ack_measurable`: `unfold Ack; exact measurable_const_smul _` (or `(continuous_const_smul _).measurable`).
* `sa_Ack_smul`: `unfold Ack; exact smul_comm _ _ _` (`smul_smul` + `mul_comm`).
* `sa_gOrient_monotoneOn`: for `0 ≤ a ≤ b`: `a² ≤ b²` (`pow_le_pow_left`), then `(1+a²)² ≤ (1+b²)²`;
  `unfold gOrient; gcongr` should do it after `intro a ha b hb hab`.
* `sa_lamGW_monotoneOn`: `lamGW mb D c = (epsInst * mb / D²) * gOrient c` (`unfold lamGW; ring`);
  constant `≥ 0` (`positivity`; note `D² ≥ 0`, division by `0` is `0`), then
  `mul_le_mul_of_nonneg_left (sa_gOrient_monotoneOn ha hb hab)`; or `div_le_div_of_nonneg_right`.
-/

noncomputable section

open MeasureTheory Finset

namespace GwPaper.Sg

theorem sa_epsInst_pos : 0 < epsInst := by
  unfold epsInst
  norm_num

theorem sa_Wck_eq (mb : ℕ) (hmb : 0 < mb) {S : ℕ} (θ : Tmpl S) (p : Coord) (i : Fin 4) :
    Wck mb θ p i = rotMat (phase θ p.1) p.2 i / Real.sqrt mb := by
  have h1 : 0 < Real.sqrt epsInst := Real.sqrt_pos.2 sa_epsInst_pos
  unfold Wck uGW
  rw [Real.sqrt_mul sa_epsInst_pos.le (mb : ℝ), mul_div_mul_left _ _ h1.ne']

theorem sa_signal_ck {S : ℕ} (mb : ℕ) (hmb : 0 < mb) (θ : Tmpl S) (m : Fin 4 → ℝ) :
    GwQ7.signal (uGW θ) m = GwQ7.signal (Wck mb θ) (Ack mb m) := by
  have hpos : Real.sqrt (epsInst * mb) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos sa_epsInst_pos (Nat.cast_pos.2 hmb))).ne'
  funext p
  simp only [GwQ7.signal, Wck, Ack, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem sa_Ack_measurable (mb : ℕ) : Measurable (Ack mb) := by
  unfold Ack
  exact (continuous_const_smul _).measurable

theorem sa_Ack_smul (mb : ℕ) (a : ℝ) (m : Fin 4 → ℝ) : Ack mb (a • m) = a • Ack mb m := by
  unfold Ack
  exact smul_comm _ _ _

theorem sa_gOrient_monotoneOn : MonotoneOn gOrient (Set.Icc 0 1) := by
  intro a ha b _ hab
  have ha0 : 0 ≤ a := ha.1
  unfold gOrient
  have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha0 hab 2
  have h3 : (1 + a ^ 2) ^ 2 ≤ (1 + b ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h4 : (1 + a ^ 2) ^ 2 / 4 + a ^ 2 ≤ (1 + b ^ 2) ^ 2 / 4 + b ^ 2 := by linarith
  exact div_le_div_of_nonneg_right h4 (by norm_num)

theorem sa_lamGW_monotoneOn (mb : ℕ) (D : ℝ) : MonotoneOn (lamGW mb D) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hε : 0 ≤ epsInst * mb := mul_nonneg sa_epsInst_pos.le (Nat.cast_nonneg mb)
  unfold lamGW
  apply div_le_div_of_nonneg_right _ (sq_nonneg D)
  exact mul_le_mul_of_nonneg_left (sa_gOrient_monotoneOn ha hb hab) hε

end GwPaper.Sg
