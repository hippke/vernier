-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtLinAlarm
import GwExponent.Algebra.Unconditional
import GwExponent.Algebra.SQChirp

/-!
# Linear alarms for the chirp (package `AdtAlarmChirp`, ADT Cor 4.3, chirp instance)

Source: `ADT.md` Cor 4.3 ("`#alarm comparisons ≥ (Δ - α) n² / (C₀ h¹⁶ L¹⁶)`").

Statement (`chirp_lin_alarm_count`). `h² ≤ n = m³`, `η > 0` (the notes take `η = 1/L`): every comparison tree with any
arithmetic whose designated-path comparisons are linear statistics with total alarm rate `≤ α` and acceptance gap `≥ Δ`
satisfies `(Δ - α) m⁶ η¹⁶ ≤ 729 Cbox8 h¹⁶ E_r Q_r`. No hypothesis on the chirp.

Proof plan. `lin_alarm_count` with `μ = chirpMean m h`, `|μ| ≤ 1` from `chirp_abs_le_one` (SQChirp, needs `h² ≤ m³`),
`K8 = 729 Cbox8 h¹⁶/m⁶` from `chirp_frame_uncond m hm h 8` (`2·8 = 16`), `Cbox8 ≥ 0` (`Nat.cast_nonneg`); multiply by
`m⁶ η¹⁶ > 0` (`div_mul_cancel₀`, `mul_comm`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {R : Type*} [Fintype R]

/-- **ADT Cor 4.3 for the chirp.** -/
theorem chirp_lin_alarm_count (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ^ 2 ≤ (m : ℝ) ^ 3) {η : ℝ} (hη : 0 < η)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1) (T : R → CmpTree (CIdx m)) (des : R → ℕ → Bool)
    (W : R → ℕ → CIdx m → ℝ) (Bc Tt : R → ℕ → ℝ)
    (hlin : ∀ r, ∀ i < (T r).dCount (des r) 0, ∀ x : CIdx m → Bool,
      ((T r).dCmps (des r) (fun k => sgn (x k)) [] 0)[i]? =
        some (∑ k, W r i k * sgn (x k) + Bc r i, Tt r i))
    {α Δ : ℝ} (hα : ∀ r, ∑ i ∈ range ((T r).dCount (des r) 0),
      alarmRate (W r i) (Bc r i) (Tt r i) η (des r i) ≤ α)
    (hΔ : Δ ≤ eθ (fun θ => ∑ r, ρ r *
        evProb (prodLaw (chirpMean m h θ)) (fun x => (T r).run (fun k => sgn (x k)) [])) -
      ∑ r, ρ r * evProb nullLaw (fun x => (T r).run (fun k => sgn (x k)) [])) :
    (Δ - α) * (m : ℝ) ^ 6 * η ^ 16 ≤ 729 * (Cbox8 : ℝ) * h ^ 16 * ∑ r, ρ r * ((T r).dCount (des r) 0 : ℝ) := by
  have := label_nonempty m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm6 : (m : ℝ) ^ 6 ≠ 0 := (pow_pos hmR 6).ne'
  have hη16 : η ^ 16 ≠ 0 := (pow_pos hη 16).ne'
  have hCb : (0 : ℝ) ≤ Cbox8 := Nat.cast_nonneg _
  have hK8 : 0 ≤ 729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6 := by
    have hh16 : 0 ≤ h ^ (2 * 8) := (by norm_num : Even (2 * 8)).pow_nonneg h
    positivity
  have key := lin_alarm_count (chirpMean m h) (fun θ i => chirp_abs_le_one m hm hh θ i)
    (chirp_frame_uncond m hm h 8 le_rfl) hK8 hη ρ hρ0 hρ1 T des W Bc Tt hlin hα hΔ
  have hpos : 0 ≤ (m : ℝ) ^ 6 * η ^ 16 := by positivity
  have h2 := mul_le_mul_of_nonneg_right key hpos
  calc (Δ - α) * (m : ℝ) ^ 6 * η ^ 16 = (Δ - α) * ((m : ℝ) ^ 6 * η ^ 16) := by ring
    _ ≤ (729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6 / η ^ 16 *
          ∑ r, ρ r * ((T r).dCount (des r) 0 : ℝ)) * ((m : ℝ) ^ 6 * η ^ 16) := h2
    _ = 729 * (Cbox8 : ℝ) * h ^ 16 * ∑ r, ρ r * ((T r).dCount (des r) 0 : ℝ) := by
      field_simp
      ring

end GwExponent.Algebra
