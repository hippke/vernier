-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs

/-!
# Sf package `SfSched`: schedule and cost bookkeeping for the S2 transfer

Part Sf (assembly of Theorem S2 for the GW search), design notes
the design notes of part Sf. Used by `SfTransfer`.

A certificate `S2CertAt D Cmax` gives checkpoints `mb : Fin (K+1) → ℕ` in *instants*; the region
theorem `GWCeiling.Q12.powerS2_lt_of_cert_region` wants a schedule in *real reads*:
`sched j = 4 * mb j` (four real coordinates per instant). The paper's cost unit is one complex
sample = two real reads, so `samplesGW ≤ Cmax` becomes `E₀[τ] ≤ 2 Cmax`.

## Proof plan
* `sf_sched_zero`: `simp [h0]` (goal `4 * mb 0 = 0` after `show`).
* `sf_sched_mono`: `fun a b hab => Nat.mul_le_mul_left 4 (hm hab)`.
* `sf_sched_last`: `Nat.mul_le_mul_left 4 hl` (after `show 4 * mb (Fin.last K) ≤ 4 * nInst`).
* `sf_mb_succ_le`: `(hm (Fin.le_last j.succ)).trans hl`.
* `sf_four_mb_succ_le`: `Nat.mul_le_mul_left 4 (sf_mb_succ_le ..)`.
* `sf_pref`: `intro r; have := h r; push_cast; simpa using this` (the cast
  `((4 * mb r.succ : ℕ) : ℝ) = 4 * (mb r.succ : ℝ)` is `Nat.cast_mul`, `Nat.cast_ofNat`).
* `sf_cost`: unfold `samplesGW` (`(∫ ...) / 2 ≤ Cmax`); `div_le_iff₀ (by norm_num : (0:ℝ) < 2)`;
  `linarith`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

variable {K : ℕ}

theorem sf_sched_zero (mb : Fin (K + 1) → ℕ) (h0 : mb 0 = 0) :
    (fun j : Fin (K + 1) => 4 * mb j) 0 = 0 := by
  show 4 * mb 0 = 0
  rw [h0]

theorem sf_sched_mono (mb : Fin (K + 1) → ℕ) (hm : Monotone mb) :
    Monotone (fun j : Fin (K + 1) => 4 * mb j) := by
  intro a b hab
  show 4 * mb a ≤ 4 * mb b
  have := hm hab
  omega

theorem sf_sched_last (mb : Fin (K + 1) → ℕ) (hl : mb (Fin.last K) ≤ nInst) :
    (fun j : Fin (K + 1) => 4 * mb j) (Fin.last K) ≤ 4 * nInst := by
  show 4 * mb (Fin.last K) ≤ 4 * nInst
  omega

theorem sf_mb_succ_le (mb : Fin (K + 1) → ℕ) (hm : Monotone mb) (hl : mb (Fin.last K) ≤ nInst)
    (j : Fin K) : mb j.succ ≤ nInst := by
  have := hm (Fin.le_last j.succ)
  omega

theorem sf_four_mb_succ_le (mb : Fin (K + 1) → ℕ) (hm : Monotone mb)
    (hl : mb (Fin.last K) ≤ nInst) (j : Fin K) : 4 * mb j.succ ≤ 4 * nInst := by
  have := sf_mb_succ_le mb hm hl j
  omega

theorem sf_pref (mb : Fin (K + 1) → ℕ) (ν : Fin K → ℝ) (Λ : ℝ)
    (h : ∀ r : Fin K, ∑ j ∈ univ.filter (· ≤ r), ν j ≤ Λ * (4 * mb r.succ : ℝ)) :
    ∀ r : Fin K, ∑ j ∈ univ.filter (· ≤ r), ν j ≤
      Λ * (((fun j : Fin (K + 1) => 4 * mb j) r.succ : ℕ) : ℝ) := by
  intro r
  have := h r
  push_cast
  exact this

theorem sf_cost {N : ℕ} (dd : GwQ7.Design Coord N) (τ : (Fin N → ℝ) → ℕ) {Cmax : ℝ}
    (h : samplesGW dd τ ≤ Cmax) :
    ∫ x, (τ (dd.tr x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 2 * Cmax := by
  unfold samplesGW at h
  linarith

end GwPaper.Sg
