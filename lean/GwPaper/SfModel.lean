-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaMain
import GwPaper.SfSched

/-!
# Sf package `SfModel`: the model hypotheses of the region theorem, instantiated

Part Sf. Used by `SfTransfer`.

For checkpoints `mb : Fin (K+1) → ℕ` (instants) with `0 < mb j.succ`, the clauses `hA`, `hAlin`,
`hsig`, `hcF`, `hF`, `hM1` of `GWCeiling.Q12.powerS2_lt_of_cert_region` with
`W j = Wck (mb j.succ)`, `A j = Ack (mb j.succ)`, `cF j = 3 / mb j.succ`, `sched j = 4 mb j`.
All are one-line consequences of the frozen Sa interface (`GwPaper/SaMain.lean`).

## Proof plan
* `sf_hsig`: `fun j θ m => signal_ck (mb j.succ) (hmb j) θ m`.
* `sf_hA`: `fun j => Ack_measurable _`.  `sf_hAlin`: `fun j a m => Ack_smul _ a m`.
* `sf_hcF`: `fun j => div_pos (by norm_num) (Nat.cast_pos.2 (hmb j))`.
* `sf_hF`: `intro j v`; `have h := frame_box S hS (mb j.succ) (hmb j) v`;
  `have hv : 0 ≤ ∑ p, v p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _`;
  `have hle : lamBox S / mb j.succ ≤ 3 / mb j.succ :=
     div_le_div_of_nonneg_right (lamBox_le_three S hS) (Nat.cast_nonneg _)`;
  `exact h.trans (mul_le_mul_of_nonneg_right hle hv)`.
* `sf_hM1`: `intro j θ z i i'`;
  `exact netDesign_frame dd hnet (mb j.succ) (hmb j) (sf_four_mb_succ_le mb hm hl j) θ z i i'`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

variable {K : ℕ}

theorem sf_hsig (mb : Fin (K + 1) → ℕ) (hmb : ∀ j : Fin K, 0 < mb j.succ) {S : ℕ} :
    ∀ (j : Fin K) (θ : Tmpl S) (m : Fin 4 → ℝ),
      GwQ7.signal (uGW θ) m = GwQ7.signal (Wck (mb j.succ) θ) (Ack (mb j.succ) m) := by
  intro j θ m
  exact signal_ck (mb j.succ) (hmb j) θ m

theorem sf_hA (mb : Fin (K + 1) → ℕ) : ∀ j : Fin K, Measurable (Ack (mb j.succ)) := by
  intro j
  exact Ack_measurable (mb j.succ)

theorem sf_hAlin (mb : Fin (K + 1) → ℕ) :
    ∀ (j : Fin K) (a : ℝ) (m : Fin 4 → ℝ), Ack (mb j.succ) (a • m) = a • Ack (mb j.succ) m := by
  intro j a m
  exact Ack_smul (mb j.succ) a m

theorem sf_hcF (mb : Fin (K + 1) → ℕ) (hmb : ∀ j : Fin K, 0 < mb j.succ) :
    ∀ j : Fin K, (0 : ℝ) < 3 / (mb j.succ : ℝ) := by
  intro j
  exact div_pos (by norm_num) (Nat.cast_pos.2 (hmb j))

theorem sf_hF (S : ℕ) (hS : 0 < S) (mb : Fin (K + 1) → ℕ) (hmb : ∀ j : Fin K, 0 < mb j.succ) :
    ∀ (j : Fin K) (v : Coord → ℝ),
      ∑ θ : Tmpl S, wtBox S θ * ∑ i, (∑ p, v p * Wck (mb j.succ) θ p i) ^ 2 ≤
        3 / (mb j.succ : ℝ) * ∑ p, v p ^ 2 := by
  intro j v
  have h := frame_box S hS (mb j.succ) (hmb j) v
  have hv : 0 ≤ ∑ p, v p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hle : lamBox S / (mb j.succ : ℝ) ≤ 3 / (mb j.succ : ℝ) :=
    div_le_div_of_nonneg_right (lamBox_le_three S hS) (Nat.cast_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_right hle hv)

theorem sf_hM1 (dd : GwQ7.Design Coord (4 * nInst)) (hnet : IsNetDesign dd)
    (mb : Fin (K + 1) → ℕ) (hmb : ∀ j : Fin K, 0 < mb j.succ) (hm : Monotone mb)
    (hl : mb (Fin.last K) ≤ nInst) {S : ℕ} :
    ∀ (j : Fin K) (θ : Tmpl S) (z : Fin (4 * nInst) → ℝ) (i i' : Fin 4),
      ∑ k ∈ univ.filter (fun k : Fin (4 * nInst) => (k : ℕ) < 4 * mb j.succ),
        Wck (mb j.succ) θ (dd.pos k z) i * Wck (mb j.succ) θ (dd.pos k z) i' =
          if i = i' then 1 else 0 := by
  intro j θ z i i'
  exact netDesign_frame dd hnet (mb j.succ) (hmb j) (sf_four_mb_succ_le mb hm hl j) θ z i i'

end GwPaper.Sg
