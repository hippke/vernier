-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbBall`: volumes of the Euclidean ball in `Fin 3 → ℝ` and of the disc in `Fin 2 → ℝ`

Statements:
* `tb_vol_ball3`: `volume {x : Fin 3 → ℝ | sqn x ≤ ρ²} = ofReal (4π/3 · ρ³)` for `ρ ≥ 0`;
* `tb_vol_disc`: `volume {w : Fin 2 → ℝ | w 0² + w 1² ≤ s} = ofReal (π s)` for every real `s` (empty for `s < 0`).

Proof plan (transport to `EuclideanSpace`).
1. `PiLp.volume_preserving_toLp (Fin 3) : MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))`.
   The set is `toLp 2 ⁻¹' Metric.closedBall 0 ρ`: `mem_closedBall_zero_iff`, `EuclideanSpace.norm_eq`
   (`‖x‖ = √(Σ ‖x i‖²)`), `Real.norm_eq_abs`, `sq_abs`, and `Real.sqrt_le_left`/`Real.sqrt_le_sqrt` with
   `Real.sqrt_sq hρ` (`√(Σ x_i²) ≤ ρ ↔ Σ x_i² ≤ ρ²` for `ρ ≥ 0`: `Real.sqrt_le' `/`Real.sqrt_le_iff`). Then
   `MeasurePreserving.measure_preimage _ measurableSet_closedBall.nullMeasurableSet` and
   `EuclideanSpace.volume_closedBall_fin_three : volume (closedBall x r) = ofReal r ^ 3 * ofReal (π * 4 / 3)`;
   finish with `← ENNReal.ofReal_pow hρ`, `← ENNReal.ofReal_mul (by positivity)`, `ring_nf`.
2. `tb_vol_disc`: if `s < 0` the set is empty (`w 0² + w 1² ≥ 0`), `measure_empty`, `ENNReal.ofReal_of_nonpos`.
   If `s ≥ 0` put `r = √s` (`Real.sq_sqrt`), and argue as in 1 with `Fin 2`, `Fin.sum_univ_two` and
   `EuclideanSpace.volume_closedBall_fin_two : volume (closedBall x r) = ofReal r ^ 2 * ofReal π`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

private lemma tbball_preimage (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ ρ ^ 2} =
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' Metric.closedBall 0 ρ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
    Real.norm_eq_abs, sq_abs]
  exact (Real.sqrt_le_left hρ).symm

private lemma tbball_vol (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ ρ ^ 2} =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
  rw [tbball_preimage n ρ hρ]
  exact (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    measurableSet_closedBall.nullMeasurableSet

theorem tb_vol_ball3 (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume {x : Fin 3 → ℝ | sqn x ≤ ρ ^ 2} = ENNReal.ofReal (4 * π / 3 * ρ ^ 3) := by
  have h := tbball_vol 3 ρ hρ
  unfold sqn
  rw [h, EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hρ,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem tb_vol_disc (s : ℝ) :
    volume {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ s} = ENNReal.ofReal (π * s) := by
  rcases lt_or_ge s 0 with hs | hs
  · have : {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ s} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    rw [this, measure_empty]
    exact (ENNReal.ofReal_of_nonpos (by nlinarith [Real.pi_pos])).symm
  · have h := tbball_vol 2 (Real.sqrt s) (Real.sqrt_nonneg s)
    rw [Real.sq_sqrt hs] at h
    have e : {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ s} = {x : Fin 2 → ℝ | ∑ i, x i ^ 2 ≤ s} := by
      ext w; simp [Fin.sum_univ_two]
    rw [e, h, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg s),
      ← ENNReal.ofReal_mul (by positivity), Real.sq_sqrt hs]
    congr 1
    ring

end GwPaper.Ct
