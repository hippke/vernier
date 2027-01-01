-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: interbinning residual and type (R8 sect. 4)

Sub-part Tg (group Ct), package `TgInterbin`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, sect. 4: "the residual R'_s = X_s - u_s - m_s is uniform on [-1/4, 1/4], the type of m_s (integer or half-integer) is an independent fair coin"; R9 Lemma FDMT-0.

## Statement
For `u ~ U[0,1)` and any fixed `X`, the residual of `X - u` to the nearest point of the half-integer grid `(1/2)ℤ`
(cell `[-1/4, 1/4)`) and the parity of that grid index are independent, the residual uniform on `[-1/4, 1/4)` and the
parity a fair coin.

## Proof plan
Write `g = X - u`; `g ↦ (cellRep, cellIdx % 2)` is invariant under `g ↦ g - 1` (`cellIdx` shifts by 2:
`GwReach.cellIdx_eq`, `Int.add_mul_emod_self`). Reduce to `g` uniform on a window of length 1 (`map_offset`-style:
`GwReach.map_offset_unif` for the lattice `grid 1` gives `X - u mod 1` uniform on `Ico (-1/4) (3/4)`), then on
`[-1/4, 1/4)` the index is `0` and on `[1/4, 3/4)` it is `1` with residual `g - 1/2`. Compare both measures on
rectangles `A ×ˢ {k}` (`Measure.ext_of_generateFrom_of_iUnion` or `Measure.prod_eq` with `MeasurableSpace.pi`-free
`Measure.prod_eq` on `ℝ × ℤ`: `Measure.prod_eq (fun s t hs ht => ...)`), `Real.volume_Ico`, `ENNReal` arithmetic.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

/-- the second stage: index and residual from the cell `[-1/4, 3/4)` of the unit grid -/
private def tgibH (w : ℝ) : ℝ × ℤ := if w < 1 / 4 then (w, 0) else (w - 1 / 2, 1)

private lemma tgibH_meas : Measurable tgibH := by
  unfold tgibH
  exact Measurable.ite (measurableSet_Iio) (measurable_id.prodMk measurable_const)
    ((measurable_id.sub_const _).prodMk measurable_const)

private lemma tgib_pointwise (g : ℝ) :
    (GwReach.cellRep (GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1 / 2) (-(1 / 4 : ℝ))) g,
      GwReach.cellIdx (GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1 / 2) (-(1 / 4 : ℝ))) g % 2) =
    tgibH (GwReach.cellRep (GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1) (-(1 / 4 : ℝ))) g) := by
  have hF := GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1 / 2) (-(1 / 4 : ℝ))
  have hF1 := GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1) (-(1 / 4 : ℝ))
  have hw := GwReach.cellRep_mem hF1 g
  set j := GwReach.cellIdx hF1 g with hj
  have hwj : GwReach.cellRep hF1 g = g - (j : ℝ) := by
    unfold GwReach.cellRep
    rw [← hj]; simp [GwReach.grid_apply]
  rw [hwj] at hw ⊢
  simp only [Set.mem_Ico] at hw
  unfold tgibH
  by_cases hlt : g - (j : ℝ) < 1 / 4
  · rw [if_pos hlt]
    have hmem : g - GwReach.grid (1 / 2) (2 * j) ∈ Set.Ico (-(1 / 4 : ℝ)) (-(1 / 4) + 1 / 2) := by
      simp only [GwReach.grid_apply, Set.mem_Ico]
      constructor <;> simp <;> linarith
    have h1 := GwReach.cellIdx_eq hF hmem
    have h2 := GwReach.cellRep_eq hF hmem
    rw [h1, h2]
    simp [GwReach.grid_apply]
    ring
  · rw [if_neg hlt]
    have hmem : g - GwReach.grid (1 / 2) (2 * j + 1) ∈ Set.Ico (-(1 / 4 : ℝ)) (-(1 / 4) + 1 / 2) := by
      simp only [GwReach.grid_apply, Set.mem_Ico]
      constructor <;> simp <;> linarith
    have h1 := GwReach.cellIdx_eq hF hmem
    have h2 := GwReach.cellRep_eq hF hmem
    rw [h1, h2]
    simp [GwReach.grid_apply]
    ring

private lemma tgib_vol : volume (Ico (-(1 / 4 : ℝ)) (-(1 / 4) + 1)) = 1 := by
  rw [Real.volume_Ico]; norm_num

private lemma tgib_vol2 : volume (Ico (-(1 / 4 : ℝ)) (-(1 / 4) + 1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [Real.volume_Ico]; congr 1; ring

theorem tg_interbin (X : ℝ) :
    (GwReach.cellUnif volume (Ico (0 : ℝ) 1)).map
        (fun u => (GwReach.cellRep (GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1 / 2) (-(1 / 4 : ℝ))) (X - u),
          GwReach.cellIdx (GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1 / 2) (-(1 / 4 : ℝ))) (X - u) % 2)) =
      (GwReach.cellUnif volume (Ico (-(1 / 4 : ℝ)) (-(1 / 4) + 1 / 2))).prod
        ((1 / 2 : ℝ≥0∞) • (Measure.dirac (0 : ℤ) + Measure.dirac (1 : ℤ))) := by
  have hF1 := GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1) (-(1 / 4 : ℝ))
  have hF0 : GwReach.IsFundCell (GwReach.grid 1) (Ico (0 : ℝ) 1) := by
    have := GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1) 0
    simpa using this
  have hwm : Measurable (fun u : ℝ => GwReach.cellRep hF1 (X - u)) :=
    (GwReach.measurable_rep hF1 measurableSet_Ico).comp (measurable_const.sub measurable_id)
  have hfun : (fun u : ℝ => (GwReach.cellRep (GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1 / 2) (-(1 / 4 : ℝ))) (X - u),
          GwReach.cellIdx (GwReach.isFundCell_Ico (by norm_num : (0 : ℝ) < 1 / 2) (-(1 / 4 : ℝ))) (X - u) % 2)) =
      tgibH ∘ (fun u : ℝ => GwReach.cellRep hF1 (X - u)) := by
    funext u
    exact tgib_pointwise (X - u)
  rw [hfun, ← Measure.map_map tgibH_meas hwm,
    GwReach.map_offset_unif volume hF1 hF0 measurableSet_Ico measurableSet_Ico X]
  -- computation
  set I1 : Set ℝ := Ico (-(1 / 4 : ℝ)) (-(1 / 4) + 1 / 2) with hI1
  set I2 : Set ℝ := Ico (1 / 4 : ℝ) (3 / 4) with hI2
  have hU : Ico (-(1 / 4 : ℝ)) (-(1 / 4) + 1) = I1 ∪ I2 := by
    rw [hI1, hI2]
    have : (-(1 / 4 : ℝ) + 1 / 2) = 1 / 4 := by norm_num
    have h2 : (-(1 / 4 : ℝ) + 1) = 3 / 4 := by norm_num
    rw [this, h2, Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
  have hdisj : Disjoint I1 I2 := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [hI1, hI2, Set.mem_Ico] at hx1 hx2
    linarith [hx1.2, hx2.1]
  have hcu : GwReach.cellUnif volume (Ico (-(1 / 4 : ℝ)) (-(1 / 4) + 1)) = volume.restrict I1 + volume.restrict I2 := by
    unfold GwReach.cellUnif
    rw [tgib_vol, inv_one, one_smul, hU, Measure.restrict_union hdisj measurableSet_Ico]
  have hcu1 : GwReach.cellUnif volume I1 = (2 : ℝ≥0∞) • volume.restrict I1 := by
    unfold GwReach.cellUnif
    rw [hI1, tgib_vol2]
    congr 1
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [hcu, hcu1, Measure.map_add _ _ tgibH_meas, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_add, smul_smul]
  have h21 : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div]; exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  rw [h21, one_smul, Measure.prod_dirac, Measure.prod_dirac]
  congr 1
  · refine (Measure.map_congr ?_)
    exact (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall fun x hx => by
      simp only [Set.mem_Ico] at hx
      simp only [tgibH]
      rw [if_pos (by linarith [hx.2])])
  · have hpre : (fun x : ℝ => x - 1 / 2) ⁻¹' I1 = I2 := by
      ext x
      simp only [hI1, hI2, Set.mem_preimage, Set.mem_Ico]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hr : volume.restrict I1 = (volume.restrict I2).map (fun x : ℝ => x - 1 / 2) := by
      have := Measure.restrict_map (μ := volume) (f := fun x : ℝ => x - 1 / 2) (measurable_id.sub_const _)
        (measurableSet_Ico (a := -(1 / 4 : ℝ)) (b := -(1 / 4) + 1 / 2))
      rw [map_sub_right_eq_self] at this
      rw [← hpre]
      exact this
    rw [hr, Measure.map_map (g := fun x : ℝ => (x, (1 : ℤ))) (f := fun x : ℝ => x - 1 / 2)
      (measurable_id.prodMk measurable_const) (measurable_id.sub_const _)]
    refine (Measure.map_congr ?_)
    exact (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall fun x hx => by
      simp only [Set.mem_Ico] at hx
      simp only [tgibH, Function.comp]
      rw [if_neg (by linarith [hx.1])])

end GwPaper.Ct
