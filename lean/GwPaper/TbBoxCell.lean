-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbBoxCell`: every measurable fundamental cell of `bccHom` has volume 4

Statements:
* `tb_box_fund`: `tbBox = [0,2) × [0,2) × [0,1)` is a fundamental cell of `bccHom`;
* `tb_box_meas`: `tbBox` is measurable;
* `tb_box_vol`: `volume tbBox = 4`;
* `tb_vol_fund` (proved here from the three): every measurable fundamental cell has volume 4
  (`GwReach.measure_fundCell_eq`).

Proof plan.
1. `tb_box_fund`: fix `g`. `g - bccHom k ∈ tbBox` iff (`Set.mem_univ_pi`, `Fin.forall_fin_succ`/`Fin.forall_fin_three`
   style, `tbBoxHi`, `Matrix.cons_val_*`, `tb_bccHom_apply*`)
   `0 ≤ g 2 - k 2 < 1`, `0 ≤ g 0 - 2 k 0 - k 2 < 2`, `0 ≤ g 1 - 2 k 1 - k 2 < 2`.
   Existence: `k 2 := ⌊g 2⌋`, `k i := ⌊(g i - ⌊g 2⌋) / 2⌋` for `i = 0, 1`, i.e. `k := ![⌊(g 0 - ⌊g 2⌋)/2⌋,
   ⌊(g 1 - ⌊g 2⌋)/2⌋, ⌊g 2⌋]`; the bounds are `Int.floor_le`, `Int.lt_floor_add_one` (multiply by 2: `linarith`).
   Uniqueness: from the bounds, `k 2 = ⌊g 2⌋` (`Int.floor_eq_iff.2 ⟨_, _⟩`, rearranged) and then
   `k i = ⌊(g i - k 2)/2⌋` (`Int.floor_eq_iff`, divide by 2: `le_div_iff₀`, `div_lt_iff₀`); `funext i; fin_cases i`.
2. `tb_box_meas`: `MeasurableSet.univ_pi fun i => measurableSet_Ico`.
3. `tb_box_vol`: `Real.volume_pi_Ico` gives `∏ i, ENNReal.ofReal (tbBoxHi i - 0)`; `Fin.prod_univ_three`,
   `simp [tbBoxHi]`, `ENNReal.ofReal_ofNat`/`ENNReal.ofReal_one`; `norm_num` (`2 * 2 * 1 = 4` in `ℝ≥0∞`).
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

private lemma tbbox_mem (g : Fin 3 → ℝ) (k : Fin 3 → ℤ) :
    g - bccHom k ∈ tbBox ↔
      (0 ≤ g 0 - (2 * (k 0 : ℝ) + k 2) ∧ g 0 - (2 * (k 0 : ℝ) + k 2) < 2) ∧
      (0 ≤ g 1 - (2 * (k 1 : ℝ) + k 2) ∧ g 1 - (2 * (k 1 : ℝ) + k 2) < 2) ∧
      (0 ≤ g 2 - (k 2 : ℝ) ∧ g 2 - (k 2 : ℝ) < 1) := by
  simp only [tbBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, Fin.forall_fin_succ,
    IsEmpty.forall_iff, and_true, Pi.sub_apply]
  simp [tbBoxHi]

theorem tb_box_fund : GwReach.IsFundCell bccHom tbBox := by
  intro g
  refine ⟨![⌊(g 0 - ⌊g 2⌋) / 2⌋, ⌊(g 1 - ⌊g 2⌋) / 2⌋, ⌊g 2⌋], ?_, ?_⟩
  · beta_reduce
    rw [tbbox_mem]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have h0 := Int.floor_le ((g 0 - ⌊g 2⌋) / 2)
    have h0' := Int.lt_floor_add_one ((g 0 - ⌊g 2⌋) / 2)
    have h1 := Int.floor_le ((g 1 - ⌊g 2⌋) / 2)
    have h1' := Int.lt_floor_add_one ((g 1 - ⌊g 2⌋) / 2)
    have h2 := Int.floor_le (g 2)
    have h2' := Int.lt_floor_add_one (g 2)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · intro k hk
    rw [tbbox_mem] at hk
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ := hk
    have hk2 : k 2 = ⌊g 2⌋ := by
      symm; rw [Int.floor_eq_iff]; constructor <;> linarith
    have hk0 : k 0 = ⌊(g 0 - ⌊g 2⌋) / 2⌋ := by
      symm; rw [Int.floor_eq_iff, ← hk2]; constructor <;> linarith
    have hk1 : k 1 = ⌊(g 1 - ⌊g 2⌋) / 2⌋ := by
      symm; rw [Int.floor_eq_iff, ← hk2]; constructor <;> linarith
    funext i
    fin_cases i
    · simpa using hk0
    · simpa using hk1
    · simpa using hk2

theorem tb_box_meas : MeasurableSet tbBox := by
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem tb_box_vol : volume tbBox = 4 := by
  unfold tbBox
  rw [Real.volume_pi_Ico]
  simp only [Fin.prod_univ_three, tbBoxHi]
  simp
  norm_num

/-- Every measurable fundamental cell of the BCC lattice has volume 4 (from the three statements above). -/
theorem tb_vol_fund (F : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F) :
    volume F = 4 := by
  rw [GwReach.measure_fundCell_eq volume tb_box_fund hF tb_box_meas hFm, tb_box_vol]

end GwPaper.Ct
