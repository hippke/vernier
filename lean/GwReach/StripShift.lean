-- SPDX-License-Identifier: GPL-3.0-or-later
import GwReach.Shift

/-!
# Random strip offset — the Brady residue of a source is uniform and independent of its offset

The incoherent tree (`INCOH_TREE`, src/combine/incoh_tree.c) evaluates the drift template
`c ∈ ℤ` with the Brady path of residue `c mod K`, `K = M_tree - 1` (strip partition `c = q K + d`). With the usual
sub-cell shift `u ~ U[0, 1)` the template of a fixed source takes only two adjacent values, so its residue is NOT
uniform and switches inside the offset average. With bank shift `strip` the fd shift is uniform on `[0, K)` (a whole
number of grid steps only relabels the templates). Then, for every source `θ`, every residue `j` and every
measurable set `A` of offsets, the shifts that give residue `j` and an offset in `A` have measure
`vol(A ∩ [-1/2, 1/2))`, i.e. under the uniform law on `[0, K)` the pair (offset, residue) is uniform on
`[-1/2, 1/2) × ℤ/Kℤ`: uniform residue, uniform offset, independent. This is what the averaged N3 certificate uses
(`cert_n3_joint.py`, mode `avg`): the retained power of every source is the average over residues of the
cell-averaged power (the analogue of Lemma MTF-0 for the residue).

* `strip_residue_uniform`: the statement above, for the grid `ℤ` with the nearest-point cell `[-1/2, 1/2)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwReach

/-- The nearest-point cell `[-1/2, 1/2)` of the unit grid. -/
theorem isFundCell_unit : IsFundCell (grid 1) (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) :=
  isFundCell_Ico one_pos _

/-- **Random strip offset.** Unit grid with nearest-point cell `F = [-1/2, 1/2)`, shift `u` uniform on `[0, K)`.
For every source `θ`, residue `0 ≤ j < K` and measurable `A`: the shifts whose rule template `c` satisfies
`c ≡ j (mod K)` and whose offset lies in `A` have measure `vol(A ∩ F)`. -/
theorem strip_residue_uniform {K : ℕ} (hK : 0 < K) (θ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) {j : ℤ}
    (hj0 : 0 ≤ j) (hjK : j < K) :
    volume ({u | cellRep isFundCell_unit (θ - u) ∈ A ∧
        cellIdx isFundCell_unit (θ - u) ≡ j [ZMOD K]} ∩ Ico (0 : ℝ) K) =
      volume (A ∩ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) := by
  set F : Set ℝ := Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1) with hFdef
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  -- coarse grid K ℤ, offset cell F0 = [-1/2, K - 1/2), shift cell F0' = [0, K)
  have hF0 : IsFundCell (grid (K : ℝ)) (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + K)) := isFundCell_Ico hKpos _
  have hF0' : IsFundCell (grid (K : ℝ)) (Ico (0 : ℝ) (0 + K)) := isFundCell_Ico hKpos _
  have hmap := map_offset volume hF0 hF0' measurableSet_Ico measurableSet_Ico θ
  -- the event in terms of the coarse representative x = cellRep hF0 (θ - u)
  set B : Set ℝ := (fun y => y - (j : ℝ)) ⁻¹' (A ∩ F) with hB
  have hBm : MeasurableSet B := (measurable_id.sub measurable_const) (hA.inter measurableSet_Ico)
  have hev : {u | cellRep isFundCell_unit (θ - u) ∈ A ∧ cellIdx isFundCell_unit (θ - u) ≡ j [ZMOD K]} =
      (fun u => cellRep hF0 (θ - u)) ⁻¹' B := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_preimage, hB, mem_inter_iff]
    set y := θ - u
    -- coarse index m and representative x = y - m K
    set m := cellIdx hF0 y with hm
    have hx : cellRep hF0 y = y - (m : ℝ) * K := by
      simp [cellRep, hm, grid_apply, zsmul_eq_mul]
    have hxF0 : y - (m : ℝ) * K ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + K) := by
      rw [← hx]; exact cellRep_mem hF0 y
    rw [hx]
    constructor
    · rintro ⟨hA', hmod⟩
      -- c = j + K n
      set c := cellIdx isFundCell_unit y with hc
      have hcF : y - (c : ℝ) ∈ F := by
        have h := cellRep_mem isFundCell_unit y
        rw [cellRep, grid_apply, zsmul_eq_mul, mul_one] at h
        exact h
      obtain ⟨n, hn⟩ : ∃ n : ℤ, c = j + K * n := by
        have := (Int.emod_emod_of_dvd c (dvd_refl (K : ℤ)))
        obtain ⟨n, hn⟩ := (Int.ModEq.dvd hmod.symm)
        exact ⟨n, by linarith⟩
      -- y - n K lies in [j - 1/2, j + 1/2) ⊆ F0, so n is the coarse index
      have hnF0 : y - (n : ℤ) • (K : ℝ) ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + K) := by
        have hjr : (0 : ℝ) ≤ j := by exact_mod_cast hj0
        have hjK' : (j : ℝ) + 1 ≤ K := by exact_mod_cast hjK
        rw [hFdef, mem_Ico] at hcF
        rw [mem_Ico, zsmul_eq_mul]
        have hcr : (c : ℝ) = j + K * n := by rw [hn]; push_cast; ring
        rw [hcr] at hcF
        constructor <;> nlinarith [hcF.1, hcF.2]
      have hmn : m = n := by
        rw [hm]; exact cellIdx_eq hF0 (by simpa [grid_apply] using hnF0)
      have hcr : (c : ℝ) = j + K * n := by rw [hn]; push_cast; ring
      refine ⟨?_, ?_⟩
      · have : y - (m : ℝ) * K - j = y - c := by rw [hmn, hcr]; ring
        rw [this]
        simpa [cellRep, hc, grid_apply, zsmul_eq_mul] using hA'
      · have : y - (m : ℝ) * K - j = y - c := by rw [hmn, hcr]; ring
        rw [this]; exact hcF
    · rintro ⟨hA', hF'⟩
      -- the unit index is j + m K
      have hidx : cellIdx isFundCell_unit y = j + m * K := by
        apply cellIdx_eq
        have : y - ((j + m * K : ℤ) • (1 : ℝ)) = y - (m : ℝ) * K - j := by
          rw [zsmul_eq_mul, mul_one]; push_cast; ring
        rw [grid_apply, this]; exact hF'
      refine ⟨?_, ?_⟩
      · have : cellRep isFundCell_unit y = y - (m : ℝ) * K - j := by
          rw [cellRep, hidx, grid_apply, zsmul_eq_mul, mul_one]; push_cast; ring
        rw [this]; exact hA'
      · rw [hidx]
        exact (Int.modEq_iff_dvd.2 ⟨-m, by ring⟩)
  -- B ∩ F0 = B (B = j + (A ∩ F) ⊆ [j - 1/2, j + 1/2) ⊆ F0), and vol B = vol (A ∩ F)
  have hsub : B ⊆ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + K) := by
    intro x hx
    simp only [hB, mem_preimage, mem_inter_iff, hFdef, mem_Ico] at hx
    have hjr : (0 : ℝ) ≤ j := by exact_mod_cast hj0
    have hjK' : (j : ℝ) + 1 ≤ K := by exact_mod_cast hjK
    rw [mem_Ico]; constructor <;> linarith [hx.2.1, hx.2.2]
  have hmeas := measurable_offset hF0 measurableSet_Ico θ
  have h1 : volume ((fun u => cellRep hF0 (θ - u)) ⁻¹' B ∩ Ico (0 : ℝ) K) =
      (Measure.map (fun u => cellRep hF0 (θ - u)) (volume.restrict (Ico (0 : ℝ) (0 + K)))) B := by
    rw [Measure.map_apply hmeas hBm, Measure.restrict_apply (hmeas hBm), zero_add]
  have hshift : (fun y : ℝ => y - (j : ℝ)) = fun y => y + (-(j : ℝ)) := by
    funext y; ring
  rw [hev, h1, hmap, Measure.restrict_apply hBm, inter_eq_left.2 hsub, hB, hshift, measure_preimage_add_right]
