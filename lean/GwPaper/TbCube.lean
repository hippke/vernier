-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbOffsetAvg

/-!
# Tb package `TbCube`: the headline for the executor's shift law, uniform on the cube `[0,2)³`

`bank.c` (`vn_bank_realise`) draws the A3* shift uniformly on the cube `[0, 2)³` in lattice units ("a union of
fundamental cells"), not on one BCC fundamental cell. The cube is `tbBox ∪ tbBoxUp` (disjoint, both fundamental
cells of `bccHom`), so the uniform law on the cube is the average of the two uniform cell laws and the headline
bound carries over. Tf can use `tb_offset_avg_cube` with `hshift : ν.map (sh k) = cellUnif volume tbCube`.

Statements:
* `tb_boxUp_fund`, `tb_boxUp_meas`: `tbBoxUp = [0,2) × [0,2) × [1,2)` is a measurable fundamental cell;
* `tb_cube_split`: `tbCube = tbBox ∪ tbBoxUp` and the two are disjoint;
* `tb_cube_vol`: `volume tbCube = 8`;
* `tb_cellUnif_cube`: `cellUnif volume tbCube = 2⁻¹ • cellUnif volume tbBox + 2⁻¹ • cellUnif volume tbBoxUp`;
* `tb_offset_avg_cube`: the headline bound with the shift uniform on `tbCube`.

Proof plan.
1. `tb_boxUp_fund`: `x ∈ tbBoxUp ↔ x - Pi.single 2 1 ∈ tbBox` (coordinatewise, `Set.mem_univ_pi`, `Fin` cases,
   `Matrix.cons_val_*`, `tbBoxHi`); hence `g - bccHom k ∈ tbBoxUp ↔ (g - Pi.single 2 1) - bccHom k ∈ tbBox` (`abel`/
   `sub_right_comm`), and `tb_box_fund (g - Pi.single 2 1)` gives `∃!`. `tb_boxUp_meas`:
   `MeasurableSet.univ_pi fun _ => measurableSet_Ico`.
2. `tb_cube_split`: `ext x`; `Set.mem_univ_pi`, split on `x 2 < 1` (`lt_or_le`); disjointness from the third
   coordinate (`x 2 < 1` vs `1 ≤ x 2`).
3. `tb_cube_vol`: `Real.volume_pi_Ico`, `Finset.prod_const`, `Fintype.card_fin`; `ENNReal.ofReal_ofNat`; `norm_num`
   (`2 ^ 3 = 8`). The volume of `tbBoxUp` is 4 by `tb_vol_fund _ tb_boxUp_fund tb_boxUp_meas`.
4. `tb_cellUnif_cube`: `unfold GwReach.cellUnif`; `tb_cube_split`, `Measure.restrict_union disj tb_boxUp_meas`,
   `smul_add`, `smul_smul`; the scalars: `8⁻¹ = 2⁻¹ * 4⁻¹` in `ℝ≥0∞` (`ENNReal.mul_inv` with `Or.inl` side
   conditions, `norm_num`), `tb_box_vol`, `tb_vol_fund`.
5. `tb_offset_avg_cube`: `rw [tb_cellUnif_cube, lintegral_add_measure, lintegral_smul_measure,
   lintegral_smul_measure]`; bound both integrals with `tb_offset_avg_aux` (`F' = tbBox` with `tb_box_fund`,
   `tb_box_meas`; `F' = tbBoxUp` with 1); `2⁻¹ * S + 2⁻¹ * S = S` (`← add_mul`, `ENNReal.inv_two_add_inv_two`,
   `one_mul`); `gcongr`/`add_le_add` with `mul_le_mul_left'`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

private lemma tbcube_up_mem (x : Fin 3 → ℝ) : x ∈ tbBoxUp ↔ x - Pi.single 2 1 ∈ tbBox := by
  simp only [tbBox, tbBoxUp, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, Fin.forall_fin_succ,
    IsEmpty.forall_iff, and_true, Pi.sub_apply]
  simp [tbBoxHi]
  intros; constructor <;> intro <;> linarith

theorem tb_boxUp_fund : GwReach.IsFundCell bccHom tbBoxUp := by
  intro g
  obtain ⟨k, hk, hu⟩ := tb_box_fund (g - Pi.single 2 1)
  refine ⟨k, ?_, ?_⟩
  · beta_reduce
    rw [tbcube_up_mem, sub_right_comm]
    exact hk
  · intro k' hk'
    apply hu
    rw [tbcube_up_mem, sub_right_comm] at hk'
    exact hk'

theorem tb_boxUp_meas : MeasurableSet tbBoxUp := by
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem tb_cube_split : tbCube = tbBox ∪ tbBoxUp ∧ Disjoint tbBox tbBoxUp := by
  constructor
  · ext x
    simp only [tbCube, tbBox, tbBoxUp, Set.mem_union, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico,
      Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    simp [tbBoxHi]
    constructor
    · rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩
      rcases lt_or_ge (x 2) 1 with h | h
      · exact Or.inl ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, h⟩
      · exact Or.inr ⟨⟨a0, a1⟩, ⟨b0, b1⟩, h, c1⟩
    · rintro (⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ | ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩)
      · exact ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, by linarith⟩
      · exact ⟨⟨a0, a1⟩, ⟨b0, b1⟩, by linarith, c1⟩
  · rw [Set.disjoint_left]
    intro x hx hy
    simp only [tbBox, tbBoxUp, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hx hy
    have h1 := (hx 2).2
    have h2 := (hy 2).1
    simp [tbBoxHi] at h1 h2
    linarith

theorem tb_cube_vol : volume tbCube = 8 := by
  unfold tbCube
  rw [Real.volume_pi_Ico]
  simp only [Fin.prod_univ_three, sub_zero]
  rw [ENNReal.ofReal_ofNat]
  norm_num

theorem tb_cellUnif_cube :
    GwReach.cellUnif volume tbCube =
      (2 : ℝ≥0∞)⁻¹ • GwReach.cellUnif volume tbBox + (2 : ℝ≥0∞)⁻¹ • GwReach.cellUnif volume tbBoxUp := by
  have hup : volume tbBoxUp = 4 := tb_vol_fund _ tb_boxUp_fund tb_boxUp_meas
  have h8 : (8 : ℝ≥0∞)⁻¹ = 2⁻¹ * 4⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  unfold GwReach.cellUnif
  rw [tb_cube_vol, tb_box_vol, hup, h8]
  conv_lhs => rw [(tb_cube_split).1, Measure.restrict_union (tb_cube_split).2 tb_boxUp_meas]
  rw [smul_add, smul_smul, smul_smul]

/-- **Headline for the executor's shift law.** Same as `tb_offset_avg`, with the shift uniform on the cube
`[0,2)³` (two BCC cells), as `bank.c` draws it. -/
theorem tb_offset_avg_cube (F : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F)
    (hsub : F ⊆ truncOct) (hsup : truncOctOpen ⊆ F) (θ : Fin 3 → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (m : ℝ → ℝ≥0∞) (hm : Monotone m) (hmfin : ∀ x, m x ≠ ⊤) :
    ∫⁻ u, m (sqn (GwReach.cellRep hF (θ - u)) / (5 / 4)) ∂(GwReach.cellUnif volume tbCube) ≤
      ∑ j ∈ range n, ENNReal.ofReal (bccW n j) * m (((j : ℝ) + 1) / n) := by
  rw [tb_cellUnif_cube, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul]
  have h1 := tb_offset_avg_aux F tbBox hF hFm hsub hsup tb_box_fund tb_box_meas θ n hn m hm hmfin
  have h2 := tb_offset_avg_aux F tbBoxUp hF hFm hsub hsup tb_boxUp_fund tb_boxUp_meas θ n hn m hm hmfin
  calc _ ≤ (2 : ℝ≥0∞)⁻¹ * (∑ j ∈ range n, ENNReal.ofReal (bccW n j) * m (((j : ℝ) + 1) / n)) +
        (2 : ℝ≥0∞)⁻¹ * (∑ j ∈ range n, ENNReal.ofReal (bccW n j) * m (((j : ℝ) + 1) / n)) := by
        gcongr
    _ = _ := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

end GwPaper.Ct
