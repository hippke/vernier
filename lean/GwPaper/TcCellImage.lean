-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcDefs

/-!
# TcCellImage: mapped lattice cells are measurable, disjoint, of volume `4 |det A|` (package of Tc, group Ct)

For a fundamental cell `F` of the BCC lattice (`bccHom`), a generator `A` with `det A ≠ 0`, an origin `O` and a shift
`s`, the mapped cell of the lattice point `k` is `cellImg A O s F k = {O + A (bccHom k + s + x) | x ∈ F}` (`TcDefs`).
Statements:
* `tc_cell_volume`: `cellImg` is measurable and has volume `|det A| · volume F` (so `4 |det A|` when
  `volume F = 4`, `tb_volume_fundCell`);
* `tc_cell_disjoint`: mapped cells of distinct lattice points are disjoint.
Used by `TcParityCount` (Voronoi packing bound) and `TcEllCount` (child count for every shift).

Proof plans.
* `tc_cell_volume` (25-50 lines): write the map as `x ↦ (O + A *ᵥ (bccHom k + s)) + (Matrix.toLin' A) x`
  (`Matrix.mulVec_add`, `Matrix.toLin'_apply`). The image is the translate `v +ᵥ (toLin' A '' F)`
  (`Set.image_image`, `Set.image_vadd`/`Set.vadd_set` as image). Volume: `MeasureTheory.measure_vadd` and
  `MeasureTheory.Measure.addHaar_image_linearMap volume (Matrix.toLin' A) F` with `LinearMap.det_toLin'`.
  Measurability: `A` is invertible, so `toLin' A` is a linear equivalence (`Matrix.toLinearEquiv'`/
  `Matrix.GeneralLinearGroup`, or `LinearEquiv.ofIsUnitDet`); its `toContinuousLinearEquiv.toHomeomorph`
  is a measurable embedding (`Homeomorph.measurableEmbedding`), `MeasurableEmbedding.measurableSet_image`; the
  translation by `measurableSet_vadd`/`MeasurableSet.const_add`... (`(Homeomorph.addLeft v).measurableEmbedding`).
* `tc_cell_disjoint` (15-30 lines): `Set.disjoint_left`; from `O + A *ᵥ (bccHom k + s + x) = O + A *ᵥ (bccHom k' +
  s + x')` get `bccHom k + x = bccHom k' + x'` (`Matrix.mulVec_injective_iff_isUnit`/multiply by `A⁻¹`:
  `Matrix.nonsing_inv_mul`, `Matrix.mulVec_mulVec`; `add_left_cancel`). Put `g = bccHom k + x`: `g - bccHom k = x ∈ F`
  and `g - bccHom k' = x' ∈ F`, so `k = k'` by `(hF g).unique` (`GwReach.IsFundCell`), contradicting `hkk`.
-/

open MeasureTheory Matrix

namespace GwPaper.Ct

private lemma tcci_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (O s : Fin 3 → ℝ) (F : Set (Fin 3 → ℝ))
    (k : Fin 3 → ℤ) :
    cellImg A O s F k =
      (fun y => (O + A *ᵥ (bccHom k + s)) + y) '' ((Matrix.toLin' A) '' F) := by
  unfold cellImg
  rw [Set.image_image]
  congr 1
  funext x
  simp only [Matrix.toLin'_apply, Matrix.mulVec_add]
  abel

theorem tc_cell_volume (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) (O s : Fin 3 → ℝ)
    (F : Set (Fin 3 → ℝ)) (hFm : MeasurableSet F) (k : Fin 3 → ℤ) :
    MeasurableSet (cellImg A O s F k) ∧ volume (cellImg A O s F k) = ENNReal.ofReal |A.det| * volume F := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  constructor
  · have : cellImg A O s F k = (fun y => A⁻¹ *ᵥ (y - O) - bccHom k - s) ⁻¹' F := by
      ext y
      simp only [cellImg, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have : A⁻¹ *ᵥ (O + A *ᵥ (bccHom k + s + x) - O) - bccHom k - s = x := by
          rw [add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
          abel
        rw [this]; exact hx
      · intro h
        refine ⟨_, h, ?_⟩
        have : A *ᵥ (bccHom k + s + (A⁻¹ *ᵥ (y - O) - bccHom k - s)) = y - O := by
          have : bccHom k + s + (A⁻¹ *ᵥ (y - O) - bccHom k - s) = A⁻¹ *ᵥ (y - O) := by abel
          rw [this, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
        rw [this]; abel
    rw [this]
    refine (Continuous.measurable ?_) hFm
    fun_prop
  · rw [tcci_eq, Set.image_add_left, MeasureTheory.measure_preimage_add,
      MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin']

theorem tc_cell_disjoint (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) (O s : Fin 3 → ℝ)
    (F : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (k k' : Fin 3 → ℤ) (hkk : k ≠ k') :
    Disjoint (cellImg A O s F k) (cellImg A O s F k') := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [Set.disjoint_left]
  rintro y ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
  have h1 : A *ᵥ (bccHom k' + s + x') = A *ᵥ (bccHom k + s + x) := add_left_cancel h
  have h2 : bccHom k' + s + x' = bccHom k + s + x := by
    have := congrArg (fun v => A⁻¹ *ᵥ v) h1
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec] using this
  set g := bccHom k + x with hg
  have e1 : g - bccHom k ∈ F := by simpa [hg] using hx
  have e2 : g - bccHom k' ∈ F := by
    have : g - bccHom k' = x' := by
      have : bccHom k' + x' = bccHom k + x := by
        have := h2
        have e : bccHom k' + s + x' = (bccHom k' + x') + s := by abel
        have e' : bccHom k + s + x = (bccHom k + x) + s := by abel
        rw [e, e'] at this
        exact add_right_cancel this
      rw [hg, ← this]; abel
    rw [this]; exact hx'
  exact hkk ((hF g).unique e1 e2)

end GwPaper.Ct
