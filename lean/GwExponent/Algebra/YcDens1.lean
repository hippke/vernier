-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcPieceDens
import GwExponent.Algebra.YcBox1
import GwExponent.Algebra.YcMeas

/-!
# Yc package `YcDens1`: density of one class

Statement `yc_class_density` (`3 ≤ k ≤ 5`, `yeNet ε ≠ 0`, distinct `a, b, m`, `R > 0`, `0 < δ ≤ 1/2`, any `J`):
for every measurable `φ ≥ 0`,
`∫⁻_{ycClass a b m R δ J} φ(yeF ε x) dx ≤ ycN1 · ycD k R δ · ∫⁻ φ`,
i.e. the push-forward of Lebesgue measure on the class has density `≤ 61 · ycD k R δ`.

Source: architect plan step 2 (`∫_{class} φ(F) = ∑_j ∫_{piece_j} (φ·1_{box_j})(F)`, `∑_j 1_{box_j} ≤ 61`).

Proof plan (`P j = yePiece a b m R (jR) δ`, `S = Finset.Icc (-J) J`, `D = ycD k R δ`, `B j = ycBox1 ε R j`):
1. `unfold ycClass`; `yc_lintegral_biUnion_le`: `≤ ∑_{j∈S} ∫⁻_{P j} φ(F x)`.
2. For each `j`: `∫⁻_{P j} φ(F x) = ∫⁻_{P j} (B j).indicator φ (F x)` (`setLIntegral_congr_fun
   (yc_piece_measurableSet ..)` with `Set.indicator_of_mem (yc_box1_mem hk5 ε hR j hx)`), then
   `≤ ofReal D * ∫⁻ (B j).indicator φ` by `yc_piece_density` applied to `(B j).indicator φ`
   (measurable: `hφ.indicator (yc_box1_measurableSet ..)`).
3. `∑_j ofReal D * ∫⁻ (B j).indicator φ = ofReal D * ∫⁻ ∑_j (B j).indicator φ` (`Finset.mul_sum`,
   `lintegral_finsetSum` with measurability as in 2).
4. Pointwise `∑_j (B j).indicator φ y = φ y * ∑_j (B j).indicator 1 y ≤ φ y * ofReal ycN1`
   (`Set.indicator_mul_right`/`Set.indicator_apply`, `Finset.mul_sum`, `yc_box1_sum`, `mul_le_mul_left'`);
   `lintegral_mono`, `lintegral_mul_const` (or `lintegral_const_mul`).
5. Constants: `ofReal (ycN1 * D) = ofReal ycN1 * ofReal D` (`ENNReal.ofReal_mul (by norm_num [ycN1])`), `mul_comm`,
   `mul_assoc`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- On one piece `P j`, the integrand `φ(F x)` may be replaced by `1_{box_j}(F x) φ(F x)`: the image
`F x` lies in `ycBox1 ε R j` for every `x` of the piece (`yc_box1_mem`). -/
private theorem yc1_piece_eq_box {k : ℕ} (hk5 : k ≤ 5) (ε : Fin k → Bool) {a b m : Fin k} {R δ : ℝ}
    (hR : 0 < R) (j : ℤ) (φ : ℝ × ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ x in yePiece a b m R ((j : ℝ) * R) δ, φ (yeF ε x) =
      ∫⁻ x in yePiece a b m R ((j : ℝ) * R) δ, (ycBox1 ε R j).indicator φ (yeF ε x) := by
  refine setLIntegral_congr_fun (yc_piece_measurableSet a b m R _ δ) ?_
  intro x hx
  exact (Set.indicator_of_mem (yc_box1_mem hk5 ε hR j hx) φ).symm

/-- Pointwise: `∑_{j∈S} 1_{box_j}(y) φ(y) ≤ ycN1 φ(y)` (the overlap bound `yc_box1_sum`). -/
private theorem yc1_sum_indicator_le {k : ℕ} (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) (R : ℝ)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (S : Finset ℤ) (y : ℝ × ℝ × ℝ) :
    ∑ j ∈ S, (ycBox1 ε R j).indicator φ y ≤ ENNReal.ofReal ycN1 * φ y := by
  calc ∑ j ∈ S, (ycBox1 ε R j).indicator φ y
      = ∑ j ∈ S, φ y * (ycBox1 ε R j).indicator (fun _ => (1 : ℝ≥0∞)) y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hy : y ∈ ycBox1 ε R j <;> simp [hy]
    _ = φ y * ∑ j ∈ S, (ycBox1 ε R j).indicator (fun _ => (1 : ℝ≥0∞)) y := (Finset.mul_sum ..).symm
    _ ≤ φ y * ENNReal.ofReal ycN1 := mul_le_mul_of_nonneg_left (yc_box1_sum ε hε R y S) zero_le
    _ = ENNReal.ofReal ycN1 * φ y := mul_comm _ _

theorem yc_class_density {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) (ε : Fin k → Bool) (hε : yeNet ε ≠ 0)
    {a b m : Fin k} (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (J : ℕ) (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in ycClass a b m R δ J, φ (yeF ε x) ≤ ENNReal.ofReal (ycN1 * ycD k R δ) * ∫⁻ y, φ y := by
  have hN1 : (0 : ℝ) ≤ ycN1 := by norm_num [ycN1]
  have hψ : ∀ j : ℤ, Measurable ((ycBox1 ε R j).indicator φ) :=
    fun j => hφ.indicator (yc_box1_measurableSet ε R j)
  -- union bound over the pieces of the class
  unfold ycClass
  refine (yc_lintegral_biUnion_le volume _ (fun j : ℤ => yePiece a b m R ((j : ℝ) * R) δ)
    (fun x => φ (yeF ε x))).trans ?_
  -- each piece: Yb's density bound applied to the box-restricted function
  have hpiece : ∀ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      ∫⁻ x in yePiece a b m R ((j : ℝ) * R) δ, φ (yeF ε x) ≤
        ENNReal.ofReal (ycD k R δ) * ∫⁻ y, (ycBox1 ε R j).indicator φ y := by
    intro j _
    exact (yc1_piece_eq_box hk5 ε hR j φ).trans_le
      (yc_piece_density hk3 hk5 ε hε hab ham hbm hR hδ hδ2 _ (hψ j))
  refine (Finset.sum_le_sum hpiece).trans ?_
  -- integrate the sum of the box-restricted functions
  have hint : ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), ENNReal.ofReal (ycD k R δ) *
      ∫⁻ y, (ycBox1 ε R j).indicator φ y =
      ENNReal.ofReal (ycD k R δ) * ∫⁻ y, ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        (ycBox1 ε R j).indicator φ y := by
    rw [lintegral_finsetSum _ (fun j _ => hψ j), Finset.mul_sum]
  rw [hint]
  -- overlap bound ∑_j 1_{box_j} ≤ ycN1
  have hpt : ∫⁻ y, ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), (ycBox1 ε R j).indicator φ y ≤
      ∫⁻ y, ENNReal.ofReal ycN1 * φ y :=
    lintegral_mono fun y => yc1_sum_indicator_le ε hε R φ _ y
  have hconst : ∫⁻ y, ENNReal.ofReal ycN1 * φ y = ENNReal.ofReal ycN1 * ∫⁻ y, φ y :=
    lintegral_const_mul _ hφ
  calc ENNReal.ofReal (ycD k R δ) * ∫⁻ y, ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        (ycBox1 ε R j).indicator φ y
      ≤ ENNReal.ofReal (ycD k R δ) * (ENNReal.ofReal ycN1 * ∫⁻ y, φ y) :=
        mul_le_mul_of_nonneg_left (hpt.trans hconst.le) zero_le
    _ = ENNReal.ofReal (ycN1 * ycD k R δ) * ∫⁻ y, φ y := by
        rw [ENNReal.ofReal_mul hN1]
        ring

end GwExponent.Algebra
