-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcDefs

/-!
# Yc package `YcMeas`: measurability, continuity and the finite union bound

Statements:
* `yc_cubicp_continuous`, `yc_yeF_continuous`, `yc_yeF_measurable`: `cubicp` and `yeF ε` are continuous.
* `yc_yePhase_continuous`: `λ ↦ e^{2πi λ·y}` is continuous.
* `yc_piece_measurableSet`, `yc_class_measurableSet`, `yc_Q_measurableSet`, `yc_cube_measurableSet`,
  `yc_disc_measurableSet`, `yc_box1_measurableSet`, `yc_box2_measurableSet`: the sets of part Yc are measurable.
* `yc_extG_continuous`: `yeExtG ν F g` is continuous for `g ∈ L¹(ν)` and measurable `F`.
* `yc_lintegral_biUnion_le`: `∫⁻_{⋃_{j∈S} P j} h ≤ ∑_{j∈S} ∫⁻_{P j} h` (no disjointness, no measurability).

Source: bookkeeping for EXTENSION.md sect. B2.

Proof plan:
* `yc_cubicp_continuous`: `unfold cubicp; fun_prop` (or `Continuous.prodMk` of `continuous_id`, `continuous_pow`).
* `yc_yeF_continuous`: `unfold yeF`; `continuous_finset_sum _ (fun i _ => (continuous_const.smul
  (yc_cubicp_continuous.comp (continuous_apply i))))`. `yc_yeF_measurable := (yc_yeF_continuous ε).measurable`.
* `yc_yePhase_continuous`: `unfold yePhase dot3; fun_prop` (`Complex.continuous_exp`, `Complex.continuous_ofReal`).
* `yc_piece_measurableSet`: `unfold yePiece yeNearDist`; write the set as a finite intersection
  (`Set.setOf_and`, `Set.setOf_forall`) and use `MeasurableSet.inter`, `MeasurableSet.iInter`,
  `measurableSet_le`, `measurableSet_lt` with `measurable_pi_apply`, `Measurable.sub`, `Measurable.min`,
  `measurable_const`, `Measurable.const_mul`. (Or: each piece is the intersection of closed sets and one
  `x a < c + R` open set; `IsClosed.measurableSet`, `IsOpen.measurableSet`.)
* `yc_class_measurableSet`: `Finset.measurableSet_biUnion _ (fun j _ => yc_piece_measurableSet ..)`.
  `yc_Q_measurableSet`: unfold `ycQ`, apply the class lemma.
* `yc_cube_measurableSet`: `MeasurableSet.univ_pi (fun _ => measurableSet_Icc)`.
  `yc_disc_measurableSet`: `(yc_cube_measurableSet k T).diff (Finset.measurableSet_biUnion _ ..)`.
* `yc_box1_measurableSet`: `measurableSet_le` with `(measurable_fst.div_const R).sub_const ...` composed
  with `abs` (`Measurable.abs` or `continuous_abs.measurable.comp`); `yc_box2_measurableSet`: intersection of two
  such sets (`MeasurableSet.inter`), using `measurable_snd.fst` for `y.2.1`.
* `yc_extG_continuous`: `unfold yeExtG`; `continuous_of_dominated` with `bound x = ‖g x‖`:
  (i) for every `λ`, `AEStronglyMeasurable (fun x => g x * yePhase λ (F x)) ν` from
  `hg.aestronglyMeasurable.mul ((yc_yePhase_continuous' λ).comp_measurable hF).aestronglyMeasurable` where the
  map `y ↦ yePhase λ y` is continuous (`unfold yePhase dot3; fun_prop`);
  (ii) `‖g x * yePhase λ (F x)‖ = ‖g x‖` since `‖yePhase λ y‖ = 1` (`Complex.norm_exp_ofReal_mul_I` after
  rewriting `2π i t = (2πt) i`, `norm_mul`); (iii) `hg.norm`; (iv) continuity in `λ` for fixed `x`:
  `continuous_const.mul (yc_yePhase_continuous (F x))`.
* `yc_lintegral_biUnion_le`: `classical`; `Finset.induction_on S`; empty: `simp`; insert:
  `Finset.set_biUnion_insert`, `lintegral_union_le`, `Finset.sum_insert`, `add_le_add le_rfl ih`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_cubicp_continuous : Continuous cubicp := by
  unfold cubicp; fun_prop

theorem yc_yeF_continuous {k : ℕ} (ε : Fin k → Bool) : Continuous (yeF ε) := by
  unfold yeF
  exact continuous_finsetSum _ (fun i _ =>
    ((yc_cubicp_continuous.comp (continuous_apply i)).const_smul (yeSgn (ε i))))

theorem yc_yeF_measurable {k : ℕ} (ε : Fin k → Bool) : Measurable (yeF ε) := by
  exact (yc_yeF_continuous ε).measurable

theorem yc_yePhase_continuous (y : ℝ × ℝ × ℝ) : Continuous (fun lam => yePhase lam y) := by
  unfold yePhase dot3; fun_prop

theorem yc_piece_measurableSet {k : ℕ} (a b m : Fin k) (R c δ : ℝ) :
    MeasurableSet (yePiece a b m R c δ) := by
  unfold yePiece yeNearDist
  measurability

theorem yc_class_measurableSet {k : ℕ} (a b m : Fin k) (R δ : ℝ) (J : ℕ) :
    MeasurableSet (ycClass a b m R δ J) := by
  unfold ycClass
  exact Finset.measurableSet_biUnion _ (fun j _ => yc_piece_measurableSet a b m R ((j : ℝ) * R) δ)

theorem yc_Q_measurableSet (k : ℕ) (T : ℝ) (c : YcIdx k) : MeasurableSet (ycQ k T c) := by
  unfold ycQ
  exact yc_class_measurableSet _ _ _ _ _ _

theorem yc_cube_measurableSet (k : ℕ) (T : ℝ) : MeasurableSet (yeCube k T) := by
  unfold yeCube
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem yc_disc_measurableSet (k : ℕ) (T : ℝ) : MeasurableSet (ycDisc k T) := by
  unfold ycDisc
  exact (yc_cube_measurableSet k T).diff (Finset.measurableSet_biUnion _ (fun c _ => yc_Q_measurableSet k T c))

theorem yc_box1_measurableSet {k : ℕ} (ε : Fin k → Bool) (R : ℝ) (j : ℤ) :
    MeasurableSet (ycBox1 ε R j) := by
  unfold ycBox1
  have h : Measurable fun y : ℝ × ℝ × ℝ => |y.1 / R - (yeNet ε : ℝ) * j| :=
    ((measurable_fst.div_const R).sub_const _).abs
  exact measurableSet_le h measurable_const

theorem yc_box2_measurableSet {k : ℕ} (ε : Fin k → Bool) (R : ℝ) (j l : ℤ) :
    MeasurableSet (ycBox2 ε R j l) := by
  unfold ycBox2
  have h1 : Measurable fun y : ℝ × ℝ × ℝ => |y.1 / R - (yeNet ε : ℝ) * ((j : ℝ) + l)| :=
    ((measurable_fst.div_const R).sub_const _).abs
  have h2 : Measurable fun y : ℝ × ℝ × ℝ =>
      |y.2.1 / R ^ 2 - (y.1 / R) ^ 2 / (4 * (yeNet ε : ℝ)) - (yeNet ε : ℝ) * ((j : ℝ) - l) ^ 2 / 4| := by
    fun_prop
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 (by fun_prop))

/-- The phase `e^{2πi λ·y}` is continuous in `y` (for fixed `λ`). -/
theorem yc_yePhase_cont_y (lam : ℝ × ℝ × ℝ) : Continuous (fun y => yePhase lam y) := by
  unfold yePhase dot3; fun_prop

/-- The phase factor has modulus one. -/
theorem yc_norm_yePhase (lam y : ℝ × ℝ × ℝ) : ‖yePhase lam y‖ = 1 := by
  unfold yePhase
  have h : (2 * Real.pi * Complex.I * (dot3 lam y : ℂ)) =
      ((2 * Real.pi * dot3 lam y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem yc_extG_continuous {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ)
    (hF : Measurable F) (g : X → ℂ) (hg : Integrable g ν) : Continuous (yeExtG ν F g) := by
  unfold yeExtG
  refine MeasureTheory.continuous_of_dominated (bound := fun x => ‖g x‖) (fun lam => ?_) (fun lam => ?_) hg.norm (Filter.Eventually.of_forall fun x => ?_)
  · exact hg.aestronglyMeasurable.mul ((yc_yePhase_cont_y lam).measurable.comp hF).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by rw [norm_mul, yc_norm_yePhase, mul_one]
  · exact continuous_const.mul (yc_yePhase_continuous (F x))

theorem yc_lintegral_biUnion_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (S : Finset ι)
    (P : ι → Set α) (h : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ j ∈ S, P j, h x ∂μ ≤ ∑ j ∈ S, ∫⁻ x in P j, h x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

end GwExponent.Algebra
