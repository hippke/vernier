-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs
import GwQ4.Gauss

/-!
# CkRadLaw: `|x + A|²` is noncentral chi-square(4) under `chStd (Fin 4)`

## Plan
* `GwQ4.law_sumsq_eq_ncx2 A (twoF A).toNNReal` (`chStd (Fin 4)` is `Measure.pi (fun _ => gaussianReal 0 1)` by `rfl`;
  `twoF (x + A) = Σ (x_k + A_k)²`), `Measure.map_apply` with `measurableSet_Ici`, `GwQ1.ncx2_Ioi`.
* `Ici` vs `Ioi`: `ncx2` has no atoms (`Measure.sum` of `withDensity` measures: `withDensity_apply` on a singleton is 0).
* Cells: `{t₁ ≤ y < t₂} = Ici t₁ \ Ici t₂`, `measure_diff` (`Ici t₂ ⊆ Ici t₁`, finite measure),
  `ENNReal.ofReal_sub`.
Expected 60-120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- `ncx2 λ` has no atoms. -/
lemma ck_ncx2_singleton (lam : ℝ≥0) (x : ℝ) : GwQ1.ncx2 lam {x} = 0 := by
  unfold GwQ1.ncx2
  rw [Measure.sum_apply _ (measurableSet_singleton x)]
  refine ENNReal.tsum_eq_zero.2 fun j => ?_
  have h : GwQ1.chi2 (j + 1) {x} = 0 := by
    unfold GwQ1.chi2
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  rw [Measure.smul_apply, h, smul_zero]

/-- Right tail `[t, ∞)` of `ncx2 λ`. -/
lemma ck_ncx2_Ici (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    GwQ1.ncx2 lam (Set.Ici t) = ENNReal.ofReal (GwQ1.Qtail t lam) := by
  have hI : Set.Ici t = {t} ∪ Set.Ioi t := by
    rw [← Set.insert_eq, Set.insert_Ioi]
  rw [hI, measure_union (Set.disjoint_singleton_left.2 (fun h => lt_irrefl t h)) measurableSet_Ioi,
    ck_ncx2_singleton, zero_add, GwQ1.ncx2_Ioi lam ht]

/-- Nonnegativity of the tail series. -/
lemma ck_Qtail_nonneg {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) : 0 ≤ GwQ1.Qtail t lam := by
  unfold GwQ1.Qtail
  exact tsum_nonneg fun j => mul_nonneg (GwQ1.poisW_nonneg (by positivity) j) (GwQ1.chiSf_nonneg _ ht)

/-- The law of `twoF (· + A)` under `chStd (Fin 4)`. -/
lemma ck_map_twoF (A : V4) :
    (chStd (Fin 4)).map (fun x : V4 => twoF (x + A)) = GwQ1.ncx2 (Real.toNNReal (twoF A)) := by
  have hfun : (fun x : V4 => twoF (x + A)) = (fun x : Fin 4 → ℝ => ∑ k, (x k + A k) ^ 2) := by
    funext x
    rfl
  have h0 : 0 ≤ twoF A := Finset.sum_nonneg fun i _ => sq_nonneg (A i)
  have hnn : ∑ k, A k ^ 2 = ((Real.toNNReal (twoF A) : NNReal) : ℝ) := by
    rw [Real.coe_toNNReal _ h0]
    rfl
  rw [hfun]
  exact GwQ1.law_sumsq_eq_ncx2 A (Real.toNNReal (twoF A)) hnn

theorem ck_rad_tail (A : V4) {t : ℝ} (ht : 0 ≤ t) :
    chStd (Fin 4) {x | t ≤ twoF (x + A)} = ENNReal.ofReal (GwQ1.Qtail t (twoF A)) := by
  have hmeas : Measurable (fun x : V4 => twoF (x + A)) := by
    unfold twoF; fun_prop
  have h0 : 0 ≤ twoF A := Finset.sum_nonneg fun i _ => sq_nonneg (A i)
  calc chStd (Fin 4) {x | t ≤ twoF (x + A)}
      = chStd (Fin 4) ((fun x : V4 => twoF (x + A)) ⁻¹' Set.Ici t) := rfl
    _ = (chStd (Fin 4)).map (fun x : V4 => twoF (x + A)) (Set.Ici t) :=
        (Measure.map_apply hmeas measurableSet_Ici).symm
    _ = GwQ1.ncx2 (Real.toNNReal (twoF A)) (Set.Ici t) := by rw [ck_map_twoF]
    _ = ENNReal.ofReal (GwQ1.Qtail t ((Real.toNNReal (twoF A) : NNReal) : ℝ)) :=
        ck_ncx2_Ici _ ht
    _ = ENNReal.ofReal (GwQ1.Qtail t (twoF A)) := by rw [Real.coe_toNNReal _ h0]

theorem ck_rad_cell (A : V4) {t1 t2 : ℝ} (h0 : 0 ≤ t1) (h : t1 ≤ t2) :
    chStd (Fin 4) {x | t1 ≤ twoF (x + A) ∧ twoF (x + A) < t2} =
      ENNReal.ofReal (GwQ1.Qtail t1 (twoF A) - GwQ1.Qtail t2 (twoF A)) := by
  have hmeas : Measurable (fun x : V4 => twoF (x + A)) := by
    unfold twoF; fun_prop
  have hA : 0 ≤ twoF A := Finset.sum_nonneg fun i _ => sq_nonneg (A i)
  have ht2 : 0 ≤ t2 := le_trans h0 h
  have hset : {x : V4 | t1 ≤ twoF (x + A) ∧ twoF (x + A) < t2} =
      (fun x : V4 => twoF (x + A)) ⁻¹' (Set.Ici t1 \ Set.Ici t2) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_diff, Set.mem_Ici, not_le]
  have hsub : Set.Ici t2 ⊆ Set.Ici t1 := Set.Ici_subset_Ici.2 h
  rw [hset, ← Measure.map_apply hmeas (measurableSet_Ici.diff measurableSet_Ici), ck_map_twoF,
    measure_diff hsub measurableSet_Ici.nullMeasurableSet (by rw [ck_ncx2_Ici _ ht2]; exact ENNReal.ofReal_ne_top),
    ck_ncx2_Ici _ h0, ck_ncx2_Ici _ ht2, Real.coe_toNNReal _ hA,
    ENNReal.ofReal_sub _ (ck_Qtail_nonneg ht2 hA)]

end GwPaper.Cr
