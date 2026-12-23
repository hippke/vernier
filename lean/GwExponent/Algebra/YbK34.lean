-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbTriple
import GwExponent.Algebra.YbFubini
import GwExponent.Algebra.YbSlice

/-!
# Yb: density bounds for `k = 3` and `k = 4` on pieces with indices `0, 1, 2` (`YbK34`)

Mathematics.
* `k = 3`: `∫_piece φ(yeF ε x) ≤ 4/(δR³) ∫ φ` (`yb_triple_bound` with `S` the piece, `w = 0`, `T = univ`).
* `k = 4`: Fubini over the free coordinate `u = x₃ ∈ [c, c + 3R)`; for fixed `u` the slice `{t : snoc t u ∈ piece}` lies in
  the `k = 3` piece (`yb_piece_snoc`) and `yeF ε (snoc t u) = w_u + yeF ε' t` with `w_u = ε₃ p(u)` (`yb_yeF_snoc`), so
  the slice integral is `≤ 4/(δR³) ∫ φ`, and it vanishes for `u ∉ [c, c + 3R)` (`yb_piece_range`). Total
  `3R · 4/(δR³) = 12/(δR²)` (the frozen target allows `36 R^{-2}/δ`).

Proof plan.
`yb_density3` (about 10 lines): `simpa using yb_triple_bound ε hR hδ (yb_measurableSet_yePiece _ _ _ _ _ _) subset_rfl
0 MeasurableSet.univ (fun _ _ => trivial) φ hφ` (`zero_add`, `Measure.restrict_univ`).
`yb_density4` (about 70 lines):
1. `rw [← lintegral_indicator (yb_measurableSet_yePiece _ _ _ _ _ _)]`, then `yb_lintegral_snoc (n := 3)` with
   measurability `(hφ.comp (continuous of yeF).measurable).indicator _` (`yeF` is a finite sum of continuous maps:
   `continuous_finset_sum`, `Continuous.smul`, `continuous_apply`; or `Measurable` directly).
2. For each `u`: `S_u := (fun t => (Fin.snoc t u : Fin 4 → ℝ)) ⁻¹' piece`, measurable
   (`yb_measurable_snoc.comp (measurable_id.prodMk measurable_const)`); rewrite the inner integral as
   `∫⁻ t in S_u, φ (w_u + yeF (fun i => ε (Fin.castSucc i)) t)` (`lintegral_indicator`, `Set.indicator_comp_...`,
   `yb_yeF_snoc`).
3. If `u ∈ Set.Ico c (c + 3 * R)`: `yb_triple_bound` with `T = univ` (slice inclusion from `yb_piece_snoc` with `n = 0`).
   Otherwise `S_u = ∅` (`yb_piece_range` at index `Fin.last 3` with `Fin.snoc_last`) and the integral is `0`.
   So the inner integral is `≤ (Set.Ico c (c + 3 * R)).indicator (fun _ => ofReal (4/(δR³)) * ∫⁻ y, φ y) u`.
4. `lintegral_mono`, `lintegral_indicator_const measurableSet_Ico`, `Real.volume_Ico`, and
   `ofReal (3R) * ofReal (4/(δR³)) = ofReal (12/(δR²))` (`← ENNReal.ofReal_mul`, `field_simp`, `ring`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Density bound for `k = 3`, indices `0, 1, 2`. -/
theorem yb_density3 (ε : Fin 3 → Bool) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in yePiece (0 : Fin 3) 1 2 R c δ, φ (yeF ε x) ≤
      ENNReal.ofReal (4 / (δ * R ^ 3)) * ∫⁻ y, φ y := by
  simpa using yb_triple_bound ε hR hδ (yb_measurableSet_yePiece _ _ _ _ _ _) subset_rfl
    0 MeasurableSet.univ (fun _ _ => trivial) φ hφ

/-- `yeF ε` is continuous, hence measurable. -/
private lemma yb_measurable_yeF {k : ℕ} (ε : Fin k → Bool) : Measurable (yeF ε) := by
  unfold yeF
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : Measurable cubicp := by
    unfold cubicp
    fun_prop
  have hi : Measurable (fun x : Fin k → ℝ => x i) := measurable_pi_apply i
  exact (h.comp hi).const_smul (yeSgn (ε i))

/-- Density bound for `k = 4`, indices `0, 1, 2`. -/
theorem yb_density4 (ε : Fin 4 → Bool) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in yePiece (0 : Fin 4) 1 2 R c δ, φ (yeF ε x) ≤
      ENNReal.ofReal (12 / (δ * R ^ 2)) * ∫⁻ y, φ y := by
  set P := yePiece (0 : Fin 4) 1 2 R c δ with hP
  have hPm : MeasurableSet P := yb_measurableSet_yePiece _ _ _ _ _ _
  have hg : Measurable (fun x : Fin 4 → ℝ => φ (yeF ε x)) := hφ.comp (yb_measurable_yeF ε)
  rw [← lintegral_indicator hPm,
    yb_lintegral_snoc (n := 3) _ (hg.indicator hPm)]
  set K : ℝ≥0∞ := ENNReal.ofReal (4 / (δ * R ^ 3)) * ∫⁻ y, φ y with hK
  have hslice : ∀ u : ℝ, ∫⁻ t : Fin 3 → ℝ, P.indicator (fun x => φ (yeF ε x)) (Fin.snoc t u) ≤
      (Set.Ico c (c + 3 * R)).indicator (fun _ => K) u := by
    intro u
    set Su : Set (Fin 3 → ℝ) := (fun t => (Fin.snoc t u : Fin 4 → ℝ)) ⁻¹' P with hSu
    have hSum : MeasurableSet Su :=
      (yb_measurable_snoc.comp (measurable_id.prodMk measurable_const)) hPm
    have hrw : ∀ t : Fin 3 → ℝ, P.indicator (fun x => φ (yeF ε x)) (Fin.snoc t u) =
        Su.indicator (fun t => φ (yeSgn (ε (Fin.last 3)) • cubicp u +
          yeF (fun i => ε (Fin.castSucc i)) t)) t := by
      intro t
      by_cases ht : t ∈ Su
      · have : (Fin.snoc t u : Fin 4 → ℝ) ∈ P := ht
        rw [Set.indicator_of_mem this, Set.indicator_of_mem ht, yb_yeF_snoc]
      · have : (Fin.snoc t u : Fin 4 → ℝ) ∉ P := ht
        rw [Set.indicator_of_notMem this, Set.indicator_of_notMem ht]
    simp_rw [hrw]
    by_cases hu : u ∈ Set.Ico c (c + 3 * R)
    · rw [Set.indicator_of_mem hu, lintegral_indicator hSum]
      have hsub : Su ⊆ yePiece (0 : Fin 3) 1 2 R c δ := fun t ht => (yb_piece_snoc (n := 0) ht).1
      exact yb_triple_bound (fun i => ε (Fin.castSucc i)) hR hδ hSum hsub
        (yeSgn (ε (Fin.last 3)) • cubicp u) MeasurableSet.univ (fun _ _ => trivial) φ hφ
        |>.trans (by simp [hK])
    · have hemp : Su = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun t ht => hu ?_
        have := yb_piece_range (show (Fin.snoc t u : Fin 4 → ℝ) ∈ P from ht) (Fin.last 3)
        rwa [Fin.snoc_last] at this
      rw [Set.indicator_of_notMem hu, hemp]
      simp
  calc _ ≤ ∫⁻ u : ℝ, (Set.Ico c (c + 3 * R)).indicator (fun _ => K) u := lintegral_mono hslice
    _ = K * volume (Set.Ico c (c + 3 * R)) := by
        rw [lintegral_indicator_const measurableSet_Ico]
    _ = ENNReal.ofReal (12 / (δ * R ^ 2)) * ∫⁻ y, φ y := by
        rw [Real.volume_Ico, hK]
        have : c + 3 * R - c = 3 * R := by ring
        rw [this, mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
        ring

end GwExponent.Algebra
