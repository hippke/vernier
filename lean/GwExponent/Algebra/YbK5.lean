-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbK5Slice
import GwExponent.Algebra.YbStripArea

/-!
# Yb: density bound for `k = 5` with nonzero net sign, indices `0, 1, 2` (`YbK5`)

Mathematics (EXTENSION.md B1, "k = 5"). Fubini over the free pair, the slice bound `YbK5Slice`, and Tonelli to move the
output integral outside:
  `∫_piece φ(yeF ε x) = ∫_v ∫_u ∫_t 1_piece φ ≤ 4/(δR³) ∫_v ∫_u ∫_y 1[(u,v) ∈ Strip(y₁)] φ(y)`
  `= 4/(δR³) ∫_y φ(y) · area(Strip(y₁)) ≤ 4/(δR³) · 156 δR² ∫ φ = 624/R ∫ φ`
(the frozen target allows `1000/R`).

Proof plan (about 90 lines).
1. `rw [← lintegral_indicator (yb_measurableSet_yePiece _ _ _ _ _ _)]`; `yb_lintegral_snoc (n := 4)`, then inside
   (`lintegral_congr`) `yb_lintegral_snoc (n := 3)` applied to `fun s => indicator (Fin.snoc s v)` (measurable: indicator
   of a measurable set composed with `yb_measurable_snoc`). Now `∫⁻ v, ∫⁻ u, ∫⁻ t, ind (snoc (snoc t u) v)`.
2. `lintegral_mono` twice with `yb_k5_slice`; `lintegral_const_mul'` twice (`ENNReal.ofReal_ne_top`) to pull out
   `ofReal (4/(δR³))`.
3. Swap: for the integrand `g y u v := (ybStrip ε R c δ y.1).indicator (fun _ => φ y) (u, v)` (`= φ y * indicator 1`,
   `Set.indicator_mul_left`-style, measurable jointly by `hφ` and `yb_measurable_strip_ind`),
   `∫⁻ v, ∫⁻ u, ∫⁻ y, g = ∫⁻ y, ∫⁻ v, ∫⁻ u, g` by `lintegral_lintegral_swap` (inner pair, for each `v`) and once more
   (outer pair), with `AEMeasurable` from the joint measurability (compose with the measurable reshufflings of
   triples `(y, u, v)`; `Measurable.comp`, `measurable_fst`, `measurable_snd`, `Measurable.prodMk`).
4. `∫⁻ v, ∫⁻ u, φ y * ind 1 (u, v) = φ y * ∫⁻ v, ∫⁻ u, ind 1 (u, v)` (`lintegral_const_mul` twice), bounded by
   `φ y * ofReal (156 δ R²)` (`yb_strip_lintegral`), then `lintegral_mul_const`.
5. Arithmetic `ofReal (4/(δR³)) * ofReal (156 δR²) = ofReal (624/R)` (`← ENNReal.ofReal_mul`, `field_simp`, `ring`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- `yeF ε` is a finite sum of continuous maps, hence measurable. -/
private lemma yb5_measurable_yeF {k : ℕ} (ε : Fin k → Bool) : Measurable (yeF ε) := by
  unfold yeF
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : Measurable cubicp := by
    unfold cubicp
    fun_prop
  exact (h.comp (measurable_pi_apply i)).const_smul (yeSgn (ε i))

/-- The strip indicator with value `φ y` is `φ y` times the strip indicator with value `1`. -/
private lemma yb5_ind_eq (S : Set (ℝ × ℝ)) (a : ℝ≥0∞) (p : ℝ × ℝ) :
    S.indicator (fun _ => a) p = a * S.indicator (fun _ => (1 : ℝ≥0∞)) p := by
  by_cases h : p ∈ S <;> simp [h]

/-- Density bound for `k = 5` with nonzero net sign, indices `0, 1, 2`. -/
theorem yb_density5 (ε : Fin 5 → Bool) (hε : yeNet ε ≠ 0) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in yePiece (0 : Fin 5) 1 2 R c δ, φ (yeF ε x) ≤ ENNReal.ofReal (624 / R) * ∫⁻ y, φ y := by
  set P := yePiece (0 : Fin 5) 1 2 R c δ with hPdef
  have hP : MeasurableSet P := yb_measurableSet_yePiece _ _ _ _ _ _
  set ind := P.indicator (fun x => φ (yeF ε x)) with hind
  have hindm : Measurable ind := (hφ.comp (yb5_measurable_yeF ε)).indicator hP
  set S : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    (ybStrip ε R c δ p.1.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2 with hSdef
  have hSm : Measurable S := yb_measurable_strip_ind ε R c δ
  set H : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun p => φ p.1 * S p with hHdef
  have hHm : Measurable H := (hφ.comp measurable_fst).mul hSm
  set C := ENNReal.ofReal (4 / (δ * R ^ 3)) with hC
  -- Step 1: Fubini over the free pair.
  have h1 : ∫⁻ x in P, φ (yeF ε x) =
      ∫⁻ v : ℝ, ∫⁻ u : ℝ, ∫⁻ t : Fin 3 → ℝ, ind (Fin.snoc (Fin.snoc t u : Fin 4 → ℝ) v) := by
    rw [← lintegral_indicator hP, yb_lintegral_snoc (n := 4) ind hindm]
    refine lintegral_congr fun v => ?_
    exact yb_lintegral_snoc (n := 3) (fun s => ind (Fin.snoc s v))
      (hindm.comp (yb_measurable_snoc.comp (measurable_id.prodMk measurable_const)))
  -- Step 2: the slice bound.
  have h2 : ∫⁻ v : ℝ, ∫⁻ u : ℝ, ∫⁻ t : Fin 3 → ℝ, ind (Fin.snoc (Fin.snoc t u : Fin 4 → ℝ) v) ≤
      ∫⁻ v : ℝ, ∫⁻ u : ℝ, C * ∫⁻ y, H (y, (u, v)) := by
    refine lintegral_mono fun v => lintegral_mono fun u => ?_
    have := yb_k5_slice ε (c := c) hR hδ φ hφ u v
    simpa only [hHdef, hSdef, ← yb5_ind_eq] using this
  have h2' : ∫⁻ v : ℝ, ∫⁻ u : ℝ, C * ∫⁻ y, H (y, (u, v)) =
      C * ∫⁻ v : ℝ, ∫⁻ u : ℝ, ∫⁻ y, H (y, (u, v)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun v => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Step 3: Tonelli, output integral outside.
  have h3 : ∫⁻ v : ℝ, ∫⁻ u : ℝ, ∫⁻ y, H (y, (u, v)) = ∫⁻ y, ∫⁻ v : ℝ, ∫⁻ u : ℝ, H (y, (u, v)) := by
    have hin : ∀ v : ℝ, ∫⁻ u : ℝ, ∫⁻ y, H (y, (u, v)) = ∫⁻ y, ∫⁻ u : ℝ, H (y, (u, v)) := fun v =>
      lintegral_lintegral_swap (hHm.comp (measurable_snd.prodMk
        (measurable_fst.prodMk measurable_const))).aemeasurable
    rw [lintegral_congr hin]
    refine lintegral_lintegral_swap ?_
    have : Measurable (fun q : ℝ × (ℝ × ℝ × ℝ) => ∫⁻ u : ℝ, H (q.2, (u, q.1))) :=
      Measurable.lintegral_prod_right' (f := fun r : (ℝ × (ℝ × ℝ × ℝ)) × ℝ => H (r.1.2, (r.2, r.1.1)))
        (hHm.comp (by fun_prop))
    exact this.aemeasurable
  -- Step 4: strip area.
  have h4 : ∀ y : ℝ × ℝ × ℝ, ∫⁻ v : ℝ, ∫⁻ u : ℝ, H (y, (u, v)) ≤
      φ y * ENNReal.ofReal (156 * δ * R ^ 2) := by
    intro y
    have hSu : ∀ v : ℝ, Measurable (fun u : ℝ => S (y, (u, v))) := fun v =>
      hSm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hSv : Measurable (fun v : ℝ => ∫⁻ u : ℝ, S (y, (u, v))) :=
      Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => S (y, (q.2, q.1)))
        (hSm.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
    calc ∫⁻ v : ℝ, ∫⁻ u : ℝ, H (y, (u, v))
        = ∫⁻ v : ℝ, φ y * ∫⁻ u : ℝ, S (y, (u, v)) :=
          lintegral_congr fun v => by
            simp only [hHdef]
            exact lintegral_const_mul _ (hSu v)
      _ = φ y * ∫⁻ v : ℝ, ∫⁻ u : ℝ, S (y, (u, v)) := lintegral_const_mul _ hSv
      _ ≤ φ y * ENNReal.ofReal (156 * δ * R ^ 2) := by
          gcongr
          exact yb_strip_lintegral ε hε hR hδ y.1
  -- Step 5: assemble and do the arithmetic.
  have h5 : C * ENNReal.ofReal (156 * δ * R ^ 2) = ENNReal.ofReal (624 / R) := by
    rw [hC, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  calc ∫⁻ x in P, φ (yeF ε x)
      ≤ C * ∫⁻ v : ℝ, ∫⁻ u : ℝ, ∫⁻ y, H (y, (u, v)) := by rw [h1, ← h2']; exact h2
    _ = C * ∫⁻ y, ∫⁻ v : ℝ, ∫⁻ u : ℝ, H (y, (u, v)) := by rw [h3]
    _ ≤ C * ∫⁻ y, φ y * ENNReal.ofReal (156 * δ * R ^ 2) := by gcongr with y; exact h4 y
    _ = ENNReal.ofReal (624 / R) * ∫⁻ y, φ y := by
      rw [lintegral_mul_const _ hφ, ← h5]
      ring

end GwExponent.Algebra
