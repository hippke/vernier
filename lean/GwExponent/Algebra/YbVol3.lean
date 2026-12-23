-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbFubini
import GwExponent.Algebra.YbSlice

/-!
# Yb: volume of a `k = 3` piece (`YbVol3`)

Mathematics. `|yePiece 0 1 2 R c δ| ≤ R · R · 2δR = 2R³δ` (`k = 3`): `x₀ ∈ [c, c+R)` (length `R`), `x₁ - x₀ ∈ [R, 2R]`
(length `R`), and `x₂ ∈ [x₀ + δR, x₀ + 2δR] ∪ [x₁ - 2δR, x₁ - δR]` (length `≤ 2δR`), since
`min(x₂ - x₀, x₁ - x₂) ∈ [δR, 2δR]`. (Tight: Monte Carlo in `piece_check.py`.)

Proof plan (about 80 lines).
1. `volume P = ∫⁻ x, P.indicator 1 x` (`lintegral_indicator_one`), `yb_lintegral_snoc' (n := 2)`:
   `= ∫⁻ t : Fin 2 → ℝ, ∫⁻ u, P.indicator 1 (snoc t u)`.
2. For fixed `t`: the `u`-section is contained in `Icc (t 0 + δR) (t 0 + 2δR) ∪ Icc (t 1 - 2δR) (t 1 - δR)` and is empty
   unless `t ∈ Q := {t | t 0 ∈ Ico c (c + R) ∧ t 1 - t 0 ∈ Icc R (2R)}` (unfold `yePiece`, `yeNearDist` with
   `Fin.snoc` evaluated at `0, 1, 2`: `rfl`/`simp [Fin.snoc]`; `le_min_iff`, `min_le_iff`). So the inner integral is
   `≤ Q.indicator (fun _ => ofReal (2δR)) t` (`lintegral_indicator_one`, `measure_mono`, `measure_union_le`,
   `Real.volume_Icc`).
3. `∫⁻ t, Q.indicator c₀ = c₀ * volume Q` (`lintegral_indicator_const`, `Q` measurable by `measurableSet_le` atoms).
4. `volume Q ≤ ofReal (R²)`: again `yb_lintegral_snoc' (n := 1)` on `Q.indicator 1`: for `s : Fin 1 → ℝ`, the
   `w`-section is `Icc (s 0 + R) (s 0 + 2R)` (measure `R`) if `s 0 ∈ Ico c (c+R)`, else empty; then
   `volume {s : Fin 1 → ℝ | s 0 ∈ Ico c (c + R)} = ofReal R` via `(volume_preserving_funUnique (Fin 1) ℝ)`
   (`MeasurePreserving.measure_preimage`, `Real.volume_Ico`).
5. Arithmetic `ofReal (2δR) * ofReal (R²) = ofReal (2R³δ)` (`← ENNReal.ofReal_mul`, `ring_nf`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The set `Q` of the first two coordinates `(x₀, x₁)` compatible with a `k = 3` piece. -/
private def ybQ (R c : ℝ) : Set (Fin 2 → ℝ) :=
  {t | t 0 ∈ Set.Ico c (c + R) ∧ t 1 - t 0 ∈ Set.Icc R (2 * R)}

private lemma ybQ_meas (R c : ℝ) : MeasurableSet (ybQ R c) := by
  unfold ybQ
  simp only [Set.mem_Ico, Set.mem_Icc, Set.ofPred_and]
  refine ((measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop)))

/-- `Q` has volume at most `R²`. -/
private lemma ybQ_volume {R : ℝ} (c : ℝ) (hR : 0 < R) : volume (ybQ R c) ≤ ENNReal.ofReal (R ^ 2) := by
  have hQ := ybQ_meas R c
  have h1 : volume (ybQ R c) = ∫⁻ t : Fin 2 → ℝ, (ybQ R c).indicator 1 t := by
    rw [lintegral_indicator_one hQ]
  rw [h1, yb_lintegral_snoc' (n := 1) _ ((measurable_one).indicator hQ)]
  have h2 : ∀ s : Fin 1 → ℝ, ∫⁻ w : ℝ, (ybQ R c).indicator (1 : (Fin (1 + 1) → ℝ) → ℝ≥0∞) (Fin.snoc s w)
      ≤ (Set.Ico c (c + R)).indicator (fun _ => ENNReal.ofReal R) (s 0) := by
    intro s
    have e0 : ∀ w : ℝ, (Fin.snoc s w : Fin (1 + 1) → ℝ) 0 = s 0 := by intro w; simp [Fin.snoc]
    have e1 : ∀ w : ℝ, (Fin.snoc s w : Fin (1 + 1) → ℝ) 1 = w := by intro w; simp [Fin.snoc]
    by_cases h0 : s 0 ∈ Set.Ico c (c + R)
    · rw [Set.indicator_of_mem h0]
      have hs : ∀ w : ℝ, (ybQ R c).indicator (1 : (Fin (1 + 1) → ℝ) → ℝ≥0∞) (Fin.snoc s w)
          ≤ (Set.Icc (s 0 + R) (s 0 + 2 * R)).indicator (1 : ℝ → ℝ≥0∞) w := by
        intro w
        by_cases hw : (Fin.snoc s w : Fin (1 + 1) → ℝ) ∈ ybQ R c
        · rw [Set.indicator_of_mem hw]
          have hw' := hw.2
          simp only [e0, e1, Set.mem_Icc] at hw'
          rw [Set.indicator_of_mem (show w ∈ Set.Icc (s 0 + R) (s 0 + 2 * R) from
            ⟨by linarith [hw'.1], by linarith [hw'.2]⟩)]
          exact le_rfl
        · rw [Set.indicator_of_notMem hw]; exact zero_le
      calc _ ≤ ∫⁻ w : ℝ, (Set.Icc (s 0 + R) (s 0 + 2 * R)).indicator (1 : ℝ → ℝ≥0∞) w := lintegral_mono hs
        _ = ENNReal.ofReal R := by
            rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
            congr 1; ring
    · rw [Set.indicator_of_notMem h0]
      refine le_of_eq_of_le (lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun w => ?_)) zero_le
      apply Set.indicator_of_notMem
      intro hw
      apply h0
      have := hw.1
      simpa only [e0] using this
  calc _ ≤ ∫⁻ s : Fin 1 → ℝ, (Set.Ico c (c + R)).indicator (fun _ => ENNReal.ofReal R) (s 0) :=
        lintegral_mono h2
    _ = ∫⁻ x : ℝ, (Set.Ico c (c + R)).indicator (fun _ => ENNReal.ofReal R) x := by
        have := (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp
          (f := fun x : ℝ => (Set.Ico c (c + R)).indicator (fun _ => ENNReal.ofReal R) x)
          (measurable_const.indicator measurableSet_Ico)
        exact this
    _ = ENNReal.ofReal (R ^ 2) := by
        rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul hR.le]
        congr 1; ring

/-- Volume of a `k = 3` piece: at most `2 R³ δ`. -/
theorem yb_volume3 {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    volume (yePiece (0 : Fin 3) 1 2 R c δ) ≤ ENNReal.ofReal (2 * R ^ 3 * δ) := by
  have hP := yb_measurableSet_yePiece (0 : Fin 3) 1 2 R c δ
  have h1 : volume (yePiece (0 : Fin 3) 1 2 R c δ) = ∫⁻ x : Fin 3 → ℝ, (yePiece (0 : Fin 3) 1 2 R c δ).indicator 1 x := by
    rw [lintegral_indicator_one hP]
  rw [h1, yb_lintegral_snoc' (n := 2) _ ((measurable_one).indicator hP)]
  set A : ℝ → Set ℝ := fun a => Set.Icc (a + δ * R) (a + 2 * δ * R) with hA
  have h2 : ∀ t : Fin 2 → ℝ, ∫⁻ u : ℝ, (yePiece (0 : Fin (2 + 1)) 1 2 R c δ).indicator (1 : (Fin (2 + 1) → ℝ) → ℝ≥0∞) (Fin.snoc t u)
      ≤ (ybQ R c).indicator (fun _ => ENNReal.ofReal (2 * δ * R)) t := by
    intro t
    by_cases ht : t ∈ ybQ R c
    · rw [Set.indicator_of_mem ht]
      have hsub : ∀ u : ℝ, (yePiece (0 : Fin (2 + 1)) 1 2 R c δ).indicator (1 : (Fin (2 + 1) → ℝ) → ℝ≥0∞) (Fin.snoc t u)
          ≤ (Set.Icc (t 0 + δ * R) (t 0 + 2 * δ * R) ∪ Set.Icc (t 1 - 2 * δ * R) (t 1 - δ * R)).indicator 1 u := by
        intro u
        by_cases hu : (Fin.snoc t u : Fin (2 + 1) → ℝ) ∈ yePiece (0 : Fin (2 + 1)) 1 2 R c δ
        · rw [Set.indicator_of_mem hu]
          have l0 : (Fin.snoc t u : Fin (2 + 1) → ℝ) 0 = t 0 := by simp [Fin.snoc]
          have l1 : (Fin.snoc t u : Fin (2 + 1) → ℝ) 1 = t 1 := by simp [Fin.snoc]
          have l2 : (Fin.snoc t u : Fin (2 + 1) → ℝ) 2 = u := by simp [Fin.snoc]
          simp only [yePiece, Set.mem_ofPred_eq, yeNearDist, l0, l1, l2] at hu
          obtain ⟨-, -, -, -, -, -, h7, h8⟩ := hu
          have : u ∈ Set.Icc (t 0 + δ * R) (t 0 + 2 * δ * R) ∪ Set.Icc (t 1 - 2 * δ * R) (t 1 - δ * R) := by
            rcases le_total (u - t 0) (t 1 - u) with h | h
            · rw [min_eq_left h] at h7 h8
              exact Or.inl ⟨by linarith, by linarith⟩
            · rw [min_eq_right h] at h7 h8
              exact Or.inr ⟨by linarith, by linarith⟩
          rw [Set.indicator_of_mem this]; rfl
        · rw [Set.indicator_of_notMem hu]; exact zero_le
      calc _ ≤ ∫⁻ u : ℝ, (Set.Icc (t 0 + δ * R) (t 0 + 2 * δ * R) ∪ Set.Icc (t 1 - 2 * δ * R) (t 1 - δ * R)).indicator 1 u :=
            lintegral_mono hsub
        _ = volume (Set.Icc (t 0 + δ * R) (t 0 + 2 * δ * R) ∪ Set.Icc (t 1 - 2 * δ * R) (t 1 - δ * R)) := by
            rw [lintegral_indicator_one (measurableSet_Icc.union measurableSet_Icc)]
        _ ≤ volume (Set.Icc (t 0 + δ * R) (t 0 + 2 * δ * R)) + volume (Set.Icc (t 1 - 2 * δ * R) (t 1 - δ * R)) :=
            measure_union_le _ _
        _ = ENNReal.ofReal (δ * R) + ENNReal.ofReal (δ * R) := by
            rw [Real.volume_Icc, Real.volume_Icc]
            congr 2 <;> ring
        _ = ENNReal.ofReal (2 * δ * R) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    · rw [Set.indicator_of_notMem ht]
      refine le_of_eq_of_le ?_ zero_le
      have : ∀ u : ℝ, (yePiece (0 : Fin (2 + 1)) 1 2 R c δ).indicator (1 : (Fin (2 + 1) → ℝ) → ℝ≥0∞) (Fin.snoc t u) = 0 := by
        intro u
        apply Set.indicator_of_notMem
        intro hu
        apply ht
        have l0 : (Fin.snoc t u : Fin (2 + 1) → ℝ) 0 = t 0 := by simp [Fin.snoc]
        have l1 : (Fin.snoc t u : Fin (2 + 1) → ℝ) 1 = t 1 := by simp [Fin.snoc]
        simp only [yePiece, Set.mem_ofPred_eq, l0, l1] at hu
        obtain ⟨-, h2, h3, h4, h5, -⟩ := hu
        exact ⟨⟨h4, h5⟩, ⟨h2, h3⟩⟩
      simp [this]
  calc _ ≤ ∫⁻ t : Fin 2 → ℝ, (ybQ R c).indicator (fun _ => ENNReal.ofReal (2 * δ * R)) t := lintegral_mono h2
    _ = ENNReal.ofReal (2 * δ * R) * volume (ybQ R c) := by
        rw [lintegral_indicator_const (ybQ_meas R c)]
    _ ≤ ENNReal.ofReal (2 * δ * R) * ENNReal.ofReal (R ^ 2) := by gcongr; exact ybQ_volume c hR
    _ = ENNReal.ofReal (2 * R ^ 3 * δ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end GwExponent.Algebra
