-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhCoords
import GwExponent.Algebra.YhDuality
import GwExponent.Algebra.YdMain
import GwExponent.Algebra.YhSBound

/-!
# Yh package: from the four-time integral of `|φ̂ ∘ F|²` to the weighted restriction profile

Source: EXTENSION.md sect. C: "For the actual pushforward of `f dt`, the last norm is at most `C ‖f‖₂` by fiber Cauchy–Schwarz
and the density bound." Dual form: on `{1 ≤ H ≤ 2, |s| ≤ M}`, `∫ |φ̂(F x)|² dx ≤ 32 ∫_{-M}^{M} W(s) u_φ(s) ds`.

* `yh_yeS_measurable`: `yeS` is measurable (`unfold yeS`, `Measurable.div`, `Measurable.sub`, `Measurable.pow_const`,
  `measurable_fst`, `measurable_snd`; or `fun_prop` with `measurability`).
* `yh_unit_dens`. Plan (about 100 lines):
  1. Let `Φ y = Set.indicator {y | |yeS y| ≤ M} (fun y => ‖kerFT φ y‖ₑ ^ 2) y`; measurable (`yh_kerFT_continuous` needs
     integrability: use `hφ1`; `measurableSet_le` with `yh_yeS_measurable`). The left side equals
     `∫⁻ x in {1 ≤ H ≤ 2}, Φ (yeF yeEps4 x)` (`setOf_and` → `∩`, `Measure.restrict_restrict`, `lintegral_indicator`, or
     `setLIntegral_congr` with `Set.indicator_of_mem`; measurability of the sets: `yh_yeF_continuous`).
  2. `yd_four_density Φ`: `≤ 2 ∫⁻ y in {1 ≤ y.1 ≤ 2}, Φ y * yeW (yeS y)` (`ENNReal.ofReal 2 = 2`).
  3. `yh_coords_ge` with `Φ' y = Φ y * yeW (yeS y)` (measurable: `yd_W_measurable.comp yh_yeS_measurable`):
     `≤ 2 · 16 ∫⁻ p in yhD, Φ (yhMap p) * yeW (yeS (yhMap p))`.
  4. On `yhD`, `p.2.1 ≥ 1`, so `yeS (yhMap p) = p.1` (`yh_map_yeS`; `setLIntegral_congr_fun`), and
     `Φ (yhMap p) = Set.indicator (Icc (-M) M) 1 p.1 * ‖kerFT φ (yhSurf p.1 p.2)‖ₑ²` (`abs_le`).
  5. Fubini: `volume.restrict yhD = volume.prod (volume.restrict yhQ)` (`Measure.prod_restrict`, `Measure.restrict_univ`),
     `lintegral_prod`, `lintegral_const_mul'`/`lintegral_const_mul` to pull out `yeW s · 1_{[-M,M]}(s)`; the inner integral
     is `yhProf φ s`; `lintegral_indicator` gives `∫⁻ s in Icc (-M) M, yeW s * yhProf φ s`; `2 · 16 = 32` (`norm_num`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yh_yeS_measurable : Measurable yeS := by
  unfold yeS
  fun_prop

/-- The strip `yhQ` is measurable. -/
private lemma yhQ_meas : MeasurableSet yhQ :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)

/-- The first output coordinate of `yeF yeEps4` is `yeH4`. -/
private lemma yeF_fst (x : Fin 4 → ℝ) : (yeF yeEps4 x).1 = yeH4 x := by
  rw [yh_F4_eq]

theorem yh_unit_dens (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (hφ1 : Integrable φ) (M : ℝ) :
    ∫⁻ x in {x : Fin 4 → ℝ | (1 ≤ yeH4 x ∧ yeH4 x ≤ 2) ∧ |yeS (yeF yeEps4 x)| ≤ M},
        ‖OneSided.kerFT φ (yeF yeEps4 x)‖ₑ ^ 2 ≤
      32 * ∫⁻ s in Set.Icc (-M) M, yeW s * yhProf φ s := by
  have hK : Measurable fun y : ℝ × ℝ × ℝ => ‖OneSided.kerFT φ y‖ₑ ^ 2 :=
    ((yh_kerFT_continuous φ hφ1).measurable.eNorm).pow_const 2
  have hB : MeasurableSet {y : ℝ × ℝ × ℝ | |yeS y| ≤ M} :=
    measurableSet_le (yh_yeS_measurable.abs) measurable_const
  set Φ : ℝ × ℝ × ℝ → ℝ≥0∞ :=
    Set.indicator {y : ℝ × ℝ × ℝ | |yeS y| ≤ M} (fun y => ‖OneSided.kerFT φ y‖ₑ ^ 2) with hΦdef
  have hΦ : Measurable Φ := hK.indicator hB
  have hFm : Measurable (yeF yeEps4) := (yh_yeF_continuous yeEps4).measurable
  have hH4 : Measurable (yeH4 : (Fin 4 → ℝ) → ℝ) := by
    unfold yeH4; fun_prop
  have hA : MeasurableSet {x : Fin 4 → ℝ | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2} :=
    (measurableSet_le measurable_const hH4).inter (measurableSet_le hH4 measurable_const)
  have hBx : MeasurableSet {x : Fin 4 → ℝ | |yeS (yeF yeEps4 x)| ≤ M} :=
    measurableSet_le (yh_yeS_measurable.comp hFm).abs measurable_const
  -- step 1
  have h1 : ∫⁻ x in {x : Fin 4 → ℝ | (1 ≤ yeH4 x ∧ yeH4 x ≤ 2) ∧ |yeS (yeF yeEps4 x)| ≤ M},
        ‖OneSided.kerFT φ (yeF yeEps4 x)‖ₑ ^ 2 =
      ∫⁻ x in {x : Fin 4 → ℝ | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2}, Φ (yeF yeEps4 x) := by
    have : ∀ x, Φ (yeF yeEps4 x) =
        Set.indicator {x : Fin 4 → ℝ | |yeS (yeF yeEps4 x)| ≤ M}
          (fun x => ‖OneSided.kerFT φ (yeF yeEps4 x)‖ₑ ^ 2) x := by
      intro x
      simp only [hΦdef, Set.indicator, Set.mem_ofPred_eq]
    simp_rw [this]
    rw [setLIntegral_indicator hBx]
    congr 2
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  -- step 2
  have h2 := yd_four_density Φ hΦ
  -- step 3
  have hΦ' : Measurable fun y => Φ y * yeW (yeS y) :=
    hΦ.mul (yd_W_measurable.comp yh_yeS_measurable)
  have h3 := yh_coords_ge (fun y => Φ y * yeW (yeS y)) hΦ'
  -- step 4/5
  have hm : volume.restrict yhD = volume.prod (volume.restrict yhQ) := by
    unfold yhD
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hG : Measurable fun p : ℝ × (ℝ × ℝ) => Φ (yhMap p) * yeW (yeS (yhMap p)) :=
    hΦ'.comp (yh_map_continuous.measurable)
  have h4 : ∫⁻ p in yhD, Φ (yhMap p) * yeW (yeS (yhMap p)) =
      ∫⁻ s in Set.Icc (-M) M, yeW s * yhProf φ s := by
    rw [hm, lintegral_prod _ hG.aemeasurable]
    have h5 : ∀ s : ℝ, ∫⁻ q in yhQ, Φ (yhMap (s, q)) * yeW (yeS (yhMap (s, q))) =
        (Set.Icc (-M) M).indicator (fun s => yeW s * yhProf φ s) s := by
      intro s
      have h6 : ∫⁻ q in yhQ, Φ (yhMap (s, q)) * yeW (yeS (yhMap (s, q))) =
          ∫⁻ q in yhQ, (Set.Icc (-M) M).indicator (fun s => yeW s) s *
            ‖OneSided.kerFT φ (yhSurf s q)‖ₑ ^ 2 := by
        refine setLIntegral_congr_fun yhQ_meas (fun q hq => ?_)
        have hq1 : (q.1 ≠ 0) := by
          have : 1 ≤ q.1 := hq.1
          linarith
        have hy : yeS (yhMap (s, q)) = s := yh_map_yeS (s, q) hq1
        simp only [hΦdef, Set.indicator, Set.mem_ofPred_eq, hy, Set.mem_Icc, abs_le]
        simp only [yhMap]
        by_cases hs : -M ≤ s ∧ s ≤ M <;> simp [hs, mul_comm]
      rw [h6, lintegral_const_mul _ (by
        have := yh_prof_measurable φ hφ1
        exact ((yh_kerFT_continuous φ hφ1).comp
          (show Continuous fun q : ℝ × ℝ => yhSurf s q from yh_surf_continuous s)).measurable.eNorm.pow_const 2)]
      unfold yhProf
      by_cases hs : s ∈ Set.Icc (-M) M <;> simp [hs]
    simp_rw [h5]
    rw [lintegral_indicator measurableSet_Icc]
  calc _ = _ := h1
    _ ≤ _ := h2
    _ ≤ ENNReal.ofReal 2 * (16 * ∫⁻ p in yhD, Φ (yhMap p) * yeW (yeS (yhMap p))) := by
        gcongr
    _ = 32 * ∫⁻ s in Set.Icc (-M) M, yeW s * yhProf φ s := by
        rw [h4, ← mul_assoc]
        congr 1
        rw [ENNReal.ofReal_ofNat]
        norm_num [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul]

end GwExponent.Algebra
