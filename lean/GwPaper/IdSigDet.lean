-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GwPaper.IdQtailMono

/-!
# IdSigDet (sub-part Id, group Ik): the detection probability `sigDet` as an orientation integral; monotonicity

`sigDet D t = ∫_0^1 (ncx2 (lamNN D c)).real (Ioi t) dc` (`IkDefs`).
* `idg_sigDet_eq`: `sigDet D t = ∫_0^1 Qtail t (lamOf D c) dc` (`t ≥ 0`);
* `id_lamOf_antitone`: `λ(D,c)` decreases in `D > 0`;
* `id_detf_monotoneOn`: `c ↦ Qtail t (lamOf D c)` is monotone on `[0,1]`;
* `id_sigDet_anti`: `sigDet` decreases in `D > 0` and in `t ≥ 0`.

## Proof plan
* `idg_sigDet_eq`: `unfold sigDet`; `intervalIntegral.integral_congr` (or `congr 1; funext c`) with, for every `c`,
  `(ncx2 (lamNN D c)).real (Ioi t) = Qtail t (lamOf D c)`: `measureReal_def` (`Measure.real`),
  `GwQ1.ncx2_Ioi _ ht`, `ENNReal.toReal_ofReal (id_Qtail_nonneg ht (GwQ1.lamOf_nonneg D c))`, and
  `((lamNN D c : ℝ≥0) : ℝ) = lamOf D c` (`rfl` / `NNReal.coe_mk`).
* `id_lamOf_antitone`: `lamOf D c = Rdepth D * gOrient c`, `gOrient c ≥ 0` (`GwQ1.gOrient_nonneg`);
  `Rdepth D₂ ≤ Rdepth D₁`: `unfold GwQ1.Rdepth`; `div_le_div_of_nonneg_left (by norm_num) (by positivity)
  (pow_le_pow_left₀ h0.le h 2)`; then `mul_le_mul_of_nonneg_right`.
* `id_detf_monotoneOn`: for `a ≤ b` in `[0,1]`: `id_Qtail_monotoneOn ht (lamOf_nonneg) (lamOf_nonneg)
  (GwQ1.lamOf_monotoneOn D ha.1 hb.1 hab)` (`ha.1 : 0 ≤ a` gives membership in `Ici 0`).
* `id_sigDet_anti`: rewrite both by `idg_sigDet_eq` (`t₂ ≥ t₁ ≥ 0`). `intervalIntegral.integral_mono_on zero_le_one
  hi₂ hi₁ h` where `hiₖ` are interval integrability by `MonotoneOn.intervalIntegrable` (with `uIcc_of_le zero_le_one`
  and `id_detf_monotoneOn`), and pointwise for `c ∈ [0,1]`:
  `Qtail t₂ (lamOf D₂ c) ≤ Qtail t₁ (lamOf D₂ c)` (`id_Qtail_antitoneOn (lamOf_nonneg) ht1' ht2' ht`)
  `≤ Qtail t₁ (lamOf D₁ c)` (`id_Qtail_monotoneOn ht1 … (id_lamOf_antitone hD1 hD c)`).
-/

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- The detection probability as an orientation integral of the Poisson-series tail. -/
theorem idg_sigDet_eq (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sigDet D t = ∫ c in (0 : ℝ)..1, GwQ1.Qtail t (GwQ1.lamOf D c) := by
  unfold sigDet
  refine intervalIntegral.integral_congr fun c _ => ?_
  show (GwQ1.ncx2 (lamNN D c)).real (Set.Ioi t) = _
  rw [measureReal_def, GwQ1.ncx2_Ioi _ ht]
  exact ENNReal.toReal_ofReal (id_Qtail_nonneg ht (GwQ1.lamOf_nonneg D c))

/-- The non-centrality decreases with depth. -/
theorem id_lamOf_antitone {D₁ D₂ : ℝ} (h0 : 0 < D₁) (h : D₁ ≤ D₂) (c : ℝ) :
    GwQ1.lamOf D₂ c ≤ GwQ1.lamOf D₁ c := by
  have hg := GwQ1.gOrient_nonneg c
  have hR : GwQ1.Rdepth D₂ ≤ GwQ1.Rdepth D₁ := by
    unfold GwQ1.Rdepth
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ h0.le h 2)
  exact mul_le_mul_of_nonneg_right hR hg

/-- The detection probability of one orientation increases with `c`. -/
theorem id_detf_monotoneOn (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MonotoneOn (fun c => GwQ1.Qtail t (GwQ1.lamOf D c)) (Icc 0 1) := by
  intro a ha b hb hab
  exact id_Qtail_monotoneOn ht (GwQ1.lamOf_nonneg D a) (GwQ1.lamOf_nonneg D b)
    (GwQ1.lamOf_monotoneOn D ha.1 hb.1 hab)

/-- The population detection probability decreases with depth and with the threshold. -/
theorem id_sigDet_anti {D₁ D₂ t₁ t₂ : ℝ} (hD1 : 0 < D₁) (hD : D₁ ≤ D₂) (ht1 : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    sigDet D₂ t₂ ≤ sigDet D₁ t₁ := by
  have ht2 : 0 ≤ t₂ := ht1.trans ht
  rw [idg_sigDet_eq D₂ ht2, idg_sigDet_eq D₁ ht1]
  have hi : ∀ (D : ℝ) {t : ℝ}, 0 ≤ t →
      IntervalIntegrable (fun c => GwQ1.Qtail t (GwQ1.lamOf D c)) MeasureTheory.volume 0 1 := by
    intro D t ht0
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact id_detf_monotoneOn D ht0
  refine intervalIntegral.integral_mono_on zero_le_one (hi D₂ ht2) (hi D₁ ht1) fun c _ => ?_
  have hl2 : 0 ≤ GwQ1.lamOf D₂ c := GwQ1.lamOf_nonneg D₂ c
  have hl1 : 0 ≤ GwQ1.lamOf D₁ c := GwQ1.lamOf_nonneg D₁ c
  calc GwQ1.Qtail t₂ (GwQ1.lamOf D₂ c) ≤ GwQ1.Qtail t₁ (GwQ1.lamOf D₂ c) :=
        id_Qtail_antitoneOn hl2 (show t₁ ∈ Set.Ici 0 from ht1) (show t₂ ∈ Set.Ici 0 from ht2) ht
    _ ≤ GwQ1.Qtail t₁ (GwQ1.lamOf D₁ c) :=
        id_Qtail_monotoneOn ht1 (show _ ∈ Set.Ici (0:ℝ) from hl2) (show _ ∈ Set.Ici (0:ℝ) from hl1)
          (id_lamOf_antitone hD1 hD c)

end GwPaper.Ik
