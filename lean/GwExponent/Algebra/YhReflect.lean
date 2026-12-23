-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhSBound
import GwExponent.Algebra.YhDuality

/-!
# Yh package: reflection of all times (`H < 0` ↦ `H > 0`)

Source: EXTENSION.md sect. C: "Split the rest by sign ..., reflect as necessary"; plan item 1 of `YhMain.lean`. Under
`x ↦ -x`, `F(-x) = (-F₁, F₂, -F₃)(x)` (`cubicp (-t) = (-t, t²/2, -t³/6)`), so `E (f ∘ neg) λ = E f (yhRefl λ)`; `yhRefl`
is a measure-preserving involution of `ℝ³` that maps `yeBox L` to itself, and `yeS ∘ yhRefl = yeS`.

* `yh_F_neg`: `yh_F4_eq` at `x` and `-x` (`Pi.neg_apply`), `yhRefl`, `yeH4`; `ext <;> simp <;> ring`.
* `yh_yeS_refl`: `unfold yeS yhRefl`; `field_simp`/`ring` (both sides `0` if `y.1 = 0`: handle by cases, `div_zero`).
* `yh_H4_neg`: `yeH4 (-x) = -yeH4 x` (`ring`).
* `yh_dot3_refl`: `dot3 lam (yhRefl y) = dot3 (yhRefl lam) y` (`unfold dot3 yhRefl; ring`).
* `yh_ext_neg`: `unfold yeExt yeExtG`; `integral_neg_eq_self`-type change of variables for the Haar measure `volume` on
  `Fin 4 → ℝ` (`MeasureTheory.integral_neg_eq_self` / `Measure.IsNegInvariant` instance for `volume` on the pi type:
  `Measure.IsAddHaarMeasure.isNegInvariant` or `MeasurePreserving` of `Neg` via `measurePreserving_neg`), then
  `yh_F_neg`, `neg_neg`, `yePhase`, `yh_dot3_refl`.
* `yh_refl_mp`: `MeasurePreserving yhRefl volume volume`: `yhRefl = Prod.map Neg.neg (Prod.map id Neg.neg)`;
  `(Measure.measurePreserving_neg volume).prod ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume))`
  (`MeasurePreserving.prod`, `Measure.volume_eq_prod`).
* `yh_reflect`: `yh_ext_neg`, then `MeasurePreserving.setLIntegral_comp_preimage_emb` / `setLIntegral_map` with
  `yhRefl ⁻¹' yeBox L = yeBox L` (`Set.ext`, `neg_le`, `le_neg`, `and_comm`); `yhRefl` is a `MeasurableEquiv` (involution).
* `yh_reflect_L2`: `lintegral_neg_eq_self`-type invariance (`Measure.IsNegInvariant`, `lintegral_neg_eq_self`), or
  `(measurePreserving_neg volume).lintegral_comp`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Reflection of the output is an involution. -/
private lemma yhRefl_involutive (y : ℝ × ℝ × ℝ) : yhRefl (yhRefl y) = y := by
  simp [yhRefl]

/-- `yhRefl` is the product map of three coordinatewise maps (two negations and the identity). -/
private lemma yhRefl_eq_map : yhRefl = Prod.map Neg.neg (Prod.map id Neg.neg) := by
  funext y; rfl

theorem yh_F_neg (x : Fin 4 → ℝ) : yeF yeEps4 (-x) = yhRefl (yeF yeEps4 x) := by
  unfold yeF yhRefl yeEps4 yeSgn cubicp
  simp [Fin.sum_univ_four]
  refine ⟨?_, ?_⟩ <;> ring

theorem yh_yeS_refl (y : ℝ × ℝ × ℝ) : yeS (yhRefl y) = yeS y := by
  unfold yeS yhRefl
  by_cases h : y.1 = 0
  · simp [h]
  · simp only [Odd.neg_pow (by decide : Odd 3)]
    field_simp
    ring

theorem yh_H4_neg (x : Fin 4 → ℝ) : yeH4 (-x) = -yeH4 x := by
  unfold yeH4
  simp only [Pi.neg_apply]
  ring

theorem yh_dot3_refl (lam y : ℝ × ℝ × ℝ) : dot3 lam (yhRefl y) = dot3 (yhRefl lam) y := by
  unfold dot3 yhRefl
  ring

theorem yh_ext_neg (f : (Fin 4 → ℝ) → ℂ) (lam : ℝ × ℝ × ℝ) :
    yeExt yeEps4 (fun x => f (-x)) lam = yeExt yeEps4 f (yhRefl lam) := by
  unfold yeExt yeExtG
  have h := integral_neg_eq_self
    (fun x : Fin 4 → ℝ => f x * yePhase lam (yeF yeEps4 (-x))) (volume : Measure (Fin 4 → ℝ))
  simp only [neg_neg] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show f x * yePhase lam (yeF yeEps4 (-x)) = f x * yePhase (yhRefl lam) (yeF yeEps4 x)
  rw [yh_F_neg]
  unfold yePhase
  rw [yh_dot3_refl]

theorem yh_refl_mp : MeasurePreserving yhRefl volume volume := by
  rw [yhRefl_eq_map, Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ)))

theorem yh_reflect (f : (Fin 4 → ℝ) → ℂ) (L : ℝ) :
    ∫⁻ lam in yeBox L, ‖yeExt yeEps4 (fun x => f (-x)) lam‖ₑ ^ (3 : ℝ) =
      ∫⁻ lam in yeBox L, ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) := by
  have hpre : yhRefl ⁻¹' yeBox L = yeBox L := by
    ext y
    simp only [yeBox, yhRefl, Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
    constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, g⟩⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hm : MeasurableEmbedding yhRefl := by
    let e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
      { toFun := yhRefl, invFun := yhRefl, left_inv := yhRefl_involutive,
        right_inv := yhRefl_involutive, measurable_toFun := yh_refl_mp.measurable,
        measurable_invFun := yh_refl_mp.measurable }
    exact e.measurableEmbedding
  simp_rw [yh_ext_neg]
  have := yh_refl_mp.setLIntegral_comp_preimage_emb hm
    (fun lam => ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ)) (yeBox L)
  rw [hpre] at this
  exact this

theorem yh_reflect_L2 (f : (Fin 4 → ℝ) → ℂ) : ∫⁻ x, ‖f (-x)‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  exact lintegral_neg_eq_self (fun x : Fin 4 → ℝ => ‖f x‖ₑ ^ 2)

end GwExponent.Algebra
