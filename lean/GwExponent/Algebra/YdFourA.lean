-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdPairCoords
import GwExponent.Algebra.YdInner

/-!
# Part Yd, package YdFourA: the balanced four-time integral in `(H, h)` coordinates, and the kernel bound

Statements:
* `yd_four_hH` (equality): `∫_{1 ≤ yeH4 x ≤ 2} φ(yeF yeEps4 x) dx =
  ∫_{H ∈ [1,2]} ∫_h ∫∫ φ(cubicP (h, v₁) + cubicP (H - h, v₂)) dv₁ dv₂ dh dH`;
* `yd_four_kernel`: the same is `≤ ∫_{H ∈ [1,2]} ∫_h H⁻¹ ∫∫ φ(H, Y, Z) ydK4 H Y Z h dY dZ dh dH`.
Source: EXTENSION.md sect. C ("take `h₁ = h`, `h₂ = H - h`"). Note: the time integral is over ALL of `ℝ⁴` with
`1 ≤ H ≤ 2` (no time support), and `h` ranges over `ℝ` (both signs, as in the note: "h ranges over both signs").

Proof plan.
* `yd_four_hH`.
  1. `← lintegral_indicator` with the measurable set `{x | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2}`
     (`measurableSet_le` twice, `yeH4` measurable: `unfold yeH4; fun_prop`).
  2. `yd_four_pair` with `Ψ = S.indicator (fun x => φ (yeF yeEps4 x))` (measurable: `Measurable.indicator`,
     `yeF` measurable: `unfold yeF yePhase cubicp; fun_prop` or `Finset.measurable_sum`), then `yd_yeF_pt`,
     `yd_yeH4_pt` pointwise: the integrand is `(Icc 1 2).indicator 1 (h1 + h2) * φ (cubicP (h1,v1) + cubicP (h2,v2))`
     (`Set.indicator_apply`, `Set.mem_setOf_eq`, `Set.mem_Icc`).
  3. Swap `v₁ ↔ h₂` (`lintegral_lintegral_swap` under `lintegral_congr fun h1 => _`), so the order is
     `h₁, h₂, v₁, v₂`.
  4. For fixed `h₁`: translation `h₂ = H - h₁`: `lintegral_add_right_eq_self _ (-h1)` (or
     `lintegral_sub_right_eq_self`), `h1 + (H + -h1) = H`.
  5. Swap `h₁ ↔ H`, pull the indicator of `H ∈ [1,2]` out of the `h`-integral (`lintegral_const_mul''` or
     `Set.indicator` case split) and turn it into the set integral over `Icc 1 2` (`lintegral_indicator`).
  Measurability side goals: the integrand `(h, H, v₁, v₂) ↦ φ (cubicP (h, v₁) + cubicP (H - h, v₂))` is measurable
  (`hφ.comp (by unfold cubicP; fun_prop)`); partial integrals by `Measurable.lintegral_prod_right'`.
* `yd_four_kernel`. Rewrite with `yd_four_hH`, `setLIntegral_mono` (or `lintegral_mono` on the restricted
  measure); for `H ∈ [1,2]` use `lintegral_mono_ae`: the set `{0, H}` is finite hence null
  (`(Set.toFinite _).measure_zero volume`, `measure_zero_iff_ae_notMem`), and off it `yd_inner H h` applies
  (`0 < H` from `1 ≤ H`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- The balanced four-time integral on `1 ≤ H ≤ 2` in the coordinates `(H, h, v₁, v₂)`. -/
theorem yd_four_hH (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in {x : Fin 4 → ℝ | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2}, φ (yeF yeEps4 x) =
      ∫⁻ H in Icc (1 : ℝ) 2, ∫⁻ h, ∫⁻ v1, ∫⁻ v2, φ (cubicP (h, v1) + cubicP (H - h, v2)) := by
  have hH4 : Measurable yeH4 := by unfold yeH4; fun_prop
  have hF : Measurable (yeF yeEps4) := by
    unfold yeF; unfold cubicp
    refine Finset.measurable_sum _ fun i _ => ?_
    fun_prop
  have hS : MeasurableSet {x : Fin 4 → ℝ | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2} :=
    (measurableSet_le measurable_const hH4).inter (measurableSet_le hH4 measurable_const)
  have hcub : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => cubicP q.1 + cubicP q.2) := by
    unfold cubicP; fun_prop
  rw [← lintegral_indicator hS]
  rw [yd_four_pair (fun x => {x : Fin 4 → ℝ | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2}.indicator (fun x => φ (yeF yeEps4 x)) x)
    ((hφ.comp hF).indicator hS)]
  have key : ∀ h1 v1 h2 v2 : ℝ,
      {x : Fin 4 → ℝ | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2}.indicator (fun x => φ (yeF yeEps4 x)) (ydPt h1 v1 h2 v2)
        = (Icc (1:ℝ) 2).indicator (fun _ => (1:ℝ≥0∞)) (h1 + h2) *
            φ (cubicP (h1, v1) + cubicP (h2, v2)) := by
    intro h1 v1 h2 v2
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, yd_yeF_pt, yd_yeH4_pt, Set.mem_Icc]
    split_ifs <;> simp
  simp_rw [key]
  set I : ℝ → ℝ≥0∞ := (Icc (1:ℝ) 2).indicator (fun _ => (1:ℝ≥0∞)) with hI
  have hIm : Measurable I := measurable_const.indicator measurableSet_Icc
  have hM : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      φ (cubicP (q.1.1.1, q.1.2) + cubicP (q.1.1.2, q.2))) :=
    hφ.comp (hcub.comp (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => ((q.1.1.1, q.1.2), (q.1.1.2, q.2))) (by fun_prop))
  set Φ : ℝ → ℝ → ℝ≥0∞ := fun h1 h2 => ∫⁻ v1, ∫⁻ v2, φ (cubicP (h1, v1) + cubicP (h2, v2)) with hΦ
  have hΦm : Measurable (fun p : ℝ × ℝ => Φ p.1 p.2) := by
    have h1 : Measurable (fun x : (ℝ × ℝ) × ℝ => ∫⁻ v2, φ (cubicP (x.1.1, x.2) + cubicP (x.1.2, v2))) :=
      Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
        (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => φ (cubicP (q.1.1.1, q.1.2) + cubicP (q.1.1.2, q.2))) hM
    exact Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
        (f := fun q : (ℝ × ℝ) × ℝ => ∫⁻ v2, φ (cubicP (q.1.1, q.2) + cubicP (q.1.2, v2))) h1
  -- pull the indicator out of the inner integrals
  have step1 : ∀ h1 : ℝ, ∫⁻ v1, ∫⁻ h2, ∫⁻ v2, I (h1 + h2) * φ (cubicP (h1, v1) + cubicP (h2, v2)) =
      ∫⁻ h2, I (h1 + h2) * Φ h1 h2 := by
    intro h1
    have hM1 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        φ (cubicP (h1, q.1.1) + cubicP (q.1.2, q.2))) :=
      hφ.comp (hcub.comp (f := fun q : (ℝ × ℝ) × ℝ => ((h1, q.1.1), (q.1.2, q.2))) (by fun_prop))
    have hB : Measurable (fun p : ℝ × ℝ => ∫⁻ v2, φ (cubicP (h1, p.1) + cubicP (p.2, v2))) :=
      Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
        (f := fun q : (ℝ × ℝ) × ℝ => φ (cubicP (h1, q.1.1) + cubicP (q.1.2, q.2))) hM1
    have e1 : ∀ v1 h2 : ℝ, ∫⁻ v2, I (h1 + h2) * φ (cubicP (h1, v1) + cubicP (h2, v2)) =
        I (h1 + h2) * ∫⁻ v2, φ (cubicP (h1, v1) + cubicP (h2, v2)) := fun v1 h2 =>
      lintegral_const_mul _ (hφ.comp (hcub.comp (f := fun v2 : ℝ => ((h1, v1), (h2, v2))) (by fun_prop)))
    simp_rw [e1]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun h2 => ?_
      exact lintegral_const_mul _ (hB.comp (f := fun v1 : ℝ => (v1, h2)) (by fun_prop))
    · exact (hIm.comp (by fun_prop : Measurable fun p : ℝ × ℝ => h1 + p.2)).mul hB |>.aemeasurable
  simp_rw [step1]
  have step2 : ∀ h1 : ℝ, ∫⁻ h2, I (h1 + h2) * Φ h1 h2 = ∫⁻ H, I H * Φ h1 (H - h1) := by
    intro h1
    rw [← lintegral_sub_right_eq_self (fun h2 => I (h1 + h2) * Φ h1 h2) h1]
    refine lintegral_congr fun H => ?_
    simp only [add_sub_cancel]
  simp_rw [step2]
  have hm2 : Measurable (fun p : ℝ × ℝ => I p.2 * Φ p.1 (p.2 - p.1)) :=
    (hIm.comp measurable_snd).mul (hΦm.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - p.1)) (by fun_prop))
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun H => ?_
  by_cases hH : H ∈ Icc (1:ℝ) 2
  · simp [hI, Set.indicator_of_mem hH, hΦ]
  · simp [hI, Set.indicator_of_notMem hH]


/-- The balanced four-time integral is bounded by the kernel `ydK4`. -/
theorem yd_four_kernel (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in {x : Fin 4 → ℝ | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2}, φ (yeF yeEps4 x) ≤
      ∫⁻ H in Icc (1 : ℝ) 2, ∫⁻ h, ENNReal.ofReal (1 / H) *
        ∫⁻ Y, ∫⁻ Z, φ (H, Y, Z) * ENNReal.ofReal (ydK4 H Y Z h) := by
  rw [yd_four_hH φ hφ]
  refine setLIntegral_mono' measurableSet_Icc fun H hH => ?_
  have hHpos : 0 < H := lt_of_lt_of_le one_pos hH.1
  have hnull : (volume : Measure ℝ) {0, H} = 0 := (Set.toFinite _).measure_zero volume
  refine lintegral_mono_ae ?_
  have hae : ∀ᵐ h ∂(volume : Measure ℝ), h ∉ ({0, H} : Set ℝ) :=
    (MeasureTheory.measure_eq_zero_iff_ae_notMem).mp hnull
  filter_upwards [hae] with h hh
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hh
  exact yd_inner H h hHpos hh.1 hh.2 φ hφ


end GwExponent.Algebra
