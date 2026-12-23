-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbDefs

/-!
# Yb: area of a slab in a square (`YbStripGen`)

Mathematics. If `|α| ≥ 1` or `|β| ≥ 1`, `h ≥ 0`, `L ≥ 0`, then
  `∫_v ∫_u 1[(u, v) ∈ ybSlab c L α β y h] ≤ 2hL`.
If `|α| ≥ 1`: for fixed `v` the `u`-section is contained in `[(y - βv - h)/α, (y - βv + h)/α]` (or reversed for `α < 0`),
of length `2h/|α| ≤ 2h`, and it is empty unless `v ∈ [c, c + L]`. If `|β| ≥ 1`: swap the order of integration and use
the same argument in `v`.

Proof plan (about 90 lines).
`yb_measurableSet_slab`: intersections of `measurableSet_le` sets with continuous (hence measurable) functions
(`Measurable.abs`? use `continuous_abs.measurable.comp`), `measurableSet_Icc.preimage measurable_fst/snd`.
`yb_slab_section`: for `|α| ≥ 1`, `volume {u | (u, v) ∈ ybSlab c L α β y h} ≤ (Set.Icc c (c+L)).indicator
(fun _ => ofReal (2 * h)) v`: if `v ∉ Icc` the set is empty; otherwise it is contained in
`Set.Icc ((y - β v) / α - h / |α|) ((y - β v) / α + h / |α|)` (`abs_le`, `abs_sub_comm`, divide by `|α|`:
`|y - βv - αu| = |α| · |u - (y - βv)/α|`, `abs_mul`, `field_simp`), `measure_mono`, `Real.volume_Icc`, and
`2h/|α| ≤ 2h` (`div_le_self`).
`yb_slab_lintegral`: `lintegral_indicator_one`-type rewriting of the inner integral
(`(fun u => indicator (u, v)) = ({u | (u,v) ∈ slab}).indicator 1`, `lintegral_indicator_one`), then case `|α| ≥ 1`:
`lintegral_mono` with `yb_slab_section`, `lintegral_indicator_const measurableSet_Icc`, `Real.volume_Icc`,
`ENNReal.ofReal_mul`. Case `|β| ≥ 1`: `lintegral_lintegral_swap` (measurability from `yb_measurableSet_slab` and
`measurable_const.indicator` composed with `Prod.swap`), then the same argument with the roles of `u, v` exchanged
(the slab with `(u, v)` swapped is `ybSlab c L β α y h` up to `Prod.swap`; prove the section bound for `β` directly).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- A one-dimensional strip `{u | |z - a u| ≤ h}` with `1 ≤ |a|` has measure at most `2h`. -/
private theorem yb_line_measure {a z h : ℝ} (hh : 0 ≤ h) (ha : 1 ≤ |a|) :
    volume {u : ℝ | |z - a * u| ≤ h} ≤ ENNReal.ofReal (2 * h) := by
  have ha0 : 0 < |a| := lt_of_lt_of_le one_pos ha
  have hsub : {u : ℝ | |z - a * u| ≤ h} ⊆ Set.Icc (z / a - h / |a|) (z / a + h / |a|) := by
    intro u hu
    have hane : a ≠ 0 := abs_pos.mp ha0
    have h1 : |z - a * u| = |a| * |u - z / a| := by
      rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hane, abs_sub_comm]
    have h2 : |u - z / a| ≤ h / |a| := by
      rw [le_div_iff₀ ha0]
      have : |z - a * u| ≤ h := hu
      rw [h1] at this
      linarith
    rw [abs_le] at h2
    constructor <;> linarith [h2.1, h2.2]
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  have : h / |a| ≤ h := div_le_self hh ha
  linarith

/-- Slabs are measurable. -/
theorem yb_measurableSet_slab (c L α β y h : ℝ) : MeasurableSet (ybSlab c L α β y h) := by
  unfold ybSlab
  have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Icc c (c + L)} :=
    measurableSet_Icc.preimage measurable_fst
  have h2 : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Icc c (c + L)} :=
    measurableSet_Icc.preimage measurable_snd
  have h3 : MeasurableSet {q : ℝ × ℝ | |y - α * q.1 - β * q.2| ≤ h} := by
    apply measurableSet_le _ measurable_const
    fun_prop
  exact h1.inter (h2.inter h3)

/-- Section bound for `|α| ≥ 1`. -/
theorem yb_slab_section {c L α β y h : ℝ} (hh : 0 ≤ h) (hα : 1 ≤ |α|) (v : ℝ) :
    volume {u | (u, v) ∈ ybSlab c L α β y h} ≤
      (Set.Icc c (c + L)).indicator (fun _ => ENNReal.ofReal (2 * h)) v := by
  by_cases hv : v ∈ Set.Icc c (c + L)
  · rw [Set.indicator_of_mem hv]
    refine le_trans (measure_mono ?_) (yb_line_measure (z := y - β * v) (a := α) hh hα)
    intro u hu
    have : |y - α * u - β * v| ≤ h := hu.2.2
    show |y - β * v - α * u| ≤ h
    rw [show y - β * v - α * u = y - α * u - β * v by ring]
    exact this
  · rw [Set.indicator_of_notMem hv]
    have : {u | (u, v) ∈ ybSlab c L α β y h} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hu
      exact hv hu.2.1
    rw [this]; simp

/-- Section bound in the other variable for `|β| ≥ 1`. -/
private theorem yb_slab_section' {c L α β y h : ℝ} (hh : 0 ≤ h) (hβ : 1 ≤ |β|) (u : ℝ) :
    volume {v | (u, v) ∈ ybSlab c L α β y h} ≤
      (Set.Icc c (c + L)).indicator (fun _ => ENNReal.ofReal (2 * h)) u := by
  by_cases hu : u ∈ Set.Icc c (c + L)
  · rw [Set.indicator_of_mem hu]
    refine le_trans (measure_mono ?_) (yb_line_measure (z := y - α * u) (a := β) hh hβ)
    intro v hv
    have : |y - α * u - β * v| ≤ h := hv.2.2
    exact this
  · rw [Set.indicator_of_notMem hu]
    have : {v | (u, v) ∈ ybSlab c L α β y h} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hv
      exact hu hv.1
    rw [this]; simp

/-- Area of a slab in a square. -/
theorem yb_slab_lintegral {c L α β y h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (hαβ : 1 ≤ |α| ∨ 1 ≤ |β|) :
    ∫⁻ v, ∫⁻ u, (ybSlab c L α β y h).indicator (fun _ => (1 : ℝ≥0∞)) (u, v) ≤
      ENNReal.ofReal (2 * h * L) := by
  have hmeas := yb_measurableSet_slab c L α β y h
  have hconst : ∫⁻ x, (Set.Icc c (c + L)).indicator (fun _ => ENNReal.ofReal (2 * h)) x
      = ENNReal.ofReal (2 * h * L) := by
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      show c + L - c = L by ring, ← ENNReal.ofReal_mul (by positivity)]
  rcases hαβ with hα | hβ
  · calc ∫⁻ v, ∫⁻ u, (ybSlab c L α β y h).indicator (fun _ => (1 : ℝ≥0∞)) (u, v)
        = ∫⁻ v, volume {u | (u, v) ∈ ybSlab c L α β y h} := by
          refine lintegral_congr fun v => ?_
          have : (fun u => (ybSlab c L α β y h).indicator (fun _ => (1 : ℝ≥0∞)) (u, v))
              = {u | (u, v) ∈ ybSlab c L α β y h}.indicator 1 := by
            ext u; simp [Set.indicator]
          rw [this, lintegral_indicator_one]
          exact hmeas.preimage (measurable_id.prodMk measurable_const)
      _ ≤ ∫⁻ v, (Set.Icc c (c + L)).indicator (fun _ => ENNReal.ofReal (2 * h)) v :=
          lintegral_mono fun v => yb_slab_section hh hα v
      _ = _ := hconst
  · have hind : Measurable (fun q : ℝ × ℝ =>
        (ybSlab c L α β y h).indicator (fun _ => (1 : ℝ≥0∞)) q) :=
      measurable_const.indicator hmeas
    have hswap : Measurable (Function.uncurry fun (v u : ℝ) =>
        (ybSlab c L α β y h).indicator (fun _ => (1 : ℝ≥0∞)) (u, v)) :=
      hind.comp measurable_swap
    rw [lintegral_lintegral_swap hswap.aemeasurable]
    calc ∫⁻ u, ∫⁻ v, (ybSlab c L α β y h).indicator (fun _ => (1 : ℝ≥0∞)) (u, v)
        = ∫⁻ u, volume {v | (u, v) ∈ ybSlab c L α β y h} := by
          refine lintegral_congr fun u => ?_
          have : (fun v => (ybSlab c L α β y h).indicator (fun _ => (1 : ℝ≥0∞)) (u, v))
              = {v | (u, v) ∈ ybSlab c L α β y h}.indicator 1 := by
            ext v; simp [Set.indicator]
          rw [this, lintegral_indicator_one]
          exact hmeas.preimage (measurable_const.prodMk measurable_id)
      _ ≤ ∫⁻ u, (Set.Icc c (c + L)).indicator (fun _ => ENNReal.ofReal (2 * h)) u :=
          lintegral_mono fun u => yb_slab_section' hh hβ u
      _ = _ := hconst

end GwExponent.Algebra
