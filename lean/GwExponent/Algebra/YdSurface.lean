-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdStep1

/-!
# Part Yd, package YdSurface: triple density `≤ 4π²` for every surface `(h, hv, hv²/2 + g h)`, `h > 0`

Statement (`yd_surface_triple'`, = `yd_surface_triple` of `YdMain`): for measurable `g` and `φ ≥ 0`,
`∫_{h₁>0} ∫_{h₂>0} ∫_{h₃>0} φ(∑ yeSurf g qᵢ) dq₁ dq₂ dq₃ ≤ 4π² ∫ φ`.
Source: EXTENSION.md sect. A, opposite-sign paragraph ("In fact any surface ... at most 4π²");
model `GwExponent/Footprint/TripleDensity.lean` lines 553-708 (`iota` lemmas, `restrictS`, `triple_density`).

Proof plan:
* `ydIota_*`, `yd_restrictS`: copy lines 557-592 and 564-574 verbatim (`iota ↦ ydIota`).
* `yd_surface_triple'`: copy the proof of `triple_density` (lines 605-708) with `cubicP q ↦ yeSurf g q`
  everywhere, `f ↦ φ`, `hf ↦ hφ`, and replace `have hcub : Measurable cubicP := by unfold cubicP; fun_prop` by
  `have hcub : Measurable (yeSurf g) := by unfold yeSurf; fun_prop` (this is where `hg` is used: `fun_prop` needs
  `hg` in context; if it does not find it, use
  `measurable_fst.prodMk ((measurable_fst.mul measurable_snd).prodMk ((... ).add (hg.comp measurable_fst)))`).
  The local helpers `swap_pair` (`lintegral_lintegral_swap hG.aemeasurable`) and `pull_mul_lintegral`
  (`(lintegral_const_mul' c F hc).symm`) can be inlined or re-stated as local `have`s.
  `step1_bound ↦ yd_step1_bound g`, `dirichlet_identity ↦ yd_dirichlet_identity`, `kap ↦ ydKap`.
  The `fun_prop` measurability side goals of the Tonelli swaps need `hcub` (or `hg`) in context, as in the original.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- The indicator `ydIota` is finite. -/
theorem ydIota_ne_top (h : ℝ) : ydIota h ≠ ⊤ := by
  unfold ydIota
  by_cases hh : h ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hh]; exact ENNReal.one_ne_top
  · rw [Set.indicator_of_notMem hh]; exact ENNReal.zero_ne_top

/-- `ydIota` equals one on `(0, ∞)`. -/
theorem ydIota_of_pos {h : ℝ} (hh : 0 < h) : ydIota h = 1 := by
  unfold ydIota; rw [Set.indicator_of_mem (show h ∈ Set.Ioi (0 : ℝ) from hh)]

/-- `ydIota` vanishes on `(-∞, 0]`. -/
theorem ydIota_of_nonpos {h : ℝ} (hh : h ≤ 0) : ydIota h = 0 := by
  unfold ydIota; rw [Set.indicator_of_notMem (show h ∉ Set.Ioi (0 : ℝ) by simpa using hh)]

/-- The indicator `ydIota` is measurable. -/
theorem ydIota_measurable : Measurable ydIota := by
  unfold ydIota
  exact Measurable.indicator measurable_const measurableSet_Ioi

/-- Restriction to the half-plane `{h > 0}` as an iterated integral with the indicator `ydIota`. -/
theorem yd_restrictS (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ q in {q : ℝ × ℝ | 0 < q.1}, g q = ∫⁻ h, ∫⁻ m, ydIota h * g (h, m) := by
  have hS : MeasurableSet {q : ℝ × ℝ | 0 < q.1} :=
    measurableSet_lt measurable_const measurable_fst
  rw [← lintegral_indicator hS g, Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun h => lintegral_congr fun m => ?_
  by_cases hh : 0 < h
  · have hq : (h, m) ∈ {q : ℝ × ℝ | 0 < q.1} := hh
    rw [Set.indicator_of_mem hq, ydIota, Set.indicator_of_mem (show h ∈ Set.Ioi (0 : ℝ) from hh), one_mul]
  · have hq : (h, m) ∉ {q : ℝ × ℝ | 0 < q.1} := fun h' => hh h'
    rw [Set.indicator_of_notMem hq, ydIota, Set.indicator_of_notMem (show h ∉ Set.Ioi (0 : ℝ) from hh), zero_mul]

/-- Swapping two adjacent integrations in an iterated integral (Tonelli). -/
private lemma yd_swap_pair {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2)) :
    ∫⁻ x, ∫⁻ y, G x y = ∫⁻ y, ∫⁻ x, G x y :=
  lintegral_lintegral_swap hG.aemeasurable

/-- Pull a finite constant into an integral. -/
private lemma yd_pull_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (F : α → ℝ≥0∞) : c * ∫⁻ a, F a ∂μ = ∫⁻ a, c * F a ∂μ :=
  (lintegral_const_mul' c F hc).symm

/-- Triple convolution density `≤ 4π²` for every surface `(h, hv, hv²/2 + g h)`, `h > 0`. -/
theorem yd_surface_triple' (g : ℝ → ℝ) (hg : Measurable g) (φ : ℝ × ℝ × ℝ → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ q₁ in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q₂ in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q₃ in {q : ℝ × ℝ | 0 < q.1},
      φ (yeSurf g q₁ + yeSurf g q₂ + yeSurf g q₃) ≤ ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ y, φ y := by
  have hcub : Measurable (yeSurf g) := by unfold yeSurf; fun_prop
  have hydIota := ydIota_measurable
  -- Step 1: the restricted integrals become iterated integrals with the indicators `ydIota`
  have s3 : ∀ q1 q2 : ℝ × ℝ, ∫⁻ q3 in {q : ℝ × ℝ | 0 < q.1}, φ (yeSurf g q1 + yeSurf g q2 + yeSurf g q3) =
      ∫⁻ h3, ∫⁻ m3, ydIota h3 * φ (yeSurf g q1 + yeSurf g q2 + yeSurf g (h3, m3)) := fun q1 q2 =>
    yd_restrictS (fun q3 => φ (yeSurf g q1 + yeSurf g q2 + yeSurf g q3)) (by fun_prop)
  have s2 : ∀ q1 : ℝ × ℝ, ∫⁻ q2 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q3 in {q : ℝ × ℝ | 0 < q.1},
      φ (yeSurf g q1 + yeSurf g q2 + yeSurf g q3) =
      ∫⁻ h2, ∫⁻ m2, ydIota h2 * ∫⁻ h3, ∫⁻ m3, ydIota h3 * φ (yeSurf g q1 + yeSurf g (h2, m2) + yeSurf g (h3, m3)) :=
    fun q1 => by
      calc ∫⁻ q2 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q3 in {q : ℝ × ℝ | 0 < q.1},
            φ (yeSurf g q1 + yeSurf g q2 + yeSurf g q3)
          = ∫⁻ q2 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ h3, ∫⁻ m3,
              ydIota h3 * φ (yeSurf g q1 + yeSurf g q2 + yeSurf g (h3, m3)) :=
            lintegral_congr fun q2 => s3 q1 q2
        _ = _ := yd_restrictS (fun q2 => ∫⁻ h3, ∫⁻ m3,
              ydIota h3 * φ (yeSurf g q1 + yeSurf g q2 + yeSurf g (h3, m3))) (by fun_prop)
  have conv : ∫⁻ q1 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q2 in {q : ℝ × ℝ | 0 < q.1},
      ∫⁻ q3 in {q : ℝ × ℝ | 0 < q.1}, φ (yeSurf g q1 + yeSurf g q2 + yeSurf g q3) =
      ∫⁻ h1, ∫⁻ m1, ∫⁻ h2, ∫⁻ m2, ∫⁻ h3, ∫⁻ m3,
        ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))) := by
    calc ∫⁻ q1 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q2 in {q : ℝ × ℝ | 0 < q.1},
          ∫⁻ q3 in {q : ℝ × ℝ | 0 < q.1}, φ (yeSurf g q1 + yeSurf g q2 + yeSurf g q3)
        = ∫⁻ q1 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ h2, ∫⁻ m2,
            ydIota h2 * ∫⁻ h3, ∫⁻ m3, ydIota h3 * φ (yeSurf g q1 + yeSurf g (h2, m2) + yeSurf g (h3, m3)) :=
          lintegral_congr fun q1 => s2 q1
      _ = ∫⁻ h1, ∫⁻ m1, ydIota h1 * ∫⁻ h2, ∫⁻ m2,
            ydIota h2 * ∫⁻ h3, ∫⁻ m3, ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)) :=
          yd_restrictS (fun q1 => ∫⁻ h2, ∫⁻ m2, ydIota h2 * ∫⁻ h3, ∫⁻ m3,
            ydIota h3 * φ (yeSurf g q1 + yeSurf g (h2, m2) + yeSurf g (h3, m3))) (by fun_prop)
      _ = _ := by
          refine lintegral_congr fun h1 => lintegral_congr fun m1 => ?_
          simp only [yd_pull_mul (ydIota_ne_top _)]
  -- Step 2: Tonelli, moving the `m`-integrals to the inside
  have swap1 : ∫⁻ h1, ∫⁻ m1, ∫⁻ h2, ∫⁻ m2, ∫⁻ h3, ∫⁻ m3,
        ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))) =
      ∫⁻ h1, ∫⁻ h2, ∫⁻ m1, ∫⁻ m2, ∫⁻ h3, ∫⁻ m3,
        ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))) := by
    refine lintegral_congr fun h1 => yd_swap_pair (G := fun m1 h2 => ∫⁻ m2, ∫⁻ h3, ∫⁻ m3,
      ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3))))) ?_
    fun_prop
  have E2 : ∫⁻ h1, ∫⁻ h2, ∫⁻ m1, ∫⁻ m2, ∫⁻ h3, ∫⁻ m3,
        ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))) =
      ∫⁻ h1, ∫⁻ h2, ∫⁻ m1, ∫⁻ h3, ∫⁻ m2, ∫⁻ m3,
        ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))) :=
    lintegral_congr fun h1 => lintegral_congr fun h2 => lintegral_congr fun m1 =>
      yd_swap_pair (G := fun m2 h3 => ∫⁻ m3, ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))))
        (by fun_prop)
  have E3 : ∫⁻ h1, ∫⁻ h2, ∫⁻ m1, ∫⁻ h3, ∫⁻ m2, ∫⁻ m3,
        ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))) =
      ∫⁻ h1, ∫⁻ h2, ∫⁻ h3, ∫⁻ m1, ∫⁻ m2, ∫⁻ m3,
        ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))) :=
    lintegral_congr fun h1 => lintegral_congr fun h2 => yd_swap_pair (G := fun m1 h3 => ∫⁻ m2, ∫⁻ m3,
        ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))))
      (by fun_prop)
  -- the inner bound, for fixed `h`
  have inner : ∀ h1 h2 h3 : ℝ, ∫⁻ m1, ∫⁻ m2, ∫⁻ m3,
      ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))) ≤
      ydKap h1 * ydKap h2 * ydKap h3 * (ENNReal.ofReal (2 * Real.pi / Real.sqrt (h1 + h2 + h3)) *
        ∫⁻ y, ∫⁻ z, φ (h1 + h2 + h3, y, z)) := by
    intro h1 h2 h3
    rcases le_or_gt h1 0 with q1 | q1
    · simp [ydIota_of_nonpos q1]
    rcases le_or_gt h2 0 with q2 | q2
    · simp [ydIota_of_nonpos q2]
    rcases le_or_gt h3 0 with q3 | q3
    · simp [ydIota_of_nonpos q3]
    have e : ∫⁻ m1, ∫⁻ m2, ∫⁻ m3,
        ydIota h1 * (ydIota h2 * (ydIota h3 * φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)))) =
        ∫⁻ m1, ∫⁻ m2, ∫⁻ m3, φ (yeSurf g (h1, m1) + yeSurf g (h2, m2) + yeSurf g (h3, m3)) := by
      simp only [ydIota_of_pos q1, ydIota_of_pos q2, ydIota_of_pos q3, one_mul]
    rw [e]
    exact yd_step1_bound g φ hφ h1 h2 h3 q1 q2 q3
  -- the Dirichlet identity and the constant
  have hΦmeas : Measurable (fun H : ℝ => ∫⁻ y, ∫⁻ z, φ (H, y, z)) := by
    have hg2 : Measurable (fun q : ℝ × ℝ => ∫⁻ z, φ (q.1, q.2, z)) :=
      (hφ.comp (by fun_prop : Measurable fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.1.2, w.2))).lintegral_prod_right'
    exact hg2.lintegral_prod_right'
  have hΨ : Measurable (fun H : ℝ => ENNReal.ofReal (2 * Real.pi / Real.sqrt H) *
      ∫⁻ y, ∫⁻ z, φ (H, y, z)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hΦmeas
  have hφull : ∫⁻ y, φ y = ∫⁻ H, ∫⁻ y, ∫⁻ z, φ (H, y, z) := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), lintegral_prod _ hφ.aemeasurable]
    refine lintegral_congr fun H => ?_
    rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (by fun_prop)]
  have pointwise : ∀ H : ℝ, ENNReal.ofReal (2 * Real.pi * Real.sqrt H) *
      (ENNReal.ofReal (2 * Real.pi / Real.sqrt H) * ∫⁻ y, ∫⁻ z, φ (H, y, z)) ≤
      ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ y, ∫⁻ z, φ (H, y, z) := by
    intro H
    rcases le_or_gt H 0 with hH | hH
    · rw [Real.sqrt_eq_zero'.2 hH, mul_zero, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
    · have hs : 0 < Real.sqrt H := Real.sqrt_pos.2 hH
      have key : 2 * Real.pi * Real.sqrt H * (2 * Real.pi / Real.sqrt H) = 4 * Real.pi ^ 2 := by
        field_simp
        ring
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), key]
  rw [conv, swap1, E2, E3]
  refine le_trans (lintegral_mono fun h1 => lintegral_mono fun h2 => lintegral_mono fun h3 =>
    inner h1 h2 h3) ?_
  refine le_trans (le_of_eq (yd_dirichlet_identity (fun H : ℝ => ENNReal.ofReal (2 * Real.pi / Real.sqrt H) *
      ∫⁻ y, ∫⁻ z, φ (H, y, z)) hΨ)) ?_
  refine le_trans (lintegral_mono fun H => pointwise H) ?_
  rw [lintegral_const_mul _ hΦmeas, hφull]

end GwExponent.Algebra
