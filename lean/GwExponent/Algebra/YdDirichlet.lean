-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdArc

/-!
# Part Yd, package YdDirichlet: the kernel `1/√t` and the Dirichlet identity (copy of `TripleDensity.lean`)

Statements: basic facts on `ydKap`, the scaling `∫ G(c m) dm = c⁻¹ ∫ G`, `ydKap * ydKap = π 1_{L>0}`,
`∫∫ ydKap(h₀) ydKap(h₁) ydKap(H-h₀-h₁) = 2π√H`, and the Dirichlet identity
`∫∫∫ ydKap(h₀) ydKap(h₁) ydKap(h₂) g(h₀+h₁+h₂) = ∫ 2π√H g(H) dH`.
Source: `GwExponent/Footprint/TripleDensity.lean` lines 302-444 (private `kap`, `kap_measurable`, `kap_ne_top`,
`kap_eq_zero`, `kap_of_pos`, `scale1`, `kap_convolution`, `J_eq`, `dirichlet_identity`, all proved).

Proof plan: copy the proofs VERBATIM from lines 302-444 with the renamings `kap ↦ ydKap` (definition in `YdDefs`,
identical to `kap`), `arcsine_lintegral ↦ yd_arcsine_lintegral`, `inv_sqrt_lintegral ↦ yd_inv_sqrt_lintegral`
(YdArc), and the lemma names below. `unfold kap` becomes `unfold ydKap`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- The kernel `ydKap` is measurable. -/
theorem ydKap_measurable : Measurable ydKap := by
  unfold ydKap
  exact Measurable.indicator (by fun_prop) measurableSet_Ioi

/-- The kernel `ydKap` is finite. -/
theorem ydKap_ne_top (t : ℝ) : ydKap t ≠ ⊤ := by
  unfold ydKap
  by_cases h : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h]; exact ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem h]; exact ENNReal.zero_ne_top

/-- The kernel `ydKap` vanishes off `(0, ∞)`. -/
theorem ydKap_eq_zero {t : ℝ} (h : t ≤ 0) : ydKap t = 0 := by
  unfold ydKap
  rw [indicator_of_notMem (by simpa using h)]

/-- The kernel `ydKap` on `(0, ∞)` is `1/√t`. -/
theorem ydKap_of_pos {t : ℝ} (h : 0 < t) : ydKap t = ENNReal.ofReal (Real.sqrt t)⁻¹ := by
  unfold ydKap
  rw [indicator_of_mem (by simpa using h)]

/-- Scaling of Lebesgue measure on `ℝ`: `∫ G(c m) dm = c⁻¹ ∫ G`. -/
theorem yd_scale1 {c : ℝ} (hc : 0 < c) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ m, G (c * m) = ENNReal.ofReal c⁻¹ * ∫⁻ v, G v := by
  have h := lintegral_map (μ := volume) (f := G) (g := fun m : ℝ => c * m) hG
    (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hc),
    smul_eq_mul] at h
  exact h.symm

/-- The convolution of the kernel with itself is the constant `π` on `L > 0`. -/
theorem yd_kap_convolution (L : ℝ) :
    ∫⁻ t, ydKap t * ydKap (L - t) = (Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal Real.pi) L := by
  by_cases hL : 0 < L
  · rw [indicator_of_mem (by simpa using hL)]
    have hpt : ∀ t, ydKap t * ydKap (L - t) = (Ioo 0 L).indicator
        (fun t => ENNReal.ofReal (1 / Real.sqrt (t * (L - t)))) t := by
      intro t
      by_cases ht : t ∈ Ioo 0 L
      · rw [indicator_of_mem ht, ydKap_of_pos ht.1, ydKap_of_pos (by linarith [ht.2])]
        rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul ht.1.le, one_div, mul_inv]
      · rw [indicator_of_notMem ht]
        rcases le_or_gt t 0 with h1 | h1
        · rw [ydKap_eq_zero h1, zero_mul]
        · have h2 : L - t ≤ 0 := by
            by_contra hc
            rw [not_le] at hc
            exact ht ⟨h1, by linarith⟩
          rw [ydKap_eq_zero h2, mul_zero]
    simp_rw [hpt]
    rw [lintegral_indicator measurableSet_Ioo, yd_arcsine_lintegral hL]
  · rw [indicator_of_notMem (by simpa using hL)]
    refine (lintegral_congr fun t => ?_).trans lintegral_zero
    have hL' : L ≤ 0 := not_lt.1 hL
    rcases le_or_gt t 0 with h1 | h1
    · rw [ydKap_eq_zero h1, zero_mul]
    · rw [ydKap_eq_zero (show L - t ≤ 0 by linarith), mul_zero]


/-- Inner Dirichlet integral: the kernel convolved with itself, integrated against `ydKap h0`. -/
theorem yd_J_eq (H : ℝ) :
    ∫⁻ h0, ∫⁻ h1, ydKap h0 * ydKap h1 * ydKap (H - h0 - h1) =
      ENNReal.ofReal (2 * Real.pi * Real.sqrt H) := by
  have inner : ∀ h0 : ℝ, ∫⁻ h1, ydKap h0 * ydKap h1 * ydKap (H - h0 - h1) =
      ydKap h0 * (Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal Real.pi) (H - h0) := by
    intro h0
    rw [← yd_kap_convolution (H - h0), ← lintegral_const_mul' _ _ (ydKap_ne_top h0)]
    refine lintegral_congr fun h1 => ?_
    ring
  simp_rw [inner]
  rcases le_or_gt H 0 with hH | hH
  · rw [Real.sqrt_eq_zero'.2 hH, mul_zero, ENNReal.ofReal_zero]
    refine (lintegral_congr fun h0 => ?_).trans lintegral_zero
    rcases le_or_gt h0 0 with h1 | h1
    · rw [ydKap_eq_zero h1, zero_mul]
    · rw [indicator_of_notMem (show H - h0 ∉ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith),
        mul_zero]
  · have hpt : ∀ t : ℝ, ydKap t * (Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal Real.pi) (H - t) =
        (Ioo 0 H).indicator (fun t => ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.sqrt t)⁻¹) t := by
      intro t
      by_cases ht : t ∈ Ioo 0 H
      · rw [indicator_of_mem ht, ydKap_of_pos ht.1,
          indicator_of_mem (show H - t ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith [ht.2])]
        ring
      · rw [indicator_of_notMem ht]
        rcases le_or_gt t 0 with h1 | h1
        · rw [ydKap_eq_zero h1, zero_mul]
        · have h2 : ¬ (H - t ∈ Ioi (0 : ℝ)) := by
            intro hc
            simp only [mem_Ioi] at hc
            exact ht ⟨h1, by linarith⟩
          rw [indicator_of_notMem h2, mul_zero]
    have h2 := yd_inv_sqrt_lintegral hH
    simp only [one_div] at h2
    rw [lintegral_congr hpt, lintegral_indicator measurableSet_Ioo,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2, ← ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1
    ring

/-- The Dirichlet identity: the triple integral of `1/√(h₀h₁h₂)` against `g(h₀+h₁+h₂)` is
`∫ 2π √H g(H) dH`. -/
theorem yd_dirichlet_identity (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ h0, ∫⁻ h1, ∫⁻ h2, ydKap h0 * ydKap h1 * ydKap h2 * g (h0 + h1 + h2) =
      ∫⁻ H, ENNReal.ofReal (2 * Real.pi * Real.sqrt H) * g H := by
  have hk := ydKap_measurable
  have step1 : ∀ h0 h1 : ℝ, ∫⁻ h2, ydKap h0 * ydKap h1 * ydKap h2 * g (h0 + h1 + h2) =
      ydKap h0 * ydKap h1 * ∫⁻ H, ydKap (H - h0 - h1) * g H := by
    intro h0 h1
    have hT := lintegral_add_right_eq_self (μ := volume)
      (fun x => ydKap (x - h0 - h1) * g x) (h0 + h1)
    simp only [show ∀ x : ℝ, x + (h0 + h1) - h0 - h1 = x from fun x => by ring] at hT
    have e1 : ∫⁻ h2, ydKap h0 * ydKap h1 * ydKap h2 * g (h0 + h1 + h2) =
        ydKap h0 * ydKap h1 * ∫⁻ x, ydKap x * g (x + (h0 + h1)) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ydKap_ne_top h0) (ydKap_ne_top h1))]
      refine lintegral_congr fun h2 => ?_
      rw [show h0 + h1 + h2 = h2 + (h0 + h1) by ring]
      ring
    rw [e1, hT]
  calc ∫⁻ h0, ∫⁻ h1, ∫⁻ h2, ydKap h0 * ydKap h1 * ydKap h2 * g (h0 + h1 + h2)
      = ∫⁻ h0, ∫⁻ h1, ydKap h0 * ydKap h1 * ∫⁻ H, ydKap (H - h0 - h1) * g H :=
        lintegral_congr fun h0 => lintegral_congr fun h1 => step1 h0 h1
    _ = ∫⁻ h0, ∫⁻ h1, ∫⁻ H, ydKap h0 * ydKap h1 * (ydKap (H - h0 - h1) * g H) := by
        refine lintegral_congr fun h0 => lintegral_congr fun h1 => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ydKap_ne_top h0) (ydKap_ne_top h1))]
    _ = ∫⁻ h0, ∫⁻ H, ∫⁻ h1, ydKap h0 * ydKap h1 * (ydKap (H - h0 - h1) * g H) :=
        lintegral_congr fun h0 => lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ H, ∫⁻ h0, ∫⁻ h1, ydKap h0 * ydKap h1 * (ydKap (H - h0 - h1) * g H) :=
        lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ H, (∫⁻ h0, ∫⁻ h1, ydKap h0 * ydKap h1 * ydKap (H - h0 - h1)) * g H := by
        refine lintegral_congr fun H => ?_
        rw [← lintegral_mul_const'' _ (by fun_prop)]
        refine lintegral_congr fun h0 => ?_
        rw [← lintegral_mul_const'' _ (by fun_prop)]
        refine lintegral_congr fun h1 => ?_
        ring
    _ = ∫⁻ H, ENNReal.ofReal (2 * Real.pi * Real.sqrt H) * g H :=
        lintegral_congr fun H => by rw [yd_J_eq H]

end GwExponent.Algebra
