-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: the exponentially modified Gaussian tail (U7 Lemma T3(iii))

For `Y ~ N(0, s²)` independent of `X ~ Exp(μ)`:
`P(Y + X > c) = Φ̄(c/s) + e^{-μc + μ²s²/2} Φ(c/s - μs)`; it is antitone in `c` and at most `1`.

## Proof plan
* `ch_emg_eq`: Tonelli over `X` (`Measure.prod_apply`, `expMeasure = volume.withDensity (exponentialPDF μ)` on
  `[0,∞)`): `P = ∫_0^∞ μ e^{-μx} Φ̄((c - x)/s) dx`. Split `Φ̄((c-x)/s) = Φ̄(c/s) + P(c - x < Y ≤ c)`, swap the order
  in the second part (`∫_{y ≤ c} φ_s(y) (∫_{x > c - y} μ e^{-μx} dx) dy = ∫_{y ≤ c} φ_s(y) e^{-μ(c-y)} dy`), and complete
  the square `-y²/(2s²) + μy = -(y - μs²)²/(2s²) + μ²s²/2` (`gaussianPDFReal` shift: `integral_comp_sub_right`).
* `ch_emg_anti`, `ch_emg_le_one`: from `ch_emg_eq` (monotonicity of the measure of `{c < Y + X}` in `c`; probability
  measure), `ENNReal.ofReal_le_ofReal_iff` (nonnegativity of `chEmg` follows from the identity as well).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem chemg_exp_tail {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    expMeasure μ (Ioi t) = ENNReal.ofReal (min 1 (Real.exp (-(μ * t)))) := by
  haveI := isProbabilityMeasure_expMeasure hμ
  have h1 : expMeasure μ (Ioi t) = 1 - expMeasure μ (Iic t) := by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
  have h2 : expMeasure μ (Iic t) = ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-(μ * t)) else 0) := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    exact lintegral_exponentialPDF_eq_antiDeriv hμ t
  rw [h1, h2]
  by_cases ht : 0 ≤ t
  · have he : Real.exp (-(μ * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    rw [if_pos ht, min_eq_right he, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith [Real.exp_pos (-(μ*t))] : (0:ℝ) ≤ 1 - Real.exp (-(μ*t)))]
    congr 1; ring
  · have he : 1 ≤ Real.exp (-(μ * t)) := by
      rw [Real.one_le_exp_iff]; nlinarith [not_le.mp ht]
    rw [if_neg ht, min_eq_left he]; simp

theorem chemg_gauss_map {s : ℝ} (hs : 0 < s) :
    gaussianReal 0 (s ^ 2).toNNReal = (gaussianReal 0 1).map (s * ·) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · rw [mul_one]; ext; simp [Real.coe_toNNReal _ (sq_nonneg s)]



theorem chemg_phi_shift (s μ c z : ℝ) :
    chPhi z * Real.exp (-(μ * (c - s * z))) =
      Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) * chPhi (z - μ * s) := by
  simp only [chPhi, gaussianPDFReal, NNReal.coe_one, mul_one]
  have : Real.exp (-(μ * (c - s * z))) * Real.exp (-(z - 0) ^ 2 / 2) =
      Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) * Real.exp (-(z - μ * s - 0) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ = (√(2 * π))⁻¹ * (Real.exp (-(μ * (c - s * z))) * Real.exp (-(z - 0) ^ 2 / 2)) := by ring
    _ = _ := by rw [this]; ring

theorem chemg_N_Iic (b : ℝ) :
    gaussianReal 0 1 (Iic b) = ENNReal.ofReal (1 - chPhibar b) := by
  haveI : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  have : (gaussianReal 0 1).real (Iic b) = 1 - chPhibar b := by
    rw [chPhibar, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; ring
  rw [← this, ofReal_measureReal]

theorem chemg_N_Ioi (b : ℝ) :
    gaussianReal 0 1 (Ioi b) = ENNReal.ofReal (chPhibar b) := by
  rw [chPhibar, ofReal_measureReal]

theorem chemg_one_sub_nonneg (z : ℝ) : 0 ≤ 1 - chPhibar z := by
  have : chPhibar z ≤ 1 := measureReal_le_one
  linarith

theorem chemg_core {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (c : ℝ) :
    ∫⁻ z, ENNReal.ofReal (min 1 (Real.exp (-(μ * (c - s * z))))) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (chEmg c s μ) := by
  set b := c / s with hb
  have hpt : ∀ z, min 1 (Real.exp (-(μ * (c - s * z)))) =
      (Ioi b).indicator (fun _ => (1:ℝ)) z + (Iic b).indicator (fun z => Real.exp (-(μ * (c - s * z)))) z := by
    intro z
    by_cases hz : z ≤ b
    · have : s * z ≤ c := by rw [hb, le_div_iff₀ hs] at hz; linarith
      have he : Real.exp (-(μ * (c - s * z))) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr this)]
      simp [hz, min_eq_right he]
    · push_neg at hz
      have : c < s * z := by rw [hb, div_lt_iff₀ hs] at hz; linarith
      have he : 1 ≤ Real.exp (-(μ * (c - s * z))) := by
        rw [Real.one_le_exp_iff]; nlinarith [mul_pos hμ (sub_pos.mpr this)]
      simp [not_le.mpr hz, hz, min_eq_left he]
  have hnn1 : ∀ z, 0 ≤ (Ioi b).indicator (fun _ => (1:ℝ)) z := fun z => by
    by_cases h : z ∈ Ioi b <;> simp [h]
  have hnn2 : ∀ z, 0 ≤ (Iic b).indicator (fun z => Real.exp (-(μ * (c - s * z)))) z := fun z =>
    indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z
  simp_rw [hpt, fun z => ENNReal.ofReal_add (hnn1 z) (hnn2 z)]
  have m1 : Measurable fun z => ENNReal.ofReal ((Ioi b).indicator (fun _ => (1:ℝ)) z) :=
    ENNReal.measurable_ofReal.comp (measurable_const.indicator measurableSet_Ioi)
  rw [lintegral_add_left m1]
  have p1 : ∫⁻ z, ENNReal.ofReal ((Ioi b).indicator (fun _ => (1:ℝ)) z) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (chPhibar b) := by
    rw [← chemg_N_Ioi, ← lintegral_indicator_one measurableSet_Ioi]
    congr 1; ext z
    by_cases h : z ∈ Ioi b <;> simp [h]
  have p2 : ∫⁻ z, ENNReal.ofReal ((Iic b).indicator (fun z => Real.exp (-(μ * (c - s * z)))) z)
      ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2)) *
        ENNReal.ofReal (1 - chPhibar (b - μ * s)) := by
    have hN : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
      gaussianReal_of_var_ne_zero 0 one_ne_zero
    have hmeas : Measurable fun z => ENNReal.ofReal
        ((Iic b).indicator (fun z => Real.exp (-(μ * (c - s * z)))) z) :=
      ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun z => Real.exp (-(μ * (c - s * z)))).indicator measurableSet_Iic)
    rw [hN, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmeas]
    have h3 : ∀ z, (gaussianPDF 0 1 * fun z => ENNReal.ofReal
        ((Iic b).indicator (fun z => Real.exp (-(μ * (c - s * z)))) z)) z =
        ENNReal.ofReal (Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2)) *
          (Iic (b - μ * s)).indicator (fun z => ENNReal.ofReal (chPhi z)) (z - μ * s) := by
      intro z
      have hiff : z ∈ Iic b ↔ z - μ * s ∈ Iic (b - μ * s) := by
        simp [Set.mem_Iic]
      by_cases h : z ∈ Iic b
      · rw [Pi.mul_apply, indicator_of_mem h, indicator_of_mem (hiff.mp h), gaussianPDF,
          ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        exact chemg_phi_shift s μ c z
      · rw [Pi.mul_apply, indicator_of_notMem h, indicator_of_notMem (fun h' => h (hiff.mpr h'))]
        simp
    simp_rw [h3]
    rw [lintegral_const_mul _ (by
        exact ENNReal.measurable_ofReal.comp (by unfold chPhi; fun_prop) |>.indicator measurableSet_Iic |>.comp (measurable_id.sub_const _))]
    rw [lintegral_sub_right_eq_self (fun z => (Iic (b - μ * s)).indicator (fun z => ENNReal.ofReal (chPhi z)) z) (μ * s)]
    congr 1
    rw [← chemg_N_Iic, hN, withDensity_apply _ measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
    rfl
  rw [p1, p2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add]
  · simp [chEmg, hb]
  · exact measureReal_nonneg
  · exact mul_nonneg (Real.exp_pos _).le (by
      exact chemg_one_sub_nonneg _)


theorem ch_emg_eq {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (c : ℝ) :
    ((gaussianReal 0 (s ^ 2).toNNReal).prod (expMeasure μ)) {p : ℝ × ℝ | c < p.1 + p.2} =
      ENNReal.ofReal (chEmg c s μ) := by
  haveI := isProbabilityMeasure_expMeasure hμ
  have hm : MeasurableSet {p : ℝ × ℝ | c < p.1 + p.2} :=
    measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  rw [Measure.prod_apply hm]
  have h1 : ∀ y : ℝ, expMeasure μ (Prod.mk y ⁻¹' {p : ℝ × ℝ | c < p.1 + p.2}) =
      ENNReal.ofReal (min 1 (Real.exp (-(μ * (c - y))))) := by
    intro y
    rw [← chemg_exp_tail hμ]
    congr 1
    ext x; simp [Set.mem_Ioi, sub_lt_iff_lt_add']
  simp_rw [h1]
  rw [chemg_gauss_map hs, lintegral_map (by fun_prop) (by fun_prop)]
  exact chemg_core hs hμ c

theorem ch_emg_nonneg {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (c : ℝ) : 0 ≤ chEmg c s μ := by
  unfold chEmg
  have : 0 ≤ chPhibar (c / s) := measureReal_nonneg
  exact add_nonneg this (mul_nonneg (Real.exp_pos _).le (chemg_one_sub_nonneg _))

theorem ch_emg_anti {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) : Antitone fun c => chEmg c s μ := by
  intro c c' hcc
  have h := measure_mono (μ := (gaussianReal 0 (s ^ 2).toNNReal).prod (expMeasure μ))
    (show {p : ℝ × ℝ | c' < p.1 + p.2} ⊆ {p : ℝ × ℝ | c < p.1 + p.2} from
      fun p hp => lt_of_le_of_lt hcc hp)
  rw [ch_emg_eq hs hμ, ch_emg_eq hs hμ] at h
  exact (ENNReal.ofReal_le_ofReal_iff (ch_emg_nonneg hs hμ c)).mp h

theorem ch_emg_le_one {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (c : ℝ) : chEmg c s μ ≤ 1 := by
  haveI := isProbabilityMeasure_expMeasure hμ
  have h := prob_le_one (μ := (gaussianReal 0 (s ^ 2).toNNReal).prod (expMeasure μ))
    (s := {p : ℝ × ℝ | c < p.1 + p.2})
  rw [ch_emg_eq hs hμ] at h
  exact (ENNReal.ofReal_le_one).mp h

end GwPaper.Cr
