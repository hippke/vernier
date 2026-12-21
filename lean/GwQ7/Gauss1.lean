-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q7: closed form of the Theorem A' oracle bound.

`np_gauss1`: one-dimensional Neyman–Pearson for `N(0,1)` against `N(a,1)`, `a ≥ 0`: a test of
size at most `P(N(0,1) > z)` has power at most `P(N(0,1) > z - a)`.
`oracle1_le`: hence `oraclePower 1 α (dirac a) ≤ P(N(0,1) > z - a) = Φ(a - z)` when
`α = P(N(0,1) > z)`, i.e. `z = z_α`.
`theoremA'_closed`: every adaptive algorithm with read energy `≤ V` has power
`≤ P(N(0,1) > z_α - √V) = Φ(√V - z_α)` (Theorem A' with `V = κ λ_C`).
-/
import GwQ7.ThmAPrime

noncomputable section

namespace GwQ7

open MeasureTheory ProbabilityTheory Finset TauCeti
open scoped ENNReal

theorem np_gauss1 (a : ℝ) (ha : 0 ≤ a) (z : ℝ) (ψ : (Fin 1 → ℝ) → ℝ) (hψ : IsStatisticalTest ψ)
    (hsize : ∫ y, ψ y ∂gaussC 1 ≤ (gaussianReal 0 1).real (Set.Ioi z)) :
    ∫ y, ψ y ∂gaussVec (fun _ => a) ≤ (gaussianReal 0 1).real (Set.Ioi (z - a)) := by
  set S : Set (Fin 1 → ℝ) := {y | z < y 0} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hSpi : S = Set.univ.pi (fun _ : Fin 1 => Set.Ioi z) := by
    ext y
    simp [hSdef, Set.mem_univ_pi, Fin.forall_fin_one]
  set L := oracleLik (fun _ : Fin 1 => a) with hLdef
  have hL : ∀ y, L y = Real.exp (a * y 0 - a ^ 2 / 2) := by
    intro y
    simp [hLdef, oracleLik]
  set c := Real.exp (a * z - a ^ 2 / 2) with hc
  have hden := gaussVec_hasDensity (fun _ : Fin 1 => a)
  have hLint : Integrable L (gaussC 1) := hden.integrable
  set φs : (Fin 1 → ℝ) → ℝ := S.indicator 1 with hφs
  have hφsm : Measurable φs := measurable_const.indicator hS
  have hφs01 : ∀ y, φs y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y
    by_cases hy : y ∈ S <;> simp [hφs, Set.indicator, hy]
  have hb : ∀ f : (Fin 1 → ℝ) → ℝ, Measurable f → (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) →
      Integrable (fun y => f y * L y) (gaussC 1) := by
    intro f hf hf01
    refine hLint.mono (hf.mul (measurable_oracleLik _)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 y).1]
    exact (hf01 y).2
  have hb0 : ∀ f : (Fin 1 → ℝ) → ℝ, Measurable f → (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) →
      Integrable f (gaussC 1) := by
    intro f hf hf01
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 y).1]
    exact (hf01 y).2
  -- pointwise Neyman–Pearson inequality
  have hpt : ∀ y, 0 ≤ (φs y - ψ y) * (L y - c) := by
    intro y
    by_cases hy : z < y 0
    · have h1 : φs y = 1 := by simp [hφs, Set.indicator, hSdef, hy]
      rw [h1]
      refine mul_nonneg (by linarith [(hψ.2 y).2]) (sub_nonneg.mpr ?_)
      rw [hL, hc]
      exact Real.exp_le_exp.mpr (by nlinarith)
    · have h0 : φs y = 0 := by simp [hφs, Set.indicator, hSdef, hy]
      rw [h0]
      refine mul_nonneg_of_nonpos_of_nonpos (by linarith [(hψ.2 y).1]) (sub_nonpos.mpr ?_)
      rw [hL, hc]
      exact Real.exp_le_exp.mpr (by push Not at hy; nlinarith)
  have hint := integral_nonneg (μ := gaussC 1) hpt
  have hexp : ∀ y, (φs y - ψ y) * (L y - c) = (φs y * L y - ψ y * L y) - c * (φs y - ψ y) := by
    intro y
    ring
  have i1 : Integrable (fun y => φs y * L y - ψ y * L y) (gaussC 1) :=
    (hb _ hφsm hφs01).sub (hb _ hψ.1 hψ.2)
  have i2 : Integrable (fun y => c * (φs y - ψ y)) (gaussC 1) :=
    ((hb0 _ hφsm hφs01).sub (hb0 _ hψ.1 hψ.2)).const_mul c
  rw [integral_congr_ae (ae_of_all _ hexp),
    integral_sub (f := fun y => φs y * L y - ψ y * L y) (g := fun y => c * (φs y - ψ y)) i1 i2,
    integral_sub (f := fun y => φs y * L y) (g := fun y => ψ y * L y) (hb _ hφsm hφs01)
      (hb _ hψ.1 hψ.2),
    integral_const_mul,
    integral_sub (f := φs) (g := ψ) (hb0 _ hφsm hφs01) (hb0 _ hψ.1 hψ.2)] at hint
  have e1 : ∀ f : (Fin 1 → ℝ) → ℝ, ∫ y, f y * L y ∂gaussC 1 = ∫ y, f y ∂gaussVec (fun _ => a) := by
    intro f
    rw [hden.integral_eq]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul]
    ring
  rw [e1, e1] at hint
  have hP0 : ∫ y, φs y ∂gaussC 1 = (gaussianReal 0 1).real (Set.Ioi z) := by
    rw [hφs, integral_indicator_one hS, measureReal_def, measureReal_def, hSpi]
    unfold gaussC
    rw [Measure.pi_pi, Fin.prod_univ_one]
  have hP1 : ∫ y, φs y ∂gaussVec (fun _ => a) = (gaussianReal 0 1).real (Set.Ioi (z - a)) := by
    rw [hφs, integral_indicator_one hS, measureReal_def, measureReal_def, hSpi]
    unfold gaussVec
    rw [Measure.pi_pi, Fin.prod_univ_one]
    have hmap := gaussianReal_map_add_const (μ := 0) (v := 1) a
    rw [zero_add] at hmap
    rw [← hmap, Measure.map_apply (measurable_add_const a) measurableSet_Ioi]
    congr 2
    ext x
    simp [sub_lt_iff_lt_add]
  rw [hP0, hP1] at hint
  have hcpos : 0 < c := Real.exp_pos _
  have := mul_nonneg hcpos.le (sub_nonneg.mpr hsize)
  linarith

/-- The oracle bound of Theorem A' in closed form: `oraclePower 1 α (dirac a) ≤ Φ(a - z_α)`. -/
theorem oracle1_le (a : ℝ) (ha : 0 ≤ a) (z : ℝ) :
    oraclePower 1 ((gaussianReal 0 1).real (Set.Ioi z)) (Measure.dirac fun _ => a) ≤
      (gaussianReal 0 1).real (Set.Ioi (z - a)) := by
  apply csSup_le
  · refine ⟨_, fun _ => 0, ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩, ?_, rfl⟩
    rw [integral_zero]
    exact measureReal_nonneg
  · rintro β ⟨ψ, hψ, hs, rfl⟩
    rw [MeasureTheory.integral_dirac]
    exact np_gauss1 a ha z ψ hψ hs

/-- **Theorem A', closed form.** With `α = P(N(0,1) > z)` (so `z = z_α`), every adaptive
algorithm of level `α` whose read energy is at most `V` on every transcript has power at most
`P(N(0,1) > z - √V) = Φ(√V - z_α)`. -/
theorem theoremA'_closed {T : Type*} [Fintype T] [DecidableEq T] {C : ℕ}
    (d : Design T C) (s : T → ℝ) (V : ℝ) (hV : 0 < V)
    (hqv : ∀ y, d.qv s y ≤ V) (z : ℝ) (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ (gaussianReal 0 1).real (Set.Ioi z)) :
    ∫ x, φ (d.tr x) ∂dataLaw s ≤ (gaussianReal 0 1).real (Set.Ioi (z - Real.sqrt V)) :=
  (theoremA' d s V hV hqv _ φ hφ hsize).trans (oracle1_le _ (Real.sqrt_nonneg V) z)

end GwQ7
