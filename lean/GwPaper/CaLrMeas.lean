-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaGrid
import GwPaper.CaPopAvg

/-!
# Ca: a measurable version of `lrPop D`

TRAP (design notes): `y ↦ ∫_K Λ_pop(y θ) dθ` is not measurable for the product σ-algebra on `Θ → ℝ`. Deterministic
statement: there is a measurable `f ≥ 0` that equals `lrPop D y` for every `y` continuous and nonnegative on `Kbox`.

**Plan.** With `g_n` from `ca_grid n` put `S_n y = ∫_K LamPop D (y (g_n θ)) dθ = Σ_{p ∈ range g_n} LamPop D (y p) ·
vol(K ∩ g_n⁻¹{p})` (finite sum: `integral_finset_sum`-type over the fibres, `setIntegral_const`), measurable in `y`
(finitely many coordinates, `ca_LamPop_cont`, `measurable_pi_apply`). Define
`f y = (vol K).toReal⁻¹ * (liminf_n ENNReal.ofReal (S_n y)).toReal` (`Measurable.liminf`, `ENNReal.measurable_toReal`),
`f ≥ 0` (`ENNReal.toReal_nonneg`, `ca_volK_pos`). For `y` continuous on `K`: `LamPop D ∘ y` is uniformly
continuous on compact `K` (`IsCompact.uniformContinuousOn_of_continuous`), so `|S_n y - ∫_K LamPop D (y θ)| ≤
ε_n vol K → 0` (`norm_setIntegral_le_of_norm_le_const`), the `liminf` of `ofReal` is `ofReal` of the limit
(`Tendsto.liminf_eq`, `ENNReal.continuous_ofReal`), and `toReal (ofReal x) = x` for `x ≥ 0` (`ca_LamPop_nonneg`,
`setIntegral_nonneg`). About 150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem calr_decomp (D : ℝ) (g : Θ → Θ) (hfin : (Set.range g).Finite) (y : Obs) (θ : Θ) :
    LamPop D (y (g θ)) = ∑ p ∈ hfin.toFinset,
      (g ⁻¹' {p}).indicator (fun _ => LamPop D (y p)) θ := by
  rw [Finset.sum_eq_single (g θ)]
  · simp
  · intro p _ hp
    have : θ ∉ g ⁻¹' {p} := fun h => hp (Eq.symm h)
    simp [this]
  · intro h
    exact absurd (hfin.mem_toFinset.2 ⟨θ, rfl⟩) h

private theorem calr_int (D : ℝ) (g : Θ → Θ) (hg : Measurable g) (hfin : (Set.range g).Finite)
    (y : Obs) :
    IntegrableOn (fun θ => LamPop D (y (g θ))) Kbox ∧
    ∫ θ in Kbox, LamPop D (y (g θ)) = ∑ p ∈ hfin.toFinset,
      (volume (Kbox ∩ g ⁻¹' {p})).toReal * LamPop D (y p) := by
  have hfun : (fun θ => LamPop D (y (g θ))) = fun θ => ∑ p ∈ hfin.toFinset,
      (g ⁻¹' {p}).indicator (fun _ => LamPop D (y p)) θ := funext (calr_decomp D g hfin y)
  have hK : volume.restrict Kbox (Set.univ : Set Θ) < ∞ := by
    rw [Measure.restrict_apply_univ]; exact ca_volK_lt_top
  have : IsFiniteMeasure (volume.restrict Kbox) := ⟨hK⟩
  have hms : ∀ p, MeasurableSet (g ⁻¹' {p}) := fun p => hg (measurableSet_singleton p)
  rw [hfun]
  refine ⟨?_, ?_⟩
  · refine integrable_finsetSum _ fun p _ => ?_
    exact (integrable_const _).indicator (hms p)
  · rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_indicator_const _ (hms p), Measure.real, Measure.restrict_apply (hms p)]
      simp only [smul_eq_mul]
      rw [Set.inter_comm]
    · intro p _
      exact (integrable_const _).indicator (hms p)

private theorem calr_meas (D : ℝ) (g : Θ → Θ) (hg : Measurable g) (hfin : (Set.range g).Finite) :
    Measurable fun y : Obs => ∫ θ in Kbox, LamPop D (y (g θ)) := by
  have : (fun y : Obs => ∫ θ in Kbox, LamPop D (y (g θ))) = fun y => ∑ p ∈ hfin.toFinset,
      (volume (Kbox ∩ g ⁻¹' {p})).toReal * LamPop D (y p) :=
    funext fun y => (calr_int D g hg hfin y).2
  rw [this]
  refine Finset.measurable_sum _ fun p _ => ?_
  exact ((ca_LamPop_cont D).measurable.comp (measurable_pi_apply p)).const_mul _

private theorem calr_tendsto (D : ℝ) (g : ℕ → Θ → Θ) (hg : ∀ n, Measurable (g n))
    (hfin : ∀ n, (Set.range (g n)).Finite) (hK : ∀ n, ∀ θ ∈ Kbox, g n θ ∈ Kbox)
    (hd : ∀ n, ∀ θ ∈ Kbox, dist (g n θ) θ ≤ 1 / ((n : ℝ) + 1))
    (y : Obs) (hy : ContinuousOn y Kbox) :
    Tendsto (fun n => ∫ θ in Kbox, LamPop D (y (g n θ))) atTop
      (𝓝 (∫ θ in Kbox, LamPop D (y θ))) := by
  have hφ : ContinuousOn (fun θ => LamPop D (y θ)) Kbox := (ca_LamPop_cont D).comp_continuousOn hy
  have hu := ca_Kbox_compact.uniformContinuousOn_of_continuous hφ
  have hV : 0 < (volume Kbox).toReal := ENNReal.toReal_pos ca_volK_pos.ne' ca_volK_lt_top.ne
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / (2 * (volume Kbox).toReal))
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  have hn' : 1 / ((n : ℝ) + 1) < δ := by
    refine lt_of_le_of_lt ?_ hN
    apply one_div_le_one_div_of_le (by positivity)
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hI1 := (calr_int D (g n) (hg n) (hfin n) y).1
  have hI2 : IntegrableOn (fun θ => LamPop D (y θ)) Kbox volume :=
    hφ.integrableOn_compact ca_Kbox_compact
  rw [Real.dist_eq, ← integral_sub hI1 hI2]
  have hb : ‖∫ θ in Kbox, (LamPop D (y (g n θ)) - LamPop D (y θ))‖ ≤
      ε / (2 * (volume Kbox).toReal) * (volume.real Kbox) := by
    refine norm_setIntegral_le_of_norm_le_const ca_volK_lt_top fun θ hθ => ?_
    have := hδ' θ hθ (g n θ) (hK n θ hθ) (by
      rw [dist_comm]; exact lt_of_le_of_lt (hd n θ hθ) hn')
    rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
    exact this.le
  rw [Real.norm_eq_abs] at hb
  have : ε / (2 * (volume Kbox).toReal) * (volume.real Kbox) = ε / 2 := by
    rw [Measure.real]; field_simp
  rw [this] at hb
  linarith

theorem ca_lr_measurable (D : ℝ) : ∃ f : Obs → ℝ, Measurable f ∧ (∀ y, 0 ≤ f y) ∧
    ∀ y : Obs, ContinuousOn y Kbox → (∀ θ ∈ Kbox, 0 ≤ y θ) → f y = lrPop D y := by
  choose g hg hfin hK hd using ca_grid
  refine ⟨fun y => ((volume Kbox).toReal)⁻¹ *
    (liminf (fun n => ENNReal.ofReal (∫ θ in Kbox, LamPop D (y (g n θ)))) atTop).toReal,
    ?_, fun y => mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg, ?_⟩
  · refine Measurable.const_mul ?_ _
    refine ENNReal.measurable_toReal.comp ?_
    refine Measurable.liminf fun n => ?_
    exact ENNReal.measurable_ofReal.comp (calr_meas D (g n) (hg n) (hfin n))
  · intro y hy hy0
    have ht := calr_tendsto D g hg hfin hK hd y hy
    have hI : 0 ≤ ∫ θ in Kbox, LamPop D (y θ) :=
      setIntegral_nonneg ca_Kbox_measurable fun θ hθ => ca_LamPop_nonneg D (hy0 θ hθ)
    have h2 := ((ENNReal.continuous_ofReal.tendsto _).comp ht).liminf_eq
    simp only [Function.comp_def] at h2
    simp only [h2, ENNReal.toReal_ofReal hI]
    rfl

end GwPaper.Cr
