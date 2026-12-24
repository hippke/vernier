-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs

/-!
# CcCoefUniq: uniqueness of real power-series coefficients (package)

Statement `cc_coef_unique`: if `Σ a_n t^n` and `Σ b_n t^n` both converge to `F t` for every `t ∈ (-δ, δ)`, `δ > 0`,
then `a = b`.

## Proof plan
1. Put `c = a - b`; `HasSum (fun n => c n * t^n) 0` on `(-δ, δ)` (`HasSum.sub`, `sub_mul`, `sub_self`).
2. Power series: `p := FormalMultilinearSeries.ofScalars ℝ c` (Mathlib `Mathlib/Analysis/Analytic/OfScalars.lean`).
   Fix `0 < ρ < δ`; summability of `c n ρ^n` gives bounded terms, so the radius of `p` is `≥ ρ`
   (`FormalMultilinearSeries.le_radius_of_bound`), and `HasFPowerSeriesOnBall (fun t => Σ' n, c n * t^n) p 0 ρ`
   (`FormalMultilinearSeries.hasFPowerSeriesOnBall` / `ofScalars_apply_eq`, `ofScalarsSum`). The sum function vanishes on
   `(-ρ, ρ)` by step 1, hence `HasFPowerSeriesAt 0 p 0` (`HasFPowerSeriesAt.congr` with the eventual equality).
3. `HasFPowerSeriesAt.eq_zero` gives `p = 0`, so `c n = 0` (`FormalMultilinearSeries.ofScalars_eq_zero`).
   Elementary alternative: strong induction on `n`; if `c_0 = … = c_{n-1} = 0` then `Σ_k c_{n+k} t^k = 0` for
   `t ∈ (0, δ)` (divide by `t^n`), and letting `t → 0⁺` (continuity of a power series inside its interval, e.g. by
   `tendsto` of a uniformly convergent series on `[0, ρ]`, `tendsto_tsum_of_dominated_convergence`) gives `c_n = 0`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_coef_unique {a b : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (ha : ∀ t ∈ Ioo (-δ) δ, HasSum (fun n => a n * t ^ n) (F t))
    (hb : ∀ t ∈ Ioo (-δ) δ, HasSum (fun n => b n * t ^ n) (F t)) :
    a = b := by
  set c : ℕ → ℝ := fun n => a n - b n with hcdef
  have hc : ∀ t ∈ Ioo (-δ) δ, HasSum (fun n => c n * t ^ n) 0 := by
    intro t ht
    have := (ha t ht).sub (hb t ht)
    simpa [hcdef, sub_mul] using this
  set ρ : ℝ≥0 := ⟨δ / 2, by linarith⟩ with hρ
  have hρv : (ρ : ℝ) = δ / 2 := rfl
  have hρmem : ((ρ : ℝ)) ∈ Ioo (-δ) δ := by
    rw [hρv]; constructor <;> linarith
  have hρpos : (0 : ℝ) < ρ := by rw [hρv]; linarith
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c with hp
  have hbound : ∃ C, ∀ n : ℕ, ‖p n‖ * (ρ : ℝ) ^ n ≤ C := by
    have ht := (hc ρ hρmem).summable.tendsto_atTop_zero
    obtain ⟨C, hC⟩ := ht.norm.bddAbove_range
    refine ⟨C, fun n => ?_⟩
    have h1 : ‖p n‖ = ‖c n‖ := by simp [hp]
    have h2 := hC ⟨n, rfl⟩
    simpa [h1, norm_mul, norm_pow, abs_of_pos hρpos] using h2
  obtain ⟨C, hC⟩ := hbound
  have hrad : (ρ : ENNReal) ≤ p.radius := p.le_radius_of_bound C hC
  have hpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hρpos) hrad
  have hball := p.hasFPowerSeriesOnBall hpos
  have hev : p.sum =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have hm : Metric.ball (0 : ℝ) ρ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hρpos
    filter_upwards [hm] with x hx
    have hx' : |x| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hxm : x ∈ Ioo (-δ) δ := by
      rw [abs_lt, hρv] at hx'
      constructor <;> linarith [hx'.1, hx'.2]
    have := (hc x hxm).tsum_eq
    simp only [FormalMultilinearSeries.sum, Pi.zero_apply]
    rw [← this]
    refine tsum_congr fun n => ?_
    simp [hp, mul_comm]
  have hzero : p = 0 := hball.hasFPowerSeriesAt.eq_zero_of_eventually hev
  funext n
  have : c n = 0 := by
    have := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q n) hzero
    exact (FormalMultilinearSeries.ofScalars_eq_zero (c := c) ℝ n).1 (by simpa [hp] using this)
  simpa [hcdef, sub_eq_zero] using this

end GwPaper.Cr
