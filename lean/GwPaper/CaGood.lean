-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaGSeries

/-!
# Ca: the good set `{ω | Σ ρ_m |ω_m| < ∞}` is measurable and has full measure

**Plan.** Measurability: for nonnegative terms, `Summable f ↔ Σ' (ofReal f) ≠ ∞`
(`ENNReal.tsum_coe_ne_top_iff_summable` with `Real.toNNReal`, or `summable_of_sum_le` / `Summable.of_nonneg_of_le`);
the map `ω ↦ Σ' m, ENNReal.ofReal (ρ m * |ω m|)` is measurable (`Measurable.ennreal_tsum`), so the set is the
preimage of `{∞}ᶜ`. Full measure: `ca_series_summable_ae` with `c = ρ` (`|ρ m| = ρ m`). About 50 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma ca_good_summable_of_tsum_ne_top {M : Type*} {f : M → ℝ} (hf : ∀ m, 0 ≤ f m)
    (h : ∑' m, ENNReal.ofReal (f m) ≠ ∞) : Summable f := by
  refine (ENNReal.summable_toReal h).congr fun m => ?_
  exact ENNReal.toReal_ofReal (hf m)

theorem ca_good_measurableSet {M : Type*} [Countable M] (ρ : M → ℝ) (hρ0 : ∀ m, 0 ≤ ρ m) :
    MeasurableSet (caGood ρ) := by
  have hset : caGood ρ = (fun ω : M → ℝ => ∑' m, ENNReal.ofReal (ρ m * |ω m|)) ⁻¹' {∞}ᶜ := by
    ext ω
    simp only [caGood, mem_setOf_eq, mem_preimage, mem_compl_iff, mem_singleton_iff]
    constructor
    · intro h
      exact h.tsum_ofReal_ne_top
    · intro h
      exact ca_good_summable_of_tsum_ne_top (fun m => mul_nonneg (hρ0 m) (abs_nonneg _)) h
  have hg : Measurable fun ω : M → ℝ => ∑' m, ENNReal.ofReal (ρ m * |ω m|) :=
    Measurable.tsum fun m => by fun_prop
  rw [hset]
  exact hg (measurableSet_singleton _).compl

theorem ca_good_ae {M : Type*} [Countable M] (ρ : M → ℝ) (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : Summable ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : M => gaussianReal 0 1), ω ∈ caGood ρ := by
  have hc : Summable fun m => |ρ m| := hρ.congr fun m => (abs_of_nonneg (hρ0 m)).symm
  filter_upwards [ca_series_summable_ae ρ hc] with ω hω
  show Summable fun m => ρ m * |ω m|
  refine hω.congr fun m => ?_
  rw [abs_of_nonneg (hρ0 m)]

end GwPaper.Cr
