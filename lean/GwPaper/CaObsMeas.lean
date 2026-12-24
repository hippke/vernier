-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaKvol
import GwPaper.CaGam

/-!
# Ca: measurability of the field, the observation maps and the population map

**Plan.**
* `ca_X_jointMeas`: `measurable_uncurry_of_continuous_of_measurable` (paths continuous: `hX.smooth ω`.continuous,
  coordinates measurable: `hX.meas`); `Θ` is second countable / metrizable.
* `ca_path_meas`: `measurable_pi_lambda` with `hX.meas`.
* `ca_obsMap_meas`: `measurable_pi_lambda`; each coordinate is `indicator` of a measurable function of one
  coordinate (`measurable_pi_apply`, `Measurable.indicator` is not needed: the set is in `Θ`, so it is `if θ ∈ K`
  with a constant condition: `Set.indicator_apply`, `split_ifs`).
* `ca_obs0_meas`: `ca_obsMap_meas.comp ca_path_meas`.
* `ca_ampOf_meas`: `lamOf D` continuous (polynomial), `Real.sqrt`, `unitDir` measurable (`Measurable.inv`,
  `Measurable.smul`).
* `ca_obs1_meas`: `measurable_pi_lambda`; coordinate `θ`: `X θ` measurable composed with the last projection,
  `θ₀ ↦ Rcov (gam (θ₀ - θ))` continuous (`ca_Rcov_contDiff 0`), `Matrix.mulVec` continuous/measurable in both
  arguments (`Continuous.matrix_mulVec` or explicit finite sums), `twoF` continuous. About 120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ca_X_jointMeas (hX : IsMIQField P X) : Measurable (fun p : Θ × Ω => X p.1 p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := X)
    (fun ω => (hX.smooth ω).continuous) hX.meas
  exact h

theorem ca_path_meas (hX : IsMIQField P X) : Measurable (fun ω : Ω => fun θ => X θ ω) := by
  exact Measurable.of_eval hX.meas

theorem ca_obsMap_meas : Measurable (fun x : Θ → V4 => (Kbox.indicator fun θ => twoF (x θ) : Obs)) := by
  refine Measurable.of_eval (fun θ => ?_)
  by_cases hθ : θ ∈ Kbox
  · have : (fun x : Θ → V4 => (Kbox.indicator (fun θ => twoF (x θ)) : Obs) θ)
        = fun x => twoF (x θ) := by
      funext x; simp [Set.indicator_of_mem hθ]
    rw [this]
    unfold twoF
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact ((measurable_pi_apply i).comp (measurable_pi_apply θ)).pow_const 2
  · have : (fun x : Θ → V4 => (Kbox.indicator (fun θ => twoF (x θ)) : Obs) θ)
        = fun _ => 0 := by
      funext x; simp [Set.indicator_of_notMem hθ]
    rw [this]
    exact measurable_const

theorem ca_obs0_meas (hX : IsMIQField P X) : Measurable (obs0 X) := by
  exact ca_obsMap_meas.comp (ca_path_meas hX)

theorem ca_ampOf_meas (D : ℝ) : Measurable (fun p : ℝ × V4 => ampOf D p.1 p.2) := by
  unfold ampOf
  have hlam : Measurable (fun c : ℝ => Real.sqrt (GwQ1.lamOf D c)) := by
    have hc : Continuous (fun c : ℝ => GwQ1.lamOf D c) := by
      unfold GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient
      fun_prop
    exact hc.measurable.sqrt
  have htwoF : Measurable (fun z : V4 => twoF z) := by
    unfold twoF
    exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).pow_const 2)
  have hdir : Measurable (fun z : V4 => unitDir z) := by
    unfold unitDir
    exact (htwoF.sqrt.inv).smul measurable_id
  exact (hlam.comp measurable_fst).smul (hdir.comp measurable_snd)

theorem ca_obs1_meas (hX : IsMIQField P X) (D : ℝ) :
    Measurable (fun q : ℝ × Θ × V4 × Ω => obs1 X q.2.1 (ampOf D q.1 q.2.2.1) q.2.2.2) := by
  refine Measurable.of_eval (fun θ => ?_)
  by_cases hθ : θ ∈ Kbox
  · have : (fun q : ℝ × Θ × V4 × Ω => (obs1 X q.2.1 (ampOf D q.1 q.2.2.1) q.2.2.2 : Obs) θ)
        = fun q => twoF (X θ q.2.2.2 + sigMean q.2.1 (ampOf D q.1 q.2.2.1) θ) := by
      funext q; unfold obs1; rw [Set.indicator_of_mem hθ]
    rw [this]
    have hA : Measurable (fun q : ℝ × Θ × V4 × Ω => ampOf D q.1 q.2.2.1) := by
      have h1 : Measurable (fun q : ℝ × Θ × V4 × Ω => (q.1, q.2.2.1)) :=
        by fun_prop
      have h2 : Measurable ((fun p : ℝ × V4 => ampOf D p.1 p.2) ∘
          (fun q : ℝ × Θ × V4 × Ω => (q.1, q.2.2.1))) := (ca_ampOf_meas D).comp h1
      exact h2
    have hθ0 : Measurable (fun q : ℝ × Θ × V4 × Ω => q.2.1) := by fun_prop
    have hSig : Measurable (fun q : ℝ × Θ × V4 × Ω => sigMean q.2.1 (ampOf D q.1 q.2.2.1) θ) := by
      refine Measurable.of_eval (fun i => ?_)
      unfold sigMean Matrix.mulVec dotProduct
      refine Finset.measurable_sum _ (fun j _ => ?_)
      have hc : Continuous (fun θ₀ : Θ => Rcov (gam (θ₀ - θ)) i j) :=
        (ca_Rcov_contDiff 0 i j).continuous.comp (continuous_id.sub continuous_const)
      exact (hc.measurable.comp hθ0).mul ((measurable_pi_apply j).comp hA)
    have hXθ : Measurable (fun q : ℝ × Θ × V4 × Ω => X θ q.2.2.2) :=
      (hX.meas θ).comp (by fun_prop : Measurable (fun q : ℝ × Θ × V4 × Ω => q.2.2.2))
    have hsum := hXθ.add hSig
    unfold twoF
    exact Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).comp hsum).pow_const 2)
  · have : (fun q : ℝ × Θ × V4 × Ω => (obs1 X q.2.1 (ampOf D q.1 q.2.2.1) q.2.2.2 : Obs) θ)
        = fun _ => 0 := by
      funext q; unfold obs1; rw [Set.indicator_of_notMem hθ]
    rw [this]
    exact measurable_const

end GwPaper.Cr
