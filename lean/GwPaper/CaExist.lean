-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaSmooth
import GwPaper.CaSerMoments
import GwPaper.CaCovSum

/-!
# Ca: the constructed field is an M_IQ field

**Plan.** Fields of `IsMIQField caP caX`: `isProb` (`caP` is `infinitePi`, instance), `meas` (`ca_ser_meas`),
`gaussian` (`ca_ser_gaussian`), `mean_zero` (`ca_ser_mean`), `cov` (`ca_ser_cov` then `ca_W_cov`),
`smooth` (`ca_X_smooth`); side conditions `ca_weight_nonneg`, `ca_weight_summable`, `ca_W_bound`;
`caX = caSerX caW caWeight` and `caP = infinitePi ..` by `rfl`. About 30 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem ca_field_exists_aux : IsMIQField caP caX := by
  refine
    { isProb := by unfold caP; infer_instance
      meas := fun θ => ca_ser_meas caW caWeight ca_weight_nonneg ca_W_bound θ
      gaussian := ca_ser_gaussian caW caWeight ca_weight_nonneg ca_weight_summable ca_W_bound
      mean_zero := fun θ i => ca_ser_mean caW caWeight ca_weight_nonneg ca_weight_summable ca_W_bound θ i
      cov := fun θ θ' i j => ?_
      smooth := fun ω => ca_X_smooth ω }
  have h := ca_ser_cov caW caWeight ca_weight_nonneg ca_weight_summable ca_W_bound θ θ' i j
  unfold caP caX
  rw [h]
  exact ca_W_cov θ θ' i j

end GwPaper.Cr
