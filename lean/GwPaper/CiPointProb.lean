-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaMain
import GwPaper.CiGam
import GwPaper.CiAmp

/-!
# CiPointProb: the detection probability at the signal template (package of part Ci)

`ci_point_prob`: for an M_IQ field, `x ≥ 0`, any template `θ₀` and amplitude `A`,
`ofReal (Q(x; |A|²)) ≤ P(2F(θ₀) ≥ x)` where `2F(θ₀) = |X_{θ₀} + A|²` (the signal mean at the signal template is
`A`, `ci_sigMean_self`) and `Q = GwQ1.Qtail` is the tail of `ncx2_4`.

## Proof plan
1. `ci_sigMean_self θ₀ A` rewrites `ca_twoF_signal_law hX θ₀ A` to
   `P.map (fun ω => twoF (X θ₀ ω + A)) = GwQ1.ncx2 (twoF A).toNNReal`.
2. Measurability of `g ω = twoF (X θ₀ ω + A)`: `twoF` is continuous (`continuous_finset_sum`, `continuous_apply`,
   `.pow`), `hX.meas θ₀` plus `measurable_const` (`Measurable.add`), so `g` is measurable.
3. `P {ω | x ≤ g ω} = P.map g (Ici x)` (`Measure.map_apply hg measurableSet_Ici`, `Set.preimage`, `Set.mem_Ici`).
4. `ncx2 _ (Ioi x) ≤ ncx2 _ (Ici x)` (`measure_mono Ioi_subset_Ici_self`) and
   `GwQ1.ncx2_Ioi _ hx : ncx2 λ (Ioi x) = ofReal (Qtail x λ)`, with `Real.coe_toNNReal _ (ci_twoF_nonneg A)`.

-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ci_point_prob (hX : IsMIQField P X) {x : ℝ} (hx : 0 ≤ x) (θ₀ : Θ) (A : V4) :
    ENNReal.ofReal (GwQ1.Qtail x (twoF A)) ≤ P {ω | x ≤ twoF (X θ₀ ω + A)} := by
  have hlaw : P.map (fun ω => twoF (X θ₀ ω + A)) = GwQ1.ncx2 (Real.toNNReal (twoF A)) := by
    have h := ca_twoF_signal_law hX θ₀ A
    rw [ci_sigMean_self] at h
    exact h
  have hcont : Continuous (fun v : V4 => twoF v) := by
    unfold twoF
    fun_prop
  have hg : Measurable (fun ω => twoF (X θ₀ ω + A)) :=
    hcont.measurable.comp ((hX.meas θ₀).add measurable_const)
  calc ENNReal.ofReal (GwQ1.Qtail x (twoF A))
        = ENNReal.ofReal (GwQ1.Qtail x ((Real.toNNReal (twoF A) : ℝ))) := by
          rw [Real.coe_toNNReal _ (ci_twoF_nonneg A)]
    _ = GwQ1.ncx2 (Real.toNNReal (twoF A)) (Set.Ioi x) := (GwQ1.ncx2_Ioi _ hx).symm
    _ ≤ GwQ1.ncx2 (Real.toNNReal (twoF A)) (Set.Ici x) :=
          measure_mono Set.Ioi_subset_Ici_self
    _ = P.map (fun ω => twoF (X θ₀ ω + A)) (Set.Ici x) := by rw [hlaw]
    _ = P {ω | x ≤ twoF (X θ₀ ω + A)} := by
          rw [Measure.map_apply hg measurableSet_Ici]
          rfl

end GwPaper.Cr
