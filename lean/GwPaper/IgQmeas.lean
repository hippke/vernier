-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgDefs

/-!
# Sub-part Ig, package IgQmeas: measurability of the orientation profile `c ↦ Q(t; λ(D,c))`

## Proof plan
`Qtail t λ = Σ'_j poisW (λ/2) j · chiSf (j+1) t`. Let `f n c := Σ_{j<n} poisW (lamOf D c / 2) j * chiSf (j+1) t`.
* Each `f n` is measurable: it is continuous (`GwQ1.poisW`, `GwQ1.lamOf`, `GwQ1.Rdepth`, `GwQ1.gOrient` are built from
  `exp`, powers, products and constants): `unfold GwQ1.poisW GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient; fun_prop`
  (or `Continuous.measurable (by continuity)`; `Finset.measurable_sum`).
* Pointwise limit: `tendsto_pi_nhds.2 fun c => (GwQ1.summable_tail_terms ht (GwQ1.lamOf_nonneg D c)).hasSum.tendsto_sum_nat`.
* Conclude with `measurable_of_tendsto_metrizable (fun n => hmeas n) hlim`
  (`Mathlib/MeasureTheory/Constructions/BorelSpace/Metrizable.lean`).
-/

open MeasureTheory Real Finset Filter Topology

noncomputable section

namespace GwPaper.Ik

theorem ig_measurable_Qtail (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun c : ℝ => GwQ1.Qtail t (GwQ1.lamOf D c)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun c : ℝ =>
      ∑ j ∈ range n, GwQ1.poisW (GwQ1.lamOf D c / 2) j * GwQ1.chiSf (j + 1) t) := by
    intro n
    unfold GwQ1.poisW GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient
    fun_prop
  have hlim : Tendsto (fun n : ℕ => fun c : ℝ =>
      ∑ j ∈ range n, GwQ1.poisW (GwQ1.lamOf D c / 2) j * GwQ1.chiSf (j + 1) t) atTop
      (𝓝 (fun c : ℝ => GwQ1.Qtail t (GwQ1.lamOf D c))) :=
    tendsto_pi_nhds.2 fun c =>
      (GwQ1.summable_tail_terms ht (GwQ1.lamOf_nonneg D c)).hasSum.tendsto_sum_nat
  exact measurable_of_tendsto_metrizable hmeas hlim

end GwPaper.Ik
