-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaLaw0
import GwQ4.Gauss

/-!
# Ca: at the signal template `2F` is noncentral chi-square(4, |A|²)

**Plan.** `ca_sigMean_self`: `sigMean θ₀ A θ₀ = Rcov (gam 0) *ᵥ A = A` (`sub_self`, `ca_Rcov_zero`,
`Matrix.one_mulVec`). Then `P.map (twoF ∘ (· + A) ∘ X θ₀) = (P.map (X θ₀)).map (fun x => Σ (x k + A k)²)`
(`Measure.map_map`, `hX.meas θ₀`) `= eta4.map .. = ncx2 (twoF A).toNNReal` by `ca_law_X` and
`GwQ4.law_sumsq_eq_ncx2` (with `Real.coe_toNNReal _ (twoF A ≥ 0)`). About 40 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ca_sigMean_self (θ₀ : Θ) (A : V4) : sigMean θ₀ A θ₀ = A := by
  unfold sigMean
  rw [sub_self, ca_Rcov_zero, Matrix.one_mulVec]

theorem ca_twoF_law (hX : IsMIQField P X) (θ₀ : Θ) (A : V4) :
    P.map (fun ω => twoF (X θ₀ ω + sigMean θ₀ A θ₀)) = GwQ1.ncx2 (Real.toNNReal (twoF A)) := by
  have hg : Measurable fun x : V4 => ∑ k, (x k + A k) ^ 2 := by fun_prop
  have hfun : (fun ω => twoF (X θ₀ ω + sigMean θ₀ A θ₀)) =
      (fun x : V4 => ∑ k, (x k + A k) ^ 2) ∘ X θ₀ := by
    funext ω
    rw [ca_sigMean_self]
    rfl
  have hnn : ∑ k, A k ^ 2 = ((Real.toNNReal (twoF A) : NNReal) : ℝ) := by
    have h0 : 0 ≤ twoF A := Finset.sum_nonneg fun i _ => sq_nonneg (A i)
    rw [Real.coe_toNNReal _ h0]
    rfl
  rw [hfun, ← Measure.map_map hg (hX.meas θ₀), ca_law_X hX θ₀]
  exact GwQ1.law_sumsq_eq_ncx2 A (Real.toNNReal (twoF A)) hnn

end GwPaper.Cr
