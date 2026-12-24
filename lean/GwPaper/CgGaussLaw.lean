-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaMain
import GwPaper.CgDefs

/-!
# CgGaussLaw: stationarity of the jet law

`P.map (jetVec (cgShift X θ₁)) = P.map (jetVec X)` for an M_IQ field: both are Gaussian (`ca_jet_gaussian`, applied to
`X` and to the translate, which is M_IQ by `ca_shift`), centred (`ca_jet_mean`), with the same covariance `jetCov`
(`ca_jet_cov`). Design notes step 3 ("the law of the face jet at any point equals that at 0").

## Proof plan
`hX' := ca_shift hX θ₁` (its field is `cgShift X θ₁` by `rfl`). `h1 := ca_jet_gaussian hX`, `h2 := ca_jet_gaussian hX'`;
`have := h1.isGaussian_map; have := h2.isGaussian_map`. Apply `IsGaussian.ext_covarianceBilinDual`
(Mathlib/Probability/Distributions/Gaussian/CharFun.lean; `E = JetIdx → ℝ` is a finite-dimensional normed space, not an inner
product space, so use the `Dual` version):
* means: `(P.map Y)[id] = ∫ ω, Y ω ∂P` (`integral_map` with `h.aemeasurable`, `aestronglyMeasurable_id`); a Pi-valued integral is
  computed coordinatewise (`funext p`, `integral_apply`/`eval_integral` with integrability `h.integrable`), each `= 0` by
  `ca_jet_mean` (for both fields).
* covariances: `ext L L'`; `covarianceBilinDual_apply` (needs `MemLp id 2`: `IsGaussian.memLp_two_id`) gives
  `∫ L(x - m) L'(x - m) d(P.map Y)` with `m = 0`; `integral_map`; expand `L y = Σ_p L (Pi.single p 1) * y p`
  (`L.map_sum` on `y = Σ_p y p • Pi.single p 1`, `Finset.univ_sum_single`), same for `L'`; `integral_finsetSum` (each
  product integrable: `MemLp.integrable_mul` of two `MemLp 2` coordinates, from `h.memLp_two` composed with
  `ContinuousLinearMap.proj p`); `integral_const_mul`; then `ca_jet_cov` for both fields gives `Σ_{p,q} L e_p L' e_q jetCov p q`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

private lemma cggl_mean {Z : Θ → Ω → V4} (hZ : IsMIQField P Z) :
    (P.map (jetVec Z))[id] = 0 := by
  have h := ca_jet_gaussian hZ
  have := h.isGaussian_map
  have := hZ.isProb
  have hint : Integrable (jetVec Z) P := h.integrable
  have : (P.map (jetVec Z))[id] = ∫ ω, jetVec Z ω ∂P := by
    simp only [id]
    exact integral_map h.aemeasurable aestronglyMeasurable_id
  rw [this]
  funext p
  rw [eval_integral (fun i => hint.eval i) p]
  simpa using ca_jet_mean hZ p

private lemma cggl_expand (L : StrongDual ℝ (JetIdx → ℝ)) (y : JetIdx → ℝ) :
    L y = ∑ p : JetIdx, L (Pi.single p 1) * y p := by
  conv_lhs => rw [show y = ∑ p : JetIdx, y p • (Pi.single p 1 : JetIdx → ℝ) from by
    ext q; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma cggl_cov {Z : Θ → Ω → V4} (hZ : IsMIQField P Z) (L L' : StrongDual ℝ (JetIdx → ℝ)) :
    covarianceBilinDual (P.map (jetVec Z)) L L' =
      ∑ p : JetIdx, ∑ q : JetIdx, L (Pi.single p 1) * L' (Pi.single q 1) * jetCov p q := by
  have h := ca_jet_gaussian hZ
  have := h.isGaussian_map
  have := hZ.isProb
  rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id, cggl_mean hZ]
  simp only [sub_zero]
  rw [integral_map h.aemeasurable (by fun_prop)]
  have hm : ∀ p : JetIdx, MemLp (fun ω => jetVec Z ω p) 2 P := fun p => by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx => ℝ) p).comp_memLp' h.memLp_two
    exact this
  have key : ∀ y : JetIdx → ℝ, L y * L' y =
      ∑ p : JetIdx, ∑ q : JetIdx, (L (Pi.single p 1) * L' (Pi.single q 1)) * (y p * y q) := by
    intro y
    rw [cggl_expand L y, cggl_expand L' y, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp_rw [key]
  have hI : ∀ p q : JetIdx, Integrable (fun ω => (L (Pi.single p 1) * L' (Pi.single q 1)) *
      (jetVec Z ω p * jetVec Z ω q)) P := fun p q =>
    ((hm p).integrable_mul (hm q)).const_mul _
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hI p q)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => hI p q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, ca_jet_cov hZ]

theorem cg_jet_law_shift (hX : IsMIQField P X) (θ₁ : Θ) :
    P.map (jetVec (cgShift X θ₁)) = P.map (jetVec X) := by
  have hX' : IsMIQField P (cgShift X θ₁) := ca_shift hX θ₁
  have := (ca_jet_gaussian hX).isGaussian_map
  have := (ca_jet_gaussian hX').isGaussian_map
  refine IsGaussian.ext_covarianceBilinDual ?_ ?_
  · rw [cggl_mean hX, cggl_mean hX']
  · ext L L'
    rw [cggl_cov hX', cggl_cov hX]

end GwPaper.Cr
