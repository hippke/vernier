-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDouble
import GwExponent.Footprint.SixthMoment

/-!
# Yg package: order 2 with opposite signs from the proved pair bound `pairResponse_sixth`

Statements:
* `yg_ext_pair_eq`: `yeExt (+,-) f λ = pairResponse (q ↦ f ![q.1, q.2]) λ`.
* `yg_cont_pair`: the continuous estimate of order 2 for `(+,-)` with `C = 32π²`, `a = 0` (global in `λ`, restricted to
  the box), for every `f ∈ L¹ ∩ L²` (the support condition is not needed).
* `yg_disc_pair`: the sampled estimate of order 2 for every pattern of net sign `0`, log power `0`.
Source:, plan item 2; `Footprint/SixthMoment.lean` (`pairResponse_sixth`). Difficulty: easy-medium.

Proof plan.
* `yg_ext_pair_eq`: unfold `yeExt`, `yeExtG`, `pairResponse`, `yePhase`. `yeF ![true,false] x = cubicp (x 0) - cubicp (x 1)`
  (`yeF`, `Fin.sum_univ_two`, `yeSgn`, `one_smul`, `neg_one_smul`, `sub_eq_add_neg`). Change variables with
  `(measurePreserving_finTwoArrow (volume : Measure ℝ))` : `MeasurePreserving MeasurableEquiv.finTwoArrow (Measure.pi _)
  (volume.prod volume)`; `volume` on `Fin 2 → ℝ` is `Measure.pi` (`MeasureTheory.volume_pi`), on `ℝ × ℝ` it is
  `volume.prod volume` (`rfl`). Use `MeasurePreserving.integral_comp'` (or `.symm` and `integral_comp` with the
  measurable equivalence) and `MeasurableEquiv.finTwoArrow_symm_apply` (`= ![p.1, p.2]`); then
  `Matrix.cons_val_zero`, `Matrix.cons_val_one`, `Matrix.head_cons`.
* `yg_cont_pair`: `intro T' _ f hf1 hf2 _`; `K q := f ![q.1, q.2]`. Integrability and `L²` of `K`:
  `(measurePreserving_finTwoArrow volume).symm.integrable_comp_emb MeasurableEquiv.measurableEmbedding` and
  `MemLp.comp_measurePreserving`. Then
  `∫⁻_{box} ‖yeExt‖ₑ^(12/2) ≤ ∫⁻ ‖pairResponse K‖ₑ^6` (`yg_ext_pair_eq`, `(12:ℝ)/((2:ℕ):ℝ) = 6`, `ENNReal.rpow_natCast`,
  `setLIntegral_le_lintegral`) `≤ ofReal(32π²) (∫⁻ ‖K‖ₑ²)³` (`pairResponse_sixth K hK1 hK2`), and
  `∫⁻ q, ‖K q‖ₑ^2 = ∫⁻ x, ‖f x‖ₑ^2` (`MeasurePreserving.lintegral_comp_emb` with the same equivalence), `(·)^3 = (·)^((6:ℝ)/↑2)`
  (`ENNReal.rpow_natCast`, `norm_num`), `(1 + log T')^0 = 1`, `mul_one`.
* `yg_disc_pair`: `obtain ⟨C', hC', h'⟩ :=
  yg_transfer_est 2 (by norm_num) (by norm_num) ![true,false] L hL 0 (32 * π²) (by positivity) (yg_cont_pair L hL)`;
  then for `ε` with net `0`: `obtain ⟨σ, hσ⟩ := yg_perm_exists2 ε hε`; `yg_disc_of_perm σ ε (hσ ▸ h')`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The order-2 extension with opposite signs is the pair response of the kernel in product coordinates. -/
theorem yg_ext_pair_eq (f : (Fin 2 → ℝ) → ℂ) (lam : ℝ × ℝ × ℝ) :
    yeExt ![true, false] f lam = pairResponse (fun q => f ![q.1, q.2]) lam := by
  have hmp := (measurePreserving_finTwoArrow (volume : Measure ℝ))
  unfold yeExt yeExtG pairResponse
  have : ∀ x : Fin 2 → ℝ, yeF ![true, false] x = cubicp (x 0) - cubicp (x 1) := by
    intro x
    simp [yeF, Fin.sum_univ_two, yeSgn, sub_eq_add_neg]
  simp only [this, yePhase]
  have h2 := hmp.symm.integral_comp' (g := fun x : Fin 2 → ℝ => f x * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (x 0) - cubicp (x 1)) : ℂ)))
  rw [volume_pi]
  rw [← h2]
  simp [MeasurableEquiv.finTwoArrow_symm_apply]
  rfl

/-- The continuous estimate of order 2 with opposite signs (`C = 32π²`, no log loss), from `pairResponse_sixth`. -/
theorem yg_cont_pair (L : ℝ) (hL : 1 ≤ L) : ygContEst 2 ![true, false] L (32 * Real.pi ^ 2) 0 := by
  intro T' _ f hf1 hf2 _
  have hmp := (measurePreserving_finTwoArrow (volume : Measure ℝ))
  have hmp' : MeasurePreserving MeasurableEquiv.finTwoArrow.symm (volume : Measure (ℝ × ℝ)) (volume : Measure (Fin 2 → ℝ)) := by
    rw [volume_pi]; exact hmp.symm
  have hK1 : Integrable (fun q : ℝ × ℝ => f ![q.1, q.2]) := by
    have := (hmp'.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).2 hf1
    simpa [Function.comp_def, MeasurableEquiv.finTwoArrow_symm_apply] using this
  have hK2 : MemLp (fun q : ℝ × ℝ => f ![q.1, q.2]) 2 := by
    have := hf2.comp_measurePreserving hmp'
    simpa [Function.comp_def, MeasurableEquiv.finTwoArrow_symm_apply] using this
  have hmass : ∫⁻ q : ℝ × ℝ, ‖f ![q.1, q.2]‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    have := hmp'.lintegral_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding (fun x : Fin 2 → ℝ => ‖f x‖ₑ ^ 2)
    simpa [Function.comp_def, MeasurableEquiv.finTwoArrow_symm_apply] using this
  have h6 := pairResponse_sixth _ hK1 hK2
  have e1 : ((12 : ℝ) / ((2 : ℕ) : ℝ)) = ((6 : ℕ) : ℝ) := by norm_num
  have e2 : ((6 : ℝ) / ((2 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
  rw [e1, e2]
  simp only [ENNReal.rpow_natCast]
  simp only [yg_ext_pair_eq]
  calc ∫⁻ lam in yeBox L, ‖pairResponse (fun q : ℝ × ℝ => f ![q.1, q.2]) lam‖ₑ ^ 6
      ≤ ∫⁻ lam, ‖pairResponse (fun q : ℝ × ℝ => f ![q.1, q.2]) lam‖ₑ ^ 6 := setLIntegral_le_lintegral _ _
    _ ≤ _ := h6
    _ = _ := by rw [hmass]; simp

/-- The sampled estimate of order 2 for every balanced pattern, without log loss. -/
theorem yg_disc_pair (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : Fin 2 → Bool, yeNet ε = 0 → ygDiscEst 2 ε L C 0 := by
  obtain ⟨C', hC', h'⟩ := yg_transfer_est 2 (by norm_num) (by norm_num) ![true, false] L hL 0 (32 * Real.pi ^ 2)
    (by positivity) (yg_cont_pair L hL)
  refine ⟨C', hC', fun ε hε => ?_⟩
  obtain ⟨σ, hσ⟩ := yg_perm_exists2 ε hε
  exact yg_disc_of_perm σ ε (hσ ▸ h')

end GwExponent.Algebra
