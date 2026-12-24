-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpGpRot
import GwPaper.OpGpLaw

/-!
# OpCrInv: the law of Cr's 2F-field observation depends on the amplitude only through `|A|`

## Proof plan
* `op_obs1_law_path`: `Cr.obs1 X θ₀ B = G ∘ (fun ω θ => X θ ω)` with `G x := Kbox.indicator (fun θ => twoF (x θ + sigMean θ₀ B θ))`
  (`rfl`/`funext`); `G` is measurable (`measurable_pi_lambda`; each coordinate is `indicator` of a constant set applied to a
  continuous function of `x θ`: `(measurable_pi_apply θ)`, `Measurable.indicator` is not needed — the indicator is in `θ`, so
  for fixed `θ` the coordinate is either `0` or `twoF (x θ + c)`: `by_cases θ ∈ Kbox` and `simp [Set.indicator]`).
  Then `Measure.map_map` and `op_miq_law hX hY`.
* `op_obs1_law_radial`: if `A = 0` both sides coincide (`√0 = 0`, `0 • e₀ = 0`). Otherwise put `r = √(∑ A²) > 0`,
  `a = r⁻¹ • A` (`∑ a² = 1`), `U = suMat a`; `A = U *ᵥ (r • e₀)` (`op_suMat_e0`). By `op_obs1_rot` the observation at `A` equals
  `Cr.obs1 Y θ₀ (r • e₀)` with `Y θ ω = Uᵀ *ᵥ X θ ω`, an M_IQ field (`op_miq_rot` with `Uᵀ`: `Uᵀᵀ * Uᵀ = U * Uᵀ = 1`
  by `op_suMat_orth'`, and `Uᵀ` commutes with `Rcov g`: transpose `op_suMat_comm a (star g)` using `(Rcov g)ᵀ = Rcov (star g)`,
  `fin_cases` check), and `op_obs1_law_path` with `(X, Y)` gives the law of `Cr.obs1 X θ₀ (r • e₀)`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal Matrix

namespace GwPaper.Op

theorem op_obs1_law_path {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {X : Cr.Θ → Ω → Cr.V4} {Y : Cr.Θ → Ω' → Cr.V4} (hX : Cr.IsMIQField P X)
    (hY : Cr.IsMIQField P' Y) (θ₀ : Cr.Θ) (B : V4) :
    P.map (Cr.obs1 X θ₀ B) = P'.map (Cr.obs1 Y θ₀ B) := by
  let G : (Cr.Θ → Cr.V4) → Cr.Obs := fun x =>
    Cr.Kbox.indicator (fun θ => Cr.twoF (x θ + Cr.sigMean θ₀ B θ))
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun θ => ?_
    by_cases hθ : θ ∈ Cr.Kbox
    · have : (fun x : Cr.Θ → Cr.V4 => G x θ) = fun x => Cr.twoF (x θ + Cr.sigMean θ₀ B θ) := by
        funext x; simp [G, Set.indicator_of_mem hθ]
      rw [this]
      unfold Cr.twoF
      refine Finset.measurable_sum _ fun i _ => ?_
      exact ((measurable_pi_apply i).comp ((measurable_pi_apply θ).add_const _)).pow_const 2
    · have : (fun x : Cr.Θ → Cr.V4 => G x θ) = fun _ => 0 := by
        funext x; simp [G, Set.indicator_of_notMem hθ]
      rw [this]; exact measurable_const
  have hmX : Measurable (fun ω θ => X θ ω) := measurable_pi_iff.2 hX.meas
  have hmY : Measurable (fun ω θ => Y θ ω) := measurable_pi_iff.2 hY.meas
  have e1 : Cr.obs1 X θ₀ B = G ∘ (fun ω θ => X θ ω) := rfl
  have e2 : Cr.obs1 Y θ₀ B = G ∘ (fun ω θ => Y θ ω) := rfl
  rw [e1, e2, ← Measure.map_map hG hmX, ← Measure.map_map hG hmY, op_miq_law hX hY]

/-- **U(2) invariance of the 2F field**: the law of the observation depends on the amplitude only through `|A|`. -/
theorem op_obs1_law_radial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) (θ₀ : Cr.Θ) (A : V4) :
    P.map (Cr.obs1 X θ₀ A) =
      P.map (Cr.obs1 X θ₀ (Real.sqrt (∑ i, A i ^ 2) • (Pi.single (0 : Fin 4) (1 : ℝ) : V4))) := by
  by_cases hA : ∑ i, A i ^ 2 = 0
  · have h0 : A = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (A i))).1 hA i (Finset.mem_univ i)
      simpa using this
    subst h0
    simp
  · have hpos : 0 < ∑ i, A i ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hA)
    set r := Real.sqrt (∑ i, A i ^ 2) with hr
    have hrpos : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = ∑ i, A i ^ 2 := Real.sq_sqrt hpos.le
    set a : V4 := r⁻¹ • A with ha
    have ha1 : ∑ i, a i ^ 2 = 1 := by
      have : ∀ i, a i ^ 2 = (r ^ 2)⁻¹ * A i ^ 2 := by
        intro i; simp [ha, mul_pow, inv_pow]
      simp_rw [this, ← Finset.mul_sum, ← hr2]
      field_simp
    have hAe : A = (suMat a).mulVec (r • (Pi.single (0 : Fin 4) (1 : ℝ) : V4)) := by
      rw [op_suMat_e0, ha, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
    have hU : (suMat a)ᵀᵀ * (suMat a)ᵀ = 1 := by
      rw [Matrix.transpose_transpose]; exact op_suMat_orth' ha1
    have hcomm : ∀ g : ℂ, (suMat a)ᵀ * Cr.Rcov g = Cr.Rcov g * (suMat a)ᵀ := by
      intro g
      ext i j
      have hs : ∀ i j, (suMat a)ᵀ i j = suMat a j i := fun i j => rfl
      fin_cases i <;> fin_cases j <;>
        simp [suMat, Cr.Rcov, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    have hY := op_miq_rot hX hU hcomm
    have h1 : Cr.obs1 X θ₀ A = Cr.obs1 (fun θ ω' => (suMat a)ᵀ.mulVec (X θ ω')) θ₀ (r • (Pi.single (0 : Fin 4) (1 : ℝ) : V4)) := by
      funext ω
      rw [hAe]
      exact op_obs1_rot X ha1 θ₀ _ ω
    rw [h1]
    exact op_obs1_law_path hY hX θ₀ _

end GwPaper.Op
