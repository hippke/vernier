-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaCMshift
import GwQ4.Gauss

/-!
# Ca: the |y|²-law of the isotropic amplitude mixture is ncx2_4(λ)

**Statement.** `∫⁻ y, h(|y|²) ℓ_λ(y) d eta4 = ∫⁻ h d ncx2(λ)` with
`ℓ_λ(y) = ∫ exp(√λ ⟨z/|z|, y⟩ - λ/2) d eta4(z)` (in `ℝ≥0∞` form).

**Plan.** Tonelli (`lintegral_lintegral_swap`; measurability: `unitDir` measurable, continuous integrand in `y`).
For fixed `z ≠ 0` let `A = √λ unitDir z`: `Σ_i A_i y_i = √λ Σ unitDir z i y i` and `twoF A = λ`
(`twoF (c • u) = c² twoF u`, `twoF (unitDir z) = 1` for `z ≠ 0`), so by `ca_eta4_shift` (backwards)
`∫⁻ h(|y|²) e^{⟨A,y⟩ - λ/2} = ∫⁻ h(|y + A|²) d eta4 = ∫⁻ h d ncx2(λ)` (`GwQ1.law_sumsq_eq_ncx2` +
`lintegral_map`). `eta4 {0} = 0` (product of atomless measures: `Measure.pi_pi` on a singleton, `gaussianReal`
has no atoms: `measure_singleton` via `NoAtoms`); integrate the constant over `z` (probability). About 120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma caim_twoF_smul (r : ℝ) (y : V4) : twoF (r • y) = r ^ 2 * twoF y := by
  unfold twoF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

private lemma caim_unitDir_meas : Measurable unitDir := by
  unfold unitDir twoF
  fun_prop

private lemma caim_twoF_unitDir {z : V4} (hz : z ≠ 0) : twoF (unitDir z) = 1 := by
  have hpos : 0 < twoF z := by
    unfold twoF
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hz (funext hcon)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => z i ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  unfold unitDir
  rw [caim_twoF_smul, inv_pow, Real.sq_sqrt hpos.le]
  exact inv_mul_cancel₀ hpos.ne'

private lemma caim_ae_ne_zero : ∀ᵐ z ∂eta4, z ≠ 0 := by
  have h0 : eta4 {0} = 0 := by
    have : ({0} : Set V4) = Set.univ.pi (fun _ : Fin 4 => ({0} : Set ℝ)) := by
      ext x; simp [funext_iff]
    rw [this]
    unfold eta4
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero) (Real.volume_singleton)
  rw [ae_iff]
  simpa using h0

private lemma caim_inner (lam : ℝ) (hlam : 0 ≤ lam) (h : ℝ → ℝ≥0∞) (hh : Measurable h) {z : V4}
    (hz : z ≠ 0) :
    ∫⁻ y, h (twoF y) * ENNReal.ofReal (Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2)) ∂eta4
      = ∫⁻ r, h r ∂(GwQ1.ncx2 lam.toNNReal) := by
  set A : V4 := Real.sqrt lam • unitDir z with hA
  have hAF : twoF A = lam := by
    rw [hA, caim_twoF_smul, caim_twoF_unitDir hz, Real.sq_sqrt hlam, mul_one]
  have hmeas : Measurable (fun y : V4 => h (twoF y)) := by
    refine hh.comp ?_
    unfold twoF
    fun_prop
  have key := ca_eta4_shift A (fun y => h (twoF y)) hmeas
  have e1 : ∀ y : V4, ENNReal.ofReal (Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2))
      = ENNReal.ofReal (Real.exp (∑ i, A i * y i - twoF A / 2)) := by
    intro y
    rw [hAF, hA]
    congr 3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_assoc]
  simp_rw [e1]
  rw [← key]
  have hf : Measurable (fun x : V4 => ∑ k, (x k + A k) ^ 2) := by fun_prop
  have e2 : ∀ y : V4, twoF (y + A) = ∑ k, (y k + A k) ^ 2 := fun y => rfl
  simp_rw [e2]
  rw [← lintegral_map hh hf]
  have := GwQ1.law_sumsq_eq_ncx2 A lam.toNNReal (by
    rw [Real.coe_toNNReal _ hlam]; exact hAF)
  unfold eta4
  rw [this]

theorem ca_iso_law (lam : ℝ) (hlam : 0 ≤ lam) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y, h (twoF y) * ∫⁻ z, ENNReal.ofReal (Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2)) ∂eta4
        ∂eta4 = ∫⁻ r, h r ∂(GwQ1.ncx2 lam.toNNReal) := by
  have := ca_eta4_prob
  have hF : Measurable (fun p : V4 × V4 =>
      ENNReal.ofReal (Real.exp (Real.sqrt lam * ∑ i, unitDir p.1 i * p.2 i - lam / 2))) := by
    have : Measurable (fun p : V4 × V4 => ∑ i, unitDir p.1 i * p.2 i) := by
      refine Finset.measurable_sum _ fun i _ => ?_
      exact ((measurable_pi_apply i).comp (caim_unitDir_meas.comp measurable_fst)).mul
        ((measurable_pi_apply i).comp measurable_snd)
    fun_prop
  have hmeas : Measurable (fun y : V4 => h (twoF y)) := by
    refine hh.comp ?_
    unfold twoF
    fun_prop
  have step1 : ∀ y : V4, h (twoF y) * ∫⁻ z, ENNReal.ofReal (Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2)) ∂eta4
      = ∫⁻ z, h (twoF y) * ENNReal.ofReal (Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2)) ∂eta4 := by
    intro y
    have hFy : Measurable (fun z : V4 =>
        ENNReal.ofReal (Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2))) :=
      by
        have : Measurable (fun z : V4 => ∑ i, unitDir z i * y i) :=
          Finset.measurable_sum _ fun i _ =>
            ((measurable_pi_apply i).comp caim_unitDir_meas).mul measurable_const
        fun_prop
    exact (lintegral_const_mul _ hFy).symm
  simp_rw [step1]
  rw [lintegral_lintegral_swap]
  · rw [lintegral_congr_ae (g := fun _ => ∫⁻ r, h r ∂(GwQ1.ncx2 lam.toNNReal))]
    · simp
    · filter_upwards [caim_ae_ne_zero] with z hz
      exact caim_inner lam hlam h hh hz
  · exact ((hmeas.comp measurable_fst).mul (hF.comp measurable_swap)).aemeasurable

end GwPaper.Cr
