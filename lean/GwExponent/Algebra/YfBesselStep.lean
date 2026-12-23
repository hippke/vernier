-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfDefs

/-!
# Part Yf, package `YfBesselStep`: one induction step of the tensor-power Bessel bound

Source: EXTENSION.md sect. D ("the k-th tensor power of a contraction is a contraction"), done as in Yt's `YtKerL2`
(Tonelli + Bessel in one variable, then the induction hypothesis in the others).

Setting. `ψ : Fin (k+1) → Fin n → ℝ → ℂ`, every `ψ i j` measurable; slot `0` is a Bessel family with bound one:
`∫⁻ ‖∑ⱼ cⱼ ψ 0 j s‖ₑ² ds ≤ ofReal (∑ⱼ ‖cⱼ‖²)` for all `c`; and the tensor family of the slots `1..k` satisfies the
k-fold bound (induction hypothesis `ih`). Then the (k+1)-fold bound holds.

Statement. `yf_bessel_step`.

Plan.
1. Coordinates: `e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0`,
   `hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0 : MeasurePreserving e volume volume`
   (`Mathlib/MeasureTheory/Constructions/Pi.lean`). `∫⁻ x, F x = ∫⁻ y, F (e.symm y)` by
   `hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding` (or `MeasurePreserving.lintegral_comp`), and
   `e.symm (a, x') = Fin.cons a x'` — copy the `simp_rw` list of `MeasureTheory.integral_fin_nat_prod_eq_prod`
   (`MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
   Fin.zero_succAbove, cast_eq, Fin.cons_zero`).
2. Tonelli: `Measure.volume_eq_prod`, `lintegral_prod_symm _ hmeas` : `∫⁻ z ∂(μ.prod ν) = ∫⁻ x', ∫⁻ a, f (a, x')`.
   Measurability: `Finset.measurable_sum`, `Finset.measurable_prod`, `(hψ i j).comp (measurable_pi_apply i)`,
   `.enorm.pow_const 2`, composed with `e.symm.measurable`; `.aemeasurable`.
3. Reindex the sum: `∑_{J : Fin (k+1) → Fin n} G J = ∑_{j₀} ∑_{J'} G (Fin.cons j₀ J')`
   (`(Fin.consEquiv fun _ => Fin n).sum_comp`, `Fintype.sum_prod_type`); `Fin.prod_univ_succ`, `Fin.cons_zero`,
   `Fin.cons_succ`: the integrand is `‖∑_{j₀} c_{j₀}(x') ψ 0 j₀ a‖ₑ²` with
   `c_{j₀}(x') = ∑_{J'} A (Fin.cons j₀ J') ∏ᵢ ψ i.succ (J' i) (x' i)` (`Finset.mul_sum`, `Finset.sum_mul`, `mul_comm`,
   `mul_left_comm`).
4. Inner integral: `h0 (c x')` gives `≤ ofReal (∑_{j₀} ‖c_{j₀}(x')‖²)`; `lintegral_mono`;
   `ENNReal.ofReal_sum_of_nonneg`, `lintegral_finset_sum` (measurable summands), `ofReal (‖z‖²) = ‖z‖ₑ²`
   (`ofReal_norm_eq_enorm`, `ENNReal.ofReal_pow (norm_nonneg _)`).
5. Each summand: `ih (fun J' => A (Fin.cons j₀ J'))`; `Finset.sum_le_sum`; `← ENNReal.ofReal_sum_of_nonneg`;
   reindex back as in 3.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Tonelli in the first coordinate: split off the variable `x 0` of a function on `Fin (k+1) → ℝ`. -/
private theorem yf_lintegral_cons {k : ℕ} (F : (Fin (k+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ x' : Fin k → ℝ, ∫⁻ a : ℝ, F (Fin.cons a x') := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have h1 : ∫⁻ x, F x = ∫⁻ z : ℝ × (Fin k → ℝ), F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm z) := by
    rw [← (hmp.symm).lintegral_comp hF]
  rw [h1, Measure.volume_eq_prod, lintegral_prod_symm]
  · refine lintegral_congr fun x' => lintegral_congr fun a => ?_
    congr 1
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  · exact (hF.comp (MeasurableEquiv.measurable _)).aemeasurable


theorem yf_bessel_step {k n : ℕ} (ψ : Fin (k + 1) → Fin n → ℝ → ℂ) (hψ : ∀ i j, Measurable (ψ i j))
    (h0 : ∀ c : Fin n → ℂ, ∫⁻ s : ℝ, ‖∑ j, c j * ψ 0 j s‖ₑ ^ 2 ≤ ENNReal.ofReal (∑ j, ‖c j‖ ^ 2))
    (ih : ∀ A' : (Fin k → Fin n) → ℂ,
      ∫⁻ x : Fin k → ℝ, ‖∑ J : Fin k → Fin n, A' J * ∏ i, ψ i.succ (J i) (x i)‖ₑ ^ 2 ≤
        ENNReal.ofReal (∑ J, ‖A' J‖ ^ 2))
    (A : (Fin (k + 1) → Fin n) → ℂ) :
    ∫⁻ x : Fin (k + 1) → ℝ, ‖∑ J : Fin (k + 1) → Fin n, A J * ∏ i, ψ i (J i) (x i)‖ₑ ^ 2 ≤
      ENNReal.ofReal (∑ J, ‖A J‖ ^ 2) := by
  have hsplit : ∀ {M : Type} [AddCommMonoid M] (G : (Fin (k+1) → Fin n) → M),
      ∑ J, G J = ∑ j₀ : Fin n, ∑ J' : Fin k → Fin n, G (Fin.cons j₀ J') := by
    intro M _ G
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ (fun _ => rfl)).symm
  set c : Fin n → (Fin k → ℝ) → ℂ := fun j₀ x' =>
    ∑ J' : Fin k → Fin n, A (Fin.cons j₀ J') * ∏ i, ψ i.succ (J' i) (x' i) with hc
  have hcmeas : ∀ j₀, Measurable (c j₀) := by
    intro j₀
    refine Finset.measurable_sum _ fun J' _ => measurable_const.mul ?_
    exact Finset.measurable_prod _ fun i _ => (hψ _ _).comp (measurable_pi_apply i)
  have hid : ∀ (a : ℝ) (x' : Fin k → ℝ),
      ∑ J : Fin (k + 1) → Fin n, A J * ∏ i, ψ i (J i) ((Fin.cons a x' : Fin (k+1) → ℝ) i) =
        ∑ j₀, c j₀ x' * ψ 0 j₀ a := by
    intro a x'
    rw [hsplit]
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    simp only [hc, Finset.sum_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine Finset.sum_congr rfl fun J' _ => ?_
    ring
  have hmeas : Measurable fun x : Fin (k + 1) → ℝ =>
      ‖∑ J : Fin (k + 1) → Fin n, A J * ∏ i, ψ i (J i) (x i)‖ₑ ^ 2 := by
    refine Measurable.pow_const (Measurable.eNorm ?_) 2
    refine Finset.measurable_sum _ fun J _ => measurable_const.mul ?_
    exact Finset.measurable_prod _ fun i _ => (hψ _ _).comp (measurable_pi_apply i)
  rw [yf_lintegral_cons _ hmeas]
  simp_rw [hid]
  calc ∫⁻ x' : Fin k → ℝ, ∫⁻ a : ℝ, ‖∑ j₀, c j₀ x' * ψ 0 j₀ a‖ₑ ^ 2
      ≤ ∫⁻ x' : Fin k → ℝ, ENNReal.ofReal (∑ j₀, ‖c j₀ x'‖ ^ 2) :=
        lintegral_mono fun x' => h0 (fun j₀ => c j₀ x')
    _ = ∫⁻ x' : Fin k → ℝ, ∑ j₀, ‖c j₀ x'‖ₑ ^ 2 := by
        refine lintegral_congr fun x' => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ∑ j₀, ∫⁻ x' : Fin k → ℝ, ‖c j₀ x'‖ₑ ^ 2 := by
        rw [lintegral_finsetSum]
        intro j₀ _
        exact (Measurable.pow_const (Measurable.eNorm (hcmeas j₀)) 2)
    _ ≤ ∑ j₀ : Fin n, ENNReal.ofReal (∑ J' : Fin k → Fin n, ‖A (Fin.cons j₀ J')‖ ^ 2) :=
        Finset.sum_le_sum fun j₀ _ => ih (fun J' => A (Fin.cons j₀ J'))
    _ = ENNReal.ofReal (∑ J, ‖A J‖ ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
        congr 1
        exact (hsplit fun J => ‖A J‖ ^ 2).symm

end GwExponent.Algebra
