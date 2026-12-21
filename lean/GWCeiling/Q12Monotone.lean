-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.Q11Sequential

/-!
# Q12: the certified Theorem P hypothesis is monotone in the depth (Gaussian garbling)

Q11's `theoremP_expected_cost` takes, at every checkpoint `j` and inclination `c`, the
"certified" hypothesis `hB`: either `1 ≤ B j c`, or an approximation clause for a cap function
`h ≤ Lmix ρ` (`ρ = (π c).map (A j)` the amplitude prior at the checkpoint) together with the
Theorem P bound `(1 - H0) + (α + q) H0 + varCoeff (α + q) √(cF E) ≤ B j c`.
The bound itself does not involve the prior; only the cap `h ≤ Lmix ρ` does.

Here: if the clause holds for a prior `ρ`, it holds with the SAME `H0`, `E` for every
weaker prior `ρ.map (s • ·)`, `s² ≤ 1` (`approx_garble`). The witness is the Mehler
(Ornstein–Uhlenbeck) transform `h_s(z) = E h(s z + r W)`, `r = √(1 - s²)`, `W ~ N(0, I_d)`:

* `integral_rot`: `(Z, W) ↦ s Z + r W` preserves `N(0, I_d)` (characteristic functions),
 hence `E h_s = E h` (`integral_mehler`);
* `energy_mehler`: `∇h_s(z) = s E ∇h(s z + r W)`, so by Jensen and the rotation
 `E|∇h_s|² ≤ s² E|∇h|² ≤ E|∇h|²`; `reg_mehler`: `h_s` is again C¹, bounded, with bounded
 gradient (differentiation under the integral sign);
* `cap_mehler`: `E Lmix ρ (s z + r W) = Lmix (ρ.map (s • ·)) z` (Gaussian MGF:
 `E exp(⟨m, s z + r W⟩ - |m|²/2) = exp(⟨s m, z⟩ - |s m|²/2)`), so `h ≤ Lmix ρ` gives
 `h_s ≤ Lmix (ρ.map (s • ·))`.

Consequences:
* `theoremP_expected_cost_garbled`: Q11's theorem with the certificate stated for reference
 priors `ρ j c` and the actual priors `(π c).map (A j) = (ρ j c).map (s j c • ·)`, `s² ≤ 1`.
* Depth model: `depthPrior ν D c = (ν c).map (D⁻¹ • ·)` (amplitude ∝ 1/D, i.e. `λ ∝ 1/D²`),
 checkpoint maps `A j` linear. `cert_mono_depth`: the certificate hypothesis at depth `D` implies
 the same hypothesis (same `B`, same `H0`, `E`) at every depth `D' ≥ D`.
* `power_lt_of_cert_deeper`: if the certificate holds at `(C, D)` (i.e. `hB`, `hcert` at depth
 `D` and `C < ∑_j (m_j - m_{j-1}) q_j`), then for every `D' ≥ D` every algorithm (adaptive
 positions, adaptive stopping, adaptive decision) of size `≤ α` with `E₀[reads] ≤ C` has
 population power `< β` at depth `D'` (and the same for every `C' ≤ C`, trivially).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Complex
open scoped BigOperators ENNReal Topology

namespace GWCeiling.Q12

open GWCeiling.Q10 GWCeiling.Q11

section Mehler

variable {d : ℕ}

/-! ## The Gaussian rotation -/

lemma cf_std' (t : Fin d → ℝ) :
    ∫ x, cexp (((∑ i, x i * t i : ℝ) : ℂ) * I) ∂(μn d) =
      cexp (-(((∑ i, t i ^ 2 : ℝ) : ℂ) / 2)) := by
  have hq : (∑ i, ∑ j, t i * (if i = j then (1 : ℝ) else 0) * t j) = ∑ i, t i ^ 2 := by
    simp [mul_ite, ite_mul, sq]
  rw [cf_std, hq]

lemma measurable_rot (s r : ℝ) :
    Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => s • p.1 + r • p.2 :=
  ((continuous_const_smul s).comp continuous_fst |>.add
    ((continuous_const_smul r).comp continuous_snd)).measurable

/-- `(Z, W) ↦ s Z + r W` maps `N(0, I_d) ⊗ N(0, I_d)` to `N(0, I_d)` when `s² + r² = 1`. -/
theorem gauss_rot {s r : ℝ} (hsr : s ^ 2 + r ^ 2 = 1) :
    ((μn d).prod (μn d)).map (fun p => s • p.1 + r • p.2) = μn d := by
  apply ext_cf
  intro t
  rw [integral_map (measurable_rot s r).aemeasurable (cont_cexp_lin t).aestronglyMeasurable]
  have e : ∀ p : (Fin d → ℝ) × (Fin d → ℝ),
      cexp (((∑ i, (s • p.1 + r • p.2) i * t i : ℝ) : ℂ) * I) =
        cexp (((∑ i, p.1 i * (s * t i) : ℝ) : ℂ) * I) *
          cexp (((∑ i, p.2 i * (r * t i) : ℝ) : ℂ) * I) := by
    intro p
    have : (∑ i, (s • p.1 + r • p.2) i * t i) =
        ∑ i, (p.1 i * (s * t i) + p.2 i * (r * t i)) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, Finset.sum_add_distrib, Complex.ofReal_add, add_mul, Complex.exp_add]
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  refine (integral_prod_mul (fun z : Fin d → ℝ => cexp (((∑ i, z i * (s * t i) : ℝ) : ℂ) * I))
    (fun w : Fin d → ℝ => cexp (((∑ i, w i * (r * t i) : ℝ) : ℂ) * I))).trans ?_
  rw [cf_std', cf_std', cf_std', ← Complex.exp_add]
  congr 1
  have hreal : (∑ i, (s * t i) ^ 2) + (∑ i, (r * t i) ^ 2) = ∑ i, t i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (t i ^ 2) * hsr
  rw [← hreal]
  push_cast
  ring

/-- `∫∫ f(s z + r w) dγ(w) dγ(z) = ∫ f dγ` for bounded measurable `f`, `s² + r² = 1`. -/
theorem integral_rot {s r : ℝ} (hsr : s ^ 2 + r ^ 2 = 1) {f : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∫ z, ∫ w, f (s • z + r • w) ∂(μn d) ∂(μn d) = ∫ x, f x ∂(μn d) := by
  have hint : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => f (s • p.1 + r • p.2))
      ((μn d).prod (μn d)) :=
    Integrable.of_bound (C := B) (hf.comp (measurable_rot s r)).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hB _)
  refine (integral_prod _ hint).symm.trans ?_
  have h := integral_map (μ := (μn d).prod (μn d)) (measurable_rot s r).aemeasurable
    hf.aestronglyMeasurable
  rw [gauss_rot hsr] at h
  exact h.symm

/-! ## The Mehler transform -/

/-- Mehler (Ornstein–Uhlenbeck) transform `z ↦ E h(s z + r W)`, `W ~ N(0, I_d)`. -/
def mehler (s r : ℝ) (h : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : ℝ :=
  ∫ w, h (s • z + r • w) ∂(μn d)

lemma cont_aff_w (s r : ℝ) (z : Fin d → ℝ) : Continuous fun w : Fin d → ℝ => s • z + r • w := by
  fun_prop

lemma cont_aff_z (s r : ℝ) (w : Fin d → ℝ) : Continuous fun z : Fin d → ℝ => s • z + r • w := by
  fun_prop

lemma abs_integral_le_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
  simpa [Real.norm_eq_abs] using this

lemma sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ :=
  ConvexOn.map_integral_le (μ := μ) (s := Set.univ) (g := fun x : ℝ => x ^ 2) (f := f)
    (even_two.convexOn_pow) (continuous_pow 2).continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hf hf2

variable {h : (Fin d → ℝ) → ℝ} {Bh Bd : ℝ}

lemma norm_fderiv_le (hR : Reg h Bh Bd) (y : Fin d → ℝ) :
    ‖fderiv ℝ h y‖ ≤ ∑ _i : Fin d, Bd := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (hR.gbdd y i)) fun v => ?_
  rw [clm_eq_sum (fderiv ℝ h y) v, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm (|v i|)]
  have hv : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
  exact mul_le_mul (hR.gbdd y i) hv (abs_nonneg _)
    ((abs_nonneg _).trans (hR.gbdd y i))

lemma hasFDerivAt_shift (hR : Reg h Bh Bd) (s r : ℝ) (w z : Fin d → ℝ) :
    HasFDerivAt (fun z => h (s • z + r • w)) (s • fderiv ℝ h (s • z + r • w)) z := by
  have hd : DifferentiableAt ℝ h (s • z + r • w) := (hR.smooth.differentiable one_ne_zero) _
  have hL : HasFDerivAt (fun z : Fin d → ℝ => s • z + r • w)
      (s • ContinuousLinearMap.id ℝ (Fin d → ℝ)) z :=
    ((hasFDerivAt_id z).const_smul s).add_const (r • w)
  have := hd.hasFDerivAt.comp z hL
  rw [show s • fderiv ℝ h (s • z + r • w) =
      (fderiv ℝ h (s • z + r • w)).comp (s • ContinuousLinearMap.id ℝ (Fin d → ℝ)) from
    ContinuousLinearMap.ext fun v => by simp]
  exact this

lemma fd_bound (hR : Reg h Bh Bd) (s : ℝ) (y : Fin d → ℝ) :
    ‖s • fderiv ℝ h y‖ ≤ |s| * ∑ _i : Fin d, Bd := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_le hR y) (abs_nonneg s)

lemma integrable_fd (hR : Reg h Bh Bd) (s r : ℝ) (z : Fin d → ℝ) :
    Integrable (fun w => s • fderiv ℝ h (s • z + r • w)) (μn d) :=
  Integrable.of_bound (C := |s| * ∑ _i : Fin d, Bd)
    (((hR.smooth.continuous_fderiv one_ne_zero).comp (cont_aff_w s r z)).const_smul s).aestronglyMeasurable
    (ae_of_all _ fun w => fd_bound hR s _)

lemma hasFDerivAt_mehler (hR : Reg h Bh Bd) (s r : ℝ) (z₀ : Fin d → ℝ) :
    HasFDerivAt (mehler s r h) (∫ w, s • fderiv ℝ h (s • z₀ + r • w) ∂(μn d)) z₀ := by
  have hfd : Continuous (fderiv ℝ h) := hR.smooth.continuous_fderiv one_ne_zero
  show HasFDerivAt (fun z => ∫ w, h (s • z + r • w) ∂(μn d)) _ z₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z w => h (s • z + r • w))
    (F' := fun z w => s • fderiv ℝ h (s • z + r • w)) (bound := fun _ => |s| * ∑ _i : Fin d, Bd)
    (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun z =>
      (hR.cont.comp (cont_aff_w s r z)).aestronglyMeasurable
  · exact Integrable.of_bound (C := Bh) (hR.cont.comp (cont_aff_w s r z₀)).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hR.bdd _)
  · exact ((hfd.comp (cont_aff_w s r z₀)).const_smul s).aestronglyMeasurable
  · exact ae_of_all _ fun w z _ => fd_bound hR s _
  · exact ae_of_all _ fun w z _ => hasFDerivAt_shift hR s r w z

lemma contDiff_mehler (hR : Reg h Bh Bd) (s r : ℝ) : ContDiff ℝ 1 (mehler s r h) := by
  have hfd : Continuous (fderiv ℝ h) := hR.smooth.continuous_fderiv one_ne_zero
  refine contDiff_one_iff_fderiv.2 ⟨fun z => (hasFDerivAt_mehler hR s r z).differentiableAt, ?_⟩
  rw [show fderiv ℝ (mehler s r h) = fun z => ∫ w, s • fderiv ℝ h (s • z + r • w) ∂(μn d) from
    funext fun z => (hasFDerivAt_mehler hR s r z).fderiv]
  refine continuous_of_dominated (bound := fun _ => |s| * ∑ _i : Fin d, Bd)
    (fun z => ((hfd.comp (cont_aff_w s r z)).const_smul s).aestronglyMeasurable)
    (fun z => ae_of_all _ fun w => fd_bound hR s _) (integrable_const _)
    (ae_of_all _ fun w => (hfd.comp (cont_aff_z s r w)).const_smul s)

lemma grad_mehler (hR : Reg h Bh Bd) (s r : ℝ) (z : Fin d → ℝ) (i : Fin d) :
    grad (mehler s r h) z i = s * ∫ w, grad h (s • z + r • w) i ∂(μn d) := by
  unfold grad
  rw [(hasFDerivAt_mehler hR s r z).fderiv,
    ContinuousLinearMap.integral_apply (integrable_fd hR s r z)]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul]

theorem reg_mehler (hR : Reg h Bh Bd) (s r : ℝ) : Reg (mehler s r h) Bh (|s| * Bd) where
  smooth := contDiff_mehler hR s r
  bdd z := by unfold mehler; exact abs_integral_le_prob fun w => hR.bdd _
  gbdd z i := by
    rw [grad_mehler hR, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_prob fun w => hR.gbdd _ i) (abs_nonneg s)

theorem integral_mehler (hR : Reg h Bh Bd) {s r : ℝ} (hsr : s ^ 2 + r ^ 2 = 1) :
    ∫ z, mehler s r h z ∂(μn d) = ∫ z, h z ∂(μn d) :=
  integral_rot hsr hR.cont.measurable hR.bdd

lemma sq_grad_bound (hR : Reg h Bh Bd) (i : Fin d) (y : Fin d → ℝ) : |grad h y i ^ 2| ≤ Bd ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (abs_le.1 (hR.gbdd y i)).1 (abs_le.1 (hR.gbdd y i)).2

lemma energy_pt (hR : Reg h Bh Bd) {s r : ℝ} (hs2 : s ^ 2 ≤ 1) (z : Fin d → ℝ) (i : Fin d) :
    grad (mehler s r h) z i ^ 2 ≤ ∫ w, grad h (s • z + r • w) i ^ 2 ∂(μn d) := by
  rw [grad_mehler hR, mul_pow]
  have hint1 : Integrable (fun w => grad h (s • z + r • w) i) (μn d) :=
    Integrable.of_bound (C := Bd) ((hR.grad_cont i).comp (cont_aff_w s r z)).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hR.gbdd _ i)
  have hint2 : Integrable (fun w => grad h (s • z + r • w) i ^ 2) (μn d) :=
    Integrable.of_bound (C := Bd ^ 2)
      (((hR.grad_cont i).comp (cont_aff_w s r z)).pow 2).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact sq_grad_bound hR i _)
  have hJ := sq_integral_le hint1 hint2
  have hsq := sq_nonneg (∫ w, grad h (s • z + r • w) i ∂(μn d))
  nlinarith

lemma energy_int (hR : Reg h Bh Bd) (s r : ℝ) (i : Fin d) :
    Integrable (fun z => ∫ w, grad h (s • z + r • w) i ^ 2 ∂(μn d)) (μn d) := by
  have hI : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => grad h (s • p.1 + r • p.2) i ^ 2)
      ((μn d).prod (μn d)) :=
    Integrable.of_bound (C := Bd ^ 2)
      (((hR.grad_cont i).pow 2).measurable.comp (measurable_rot s r)).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact sq_grad_bound hR i _)
  exact hI.integral_prod_left

lemma energy_intg (hR : Reg h Bh Bd) (i : Fin d) :
    Integrable (fun y => grad h y i ^ 2) (μn d) :=
  Integrable.of_bound (C := Bd ^ 2) ((hR.grad_cont i).pow 2).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact sq_grad_bound hR i _)

lemma energy_rot (hR : Reg h Bh Bd) {s r : ℝ} (hsr : s ^ 2 + r ^ 2 = 1) (i : Fin d) :
    ∫ z, ∫ w, grad h (s • z + r • w) i ^ 2 ∂(μn d) ∂(μn d) = ∫ y, grad h y i ^ 2 ∂(μn d) :=
  integral_rot (f := fun y => grad h y i ^ 2) hsr ((hR.grad_cont i).pow 2).measurable
    (sq_grad_bound hR i)

theorem energy_mehler (hR : Reg h Bh Bd) {s r : ℝ} (hsr : s ^ 2 + r ^ 2 = 1) :
    ∫ z, ∑ i, grad (mehler s r h) z i ^ 2 ∂(μn d) ≤ ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d) := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  have h1 : ∫ z, ∑ i, grad (mehler s r h) z i ^ 2 ∂(μn d) ≤
      ∫ z, ∑ i, ∫ w, grad h (s • z + r • w) i ^ 2 ∂(μn d) ∂(μn d) := by
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · exact ae_of_all _ fun z => Finset.sum_nonneg fun i _ => sq_nonneg (grad (mehler s r h) z i)
    · exact integrable_finsetSum (f := fun i z => ∫ w, grad h (s • z + r • w) i ^ 2 ∂(μn d)) _
        fun i _ => energy_int hR s r i
    · exact ae_of_all _ fun z => Finset.sum_le_sum fun i _ => energy_pt hR hs2 z i
  have h2 : ∫ z, ∑ i, ∫ w, grad h (s • z + r • w) i ^ 2 ∂(μn d) ∂(μn d) =
      ∑ i, ∫ z, ∫ w, grad h (s • z + r • w) i ^ 2 ∂(μn d) ∂(μn d) :=
    integral_finsetSum (f := fun i z => ∫ w, grad h (s • z + r • w) i ^ 2 ∂(μn d)) _
      fun i _ => energy_int hR s r i
  have h3 : ∑ i, ∫ z, ∫ w, grad h (s • z + r • w) i ^ 2 ∂(μn d) ∂(μn d) =
      ∑ i, ∫ y, grad h y i ^ 2 ∂(μn d) :=
    Finset.sum_congr rfl fun i _ => energy_rot hR hsr i
  have h4 : ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d) = ∑ i, ∫ y, grad h y i ^ 2 ∂(μn d) :=
    integral_finsetSum (f := fun i y => grad h y i ^ 2) _ fun i _ => energy_intg hR i
  rw [h4, ← h3, ← h2]
  exact h1

/-! ## The cap: `E Lmix ρ (s z + r W) = Lmix (ρ.map (s • ·)) z` -/

lemma gauss_mgf (t : ℝ) : ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  calc ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) = mgf id (gaussianReal 0 1) t := rfl
    _ = Real.exp (t ^ 2 / 2) := by rw [mgf_id_gaussianReal]; simp

lemma lik_factor (m z w : Fin d → ℝ) (s r : ℝ) :
    GwQ7.oracleLik m (s • z + r • w) =
      ∏ i, (Real.exp (m i * (s * z i) - m i ^ 2 / 2) * Real.exp (m i * r * w i)) := by
  unfold GwQ7.oracleLik
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  congr 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma integrable_lik_shift (m z : Fin d → ℝ) (s r : ℝ) :
    Integrable (fun w => GwQ7.oracleLik m (s • z + r • w)) (μn d) := by
  have := Integrable.fintype_prod (μ := fun _ : Fin d => gaussianReal 0 1)
    (f := fun i (x : ℝ) => Real.exp (m i * (s * z i) - m i ^ 2 / 2) * Real.exp (m i * r * x))
    (fun i => (integrable_exp_mul_gaussianReal (m i * r)).const_mul _)
  exact this.congr (ae_of_all _ fun w => (lik_factor m z w s r).symm)

lemma integral_lik_shift {s r : ℝ} (hsr : s ^ 2 + r ^ 2 = 1) (m z : Fin d → ℝ) :
    ∫ w, GwQ7.oracleLik m (s • z + r • w) ∂(μn d) = GwQ7.oracleLik (s • m) z := by
  calc ∫ w, GwQ7.oracleLik m (s • z + r • w) ∂(μn d)
      = ∫ w, ∏ i, (Real.exp (m i * (s * z i) - m i ^ 2 / 2) * Real.exp (m i * r * w i))
          ∂(μn d) := integral_congr_ae (ae_of_all _ fun w => lik_factor m z w s r)
    _ = ∏ i, ∫ x, Real.exp (m i * (s * z i) - m i ^ 2 / 2) * Real.exp (m i * r * x)
          ∂(gaussianReal 0 1) :=
        integral_fintype_prod_eq_prod
          (fun i (x : ℝ) => Real.exp (m i * (s * z i) - m i ^ 2 / 2) * Real.exp (m i * r * x))
    _ = ∏ i, (Real.exp (m i * (s * z i) - m i ^ 2 / 2) * Real.exp ((m i * r) ^ 2 / 2)) :=
        Finset.prod_congr rfl fun i _ => by rw [integral_const_mul, gauss_mgf]
    _ = GwQ7.oracleLik (s • m) z := by
        unfold GwQ7.oracleLik
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.exp_add]
        congr 1
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination (m i ^ 2 / 2) * hsr

lemma integrable_prod_lik_shift (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ]
    {s r : ℝ} (hsr : s ^ 2 + r ^ 2 = 1) (z : Fin d → ℝ) :
    Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => GwQ7.oracleLik p.2 (s • z + r • p.1))
      ((μn d).prod ρ) := by
  have hmeas : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      GwQ7.oracleLik p.2 (s • z + r • p.1) :=
    measurable_oracleLik_comp measurable_snd
      (((continuous_const_smul r).measurable.comp measurable_fst).const_add (s • z))
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2
    ⟨ae_of_all _ fun m => integrable_lik_shift m z s r, ?_⟩
  have heq : (fun m => ∫ w, ‖GwQ7.oracleLik m (s • z + r • w)‖ ∂(μn d)) =
      fun m => GwQ7.oracleLik (s • m) z := by
    funext m
    have hn : ∀ m' y : Fin d → ℝ, ‖GwQ7.oracleLik m' y‖ = GwQ7.oracleLik m' y :=
      fun m' y => Real.norm_of_nonneg (oracleLik_nonneg _ _)
    simp_rw [hn]
    exact integral_lik_shift hsr m z
  show Integrable (fun m => ∫ w, ‖GwQ7.oracleLik m (s • z + r • w)‖ ∂(μn d)) ρ
  rw [heq]
  refine Integrable.of_bound (C := Real.exp (∑ i, z i ^ 2 / 2))
    (measurable_oracleLik_comp (continuous_const_smul s).measurable
      measurable_const).aestronglyMeasurable (ae_of_all _ fun m => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (oracleLik_nonneg _ _)]
  exact oracleLik_le _ _

theorem cap_mehler (hR : Reg h Bh Bd) (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ]
    (hcap : ∀ y, h y ≤ Lmix ρ y) {s r : ℝ} (hsr : s ^ 2 + r ^ 2 = 1) (z : Fin d → ℝ) :
    mehler s r h z ≤ Lmix (ρ.map (fun m => s • m)) z := by
  have hprod := integrable_prod_lik_shift ρ hsr z
  have hL : Integrable (fun w => Lmix ρ (s • z + r • w)) (μn d) := hprod.integral_prod_left
  have hh : Integrable (fun w => h (s • z + r • w)) (μn d) :=
    Integrable.of_bound (C := Bh) (hR.cont.comp (cont_aff_w s r z)).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hR.bdd _)
  calc mehler s r h z ≤ ∫ w, Lmix ρ (s • z + r • w) ∂(μn d) :=
        integral_mono hh hL fun w => hcap _
    _ = ∫ m, ∫ w, GwQ7.oracleLik m (s • z + r • w) ∂(μn d) ∂ρ :=
        integral_integral_swap (f := fun w m => GwQ7.oracleLik m (s • z + r • w)) hprod
    _ = ∫ m, GwQ7.oracleLik (s • m) z ∂ρ :=
        integral_congr_ae (ae_of_all _ fun m => integral_lik_shift hsr m z)
    _ = Lmix (ρ.map (fun m => s • m)) z :=
        (integral_map (continuous_const_smul s).measurable.aemeasurable
          (measurable_oracleLik_comp measurable_id measurable_const).aestronglyMeasurable).symm

/-! ## Transfer of the approximation clause -/

/-- **Garbling of the certified clause.** If the approximation clause of Theorem P holds for
the amplitude prior `ρ` with constants `H0`, `E`, it holds with the same constants for every
weaker prior `ρ.map (s • ·)`, `s² ≤ 1`. Witness: the Mehler transform of each `h'`. -/
theorem approx_garble (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ] {s : ℝ}
    (hs : s ^ 2 ≤ 1) {H0 E : ℝ}
    (hA : ∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
      (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ρ y) ∧
      H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) :
    ∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
      (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix (ρ.map (fun m => s • m)) y) ∧
      H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E := by
  intro δ hδ
  obtain ⟨h, Bh, Bd, hR, h0, hcap, hH, hE⟩ := hA δ hδ
  have hsr : s ^ 2 + Real.sqrt (1 - s ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith)]; ring
  refine ⟨mehler s (Real.sqrt (1 - s ^ 2)) h, Bh, |s| * Bd, reg_mehler hR s _,
    fun x => integral_nonneg fun w => h0 _, fun y => cap_mehler hR ρ hcap hsr y, ?_, ?_⟩
  · rw [integral_mehler hR hsr]; exact hH
  · exact (energy_mehler hR hsr).trans hE

end Mehler

/-! ## Expected cost with a garbled certificate; the depth model -/

section Main

variable {T : Type*} [Fintype T] [DecidableEq T] {N : ℕ}
variable {Θ : Type*} [Fintype Θ] [MeasurableSpace T] [DiscreteMeasurableSpace T] {d : ℕ}

/-- **Theorem P, expected cost, garbled certificate.** As Q11's `theoremP_expected_cost`, but the
certificate (`hB`) is stated for reference priors `ρ j c`, and the actual checkpoint priors are
weaker: `(π c).map (A j) = (ρ j c).map (s j c • ·)` with `s j c ² ≤ 1`. -/
theorem theoremP_expected_cost_garbled (dd : GwQ7.Design T N)
    (τ : (Fin N → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ N) (hτ : StopAdapted τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) (hφa : DecAdapted τ φ)
    {α β : ℝ} (hα : 0 ≤ α)
    (hlevel : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u : Θ → T → Fin d → ℝ) (π : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (π c)]
    (hpow : ENNReal.ofReal β ≤
      ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (mixPower dd wt u (π c) φ))
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (hle : sched (Fin.last K) ≤ N)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j))
    (hsig : ∀ j θ m, GwQ7.signal (u θ) m = GwQ7.signal (W j θ) (A j m))
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < sched j.succ),
      W j θ (dd.pos k z) i * W j θ (dd.pos k z) i' = if i = i' then 1 else 0)
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    (q : Fin K → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, α + q j ≤ 1)
    (B : Fin K → ℝ → ℝ) (hBint : ∀ j, IntegrableOn (B j) (Set.Icc (0 : ℝ) 1))
    (ρ : Fin K → ℝ → Measure (Fin d → ℝ)) (hρ : ∀ j c, IsProbabilityMeasure (ρ j c))
    (sc : Fin K → ℝ → ℝ) (hsc : ∀ j c, sc j c ^ 2 ≤ 1)
    (hscale : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1,
      (π c).map (A j) = (ρ j c).map (fun m => sc j c • m))
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix (ρ j c) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Icc (0 : ℝ) 1, B j c < β) :
    ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j ≤
      ∫ x, (τ (dd.tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) := by
  refine theoremP_expected_cost dd τ hτm hτN hτ hφ hφa hα hlevel wt hw hw1 u π hpow sched
    hsched0 hmono hle W A hA hsig hM1 cF hcF hF q hq hq1 B hBint (fun j c hc => ?_) hcert
  rcases hB j c hc with h1 | ⟨H0, E, hAc, hb⟩
  · exact Or.inl h1
  · have := hρ j c
    refine Or.inr ⟨H0, E, ?_, hb⟩
    rw [hscale j c hc]
    exact approx_garble (ρ j c) (hsc j c) hAc

/-- Amplitude prior at depth `D`: the depth-1 prior `ν c` scaled by `1/D` (amplitude ∝ 1/D,
`λ = |m|² ∝ 1/D²`). -/
def depthPrior (ν : ℝ → Measure (Fin d → ℝ)) (D c : ℝ) : Measure (Fin d → ℝ) :=
  (ν c).map (fun m => D⁻¹ • m)

instance depthPrior_prob (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    (D c : ℝ) : IsProbabilityMeasure (depthPrior ν D c) := by
  unfold depthPrior; infer_instance

/-- With a linear checkpoint map `A`, the checkpoint prior at depth `D' ≥ D` is the checkpoint
prior at depth `D` scaled by `D/D'`. -/
lemma depthPrior_map (ν : ℝ → Measure (Fin d → ℝ)) {A : (Fin d → ℝ) → (Fin d → ℝ)}
    (hA : Measurable A) (hAlin : ∀ (a : ℝ) m, A (a • m) = a • A m) {D D' : ℝ}
    (hD : 0 < D) (c : ℝ) :
    (depthPrior ν D' c).map A = ((depthPrior ν D c).map A).map (fun m => (D / D') • m) := by
  have hm : ∀ a : ℝ, Measurable fun m : Fin d → ℝ => a • m :=
    fun a => (continuous_const_smul a).measurable
  unfold depthPrior
  rw [Measure.map_map hA (hm _), Measure.map_map hA (hm _),
    Measure.map_map (hm _) (hA.comp (hm _))]
  congr 1
  funext m
  simp only [Function.comp_apply, hAlin, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_comm D, mul_assoc, mul_inv_cancel₀ hD.ne', mul_one]

/-- **Item 1: the certificate is monotone in the depth.** If the certified hypothesis `hB`
holds at depth `D` (priors `(depthPrior ν D c).map (A j)`), it holds with the same `B` at every
depth `D' ≥ D`. -/
theorem cert_mono_depth (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    {K : ℕ} (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ)) (hA : ∀ j, Measurable (A j))
    (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    {α : ℝ} (q : Fin K → ℝ) (cF : Fin K → ℝ) (B : Fin K → ℝ → ℝ)
    {D D' : ℝ} (hD : 0 < D) (hDD : D ≤ D')
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c) :
    ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D' c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c := by
  intro j c hc
  have hD' : 0 < D' := hD.trans_le hDD
  have hs : (D / D') ^ 2 ≤ 1 := by
    have h0 : 0 ≤ D / D' := (div_pos hD hD').le
    have h1 : D / D' ≤ 1 := (div_le_one hD').2 hDD
    nlinarith
  rcases hB j c hc with h1 | ⟨H0, E, hAc, hb⟩
  · exact Or.inl h1
  · have : IsProbabilityMeasure ((depthPrior ν D c).map (A j)) := inferInstance
    refine Or.inr ⟨H0, E, ?_, hb⟩
    rw [depthPrior_map ν (hA j) (hAlin j) hD c]
    exact approx_garble _ hs hAc

/-- **Corollary (region form).** Suppose the certificate holds at `(C, D)`: `hB` and `hcert` at
depth `D` and `C < ∑_j (m_j - m_{j-1}) q_j`. Then at every depth `D' ≥ D`, every algorithm
(adaptive positions `dd` satisfying M1 at the checkpoints, adaptive stopping `τ`, adaptive
decision `φ`) of size `≤ α` with `E₀[reads] ≤ C` has population power `< β`. -/
theorem power_lt_of_cert_deeper
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u : Θ → T → Fin d → ℝ) (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j)) (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (hsig : ∀ j θ m, GwQ7.signal (u θ) m = GwQ7.signal (W j θ) (A j m))
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {α β : ℝ} (hα : 0 ≤ α) (q : Fin K → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, α + q j ≤ 1)
    (B : Fin K → ℝ → ℝ) (hBint : ∀ j, IntegrableOn (B j) (Set.Icc (0 : ℝ) 1))
    {D : ℝ} (hD : 0 < D)
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Icc (0 : ℝ) 1, B j c < β)
    {Cmax : ℝ} (hL : Cmax < ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j)
    {D' : ℝ} (hDD : D ≤ D')
    (dd : GwQ7.Design T N) (hle : sched (Fin.last K) ≤ N)
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < sched j.succ),
      W j θ (dd.pos k z) i * W j θ (dd.pos k z) i' = if i = i' then 1 else 0)
    (τ : (Fin N → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ N) (hτ : StopAdapted τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) (hφa : DecAdapted τ φ)
    (hlevel : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    (hcost : ∫ x, (τ (dd.tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cmax) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (mixPower dd wt u (depthPrior ν D' c) φ) <
      ENNReal.ofReal β := by
  by_contra hcon
  push Not at hcon
  have hB' := cert_mono_depth ν A hA hAlin q cF B hD hDD hB
  have := theoremP_expected_cost dd τ hτm hτN hτ hφ hφa hα hlevel wt hw hw1 u
    (depthPrior ν D') hcon sched hsched0 hmono hle W A hA hsig hM1 cF hcF hF q hq hq1 B hBint
    hB' hcert
  linarith

/-- The same in the cost direction: the region `{(C', D') : C' ≤ C, D' ≥ D}`. -/
theorem power_lt_of_cert_region
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u : Θ → T → Fin d → ℝ) (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j)) (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (hsig : ∀ j θ m, GwQ7.signal (u θ) m = GwQ7.signal (W j θ) (A j m))
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {α β : ℝ} (hα : 0 ≤ α) (q : Fin K → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, α + q j ≤ 1)
    (B : Fin K → ℝ → ℝ) (hBint : ∀ j, IntegrableOn (B j) (Set.Icc (0 : ℝ) 1))
    {D : ℝ} (hD : 0 < D)
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Icc (0 : ℝ) 1, B j c < β)
    {Cmax : ℝ} (hL : Cmax < ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j)
    {C' D' : ℝ} (hCC : C' ≤ Cmax) (hDD : D ≤ D')
    (dd : GwQ7.Design T N) (hle : sched (Fin.last K) ≤ N)
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < sched j.succ),
      W j θ (dd.pos k z) i * W j θ (dd.pos k z) i' = if i = i' then 1 else 0)
    (τ : (Fin N → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ N) (hτ : StopAdapted τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) (hφa : DecAdapted τ φ)
    (hlevel : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    (hcost : ∫ x, (τ (dd.tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ C') :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (mixPower dd wt u (depthPrior ν D' c) φ) <
      ENNReal.ofReal β :=
  power_lt_of_cert_deeper wt hw hw1 u ν sched hsched0 hmono W A hA hAlin hsig cF hcF hF hα q hq
    hq1 B hBint hD hB hcert hL hDD dd hle hM1 τ hτm hτN hτ hφ hφa hlevel (hcost.trans hCC)

end Main

end GWCeiling.Q12
