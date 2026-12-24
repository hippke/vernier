-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs
import GwPaper.CaMain
import GwPaper.CaGPi

/-!
# CkFdLaw: the finite-difference base vector is Gaussian, with covariance given by `Rcov ∘ γ`

`ckFd X Δ h ω` replaces the partials `∂_k X(0)` of `ckBase X Δ ω` by the quotients `(X(h e_k) - X(0))/h`. For `h ≠ 0`
it is a linear image of the field at the finite set `{0, h e₀, h e₁, h e₂, Δ}`, hence Gaussian (`hX.gaussian`), centred,
with an explicit covariance (finite differences of `ckC`). Pattern: `CaJetLaw1` (`ca_jet_lin_law`) for the jet.

## Plan
* `ck_fd_lin_law`: `IsGaussianProcess` gives `HasGaussianLaw` of `(X θ)_{θ ∈ F}` on the finset `F = {0, h e_k, Δ}`
  (`hX.gaussian.hasGaussianLaw`); `Σ_m t m ckFd m` is a continuous linear functional of it; `IsGaussian.map_eq_gaussianReal`;
  mean 0 by `hX.mean_zero` and linearity (`integral_finset_sum`, integrability from Gaussian `MemLp`); variance = second
  moment = `Σ_m Σ_n t m t n ∫ ckFd m ckFd n` (`variance_def'`, `integral_finset_sum`); covariances by `hX.cov`
  (`ck_fd_cov`: expand the quotients, four `hX.cov` terms, `ckC` definitions). If `{0, h e_k, Δ}` has repetitions
  (e.g. `Δ = 0`) use the finset image, the statement does not depend on it.
Expected 120-220 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- Finite-difference version of `ckBase` (quotient step `h`). -/
def ckFd {Ω : Type*} (X : Θ → Ω → V4) (Δ : Θ) (h : ℝ) (ω : Ω) : ckNoise → ℝ := fun m =>
  if m.2 = 0 then X 0 ω m.1
  else if m.2 = 4 then X Δ ω m.1
  else (X (h • Pi.single ⟨(m.2.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩ 1) ω m.1 - X 0 ω m.1) / h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ck_fd_measurable (hX : IsMIQField P X) (Δ : Θ) (h : ℝ) : Measurable (ckFd X Δ h) := by
  refine Measurable.of_eval fun m => ?_
  have hm : ∀ θ, Measurable (fun ω => X θ ω m.1) := fun θ => (measurable_pi_apply m.1).comp (hX.meas θ)
  unfold ckFd
  by_cases h0 : m.2 = 0
  · simp only [h0, if_true]; exact hm 0
  · by_cases h4 : m.2 = 4
    · simp only [h0, h4, if_true, if_false]; exact hm Δ
    · simp only [h0, h4, if_false]
      exact ((hm _).sub (hm 0)).div_const _

/-- Evaluation point of term `j` of `ckFd m`. -/
def ckfdPt (Δ : Θ) (h : ℝ) (u : ckNoise × Fin 2) : Θ :=
  if u.2 = 1 then 0
  else if u.1.2 = 0 then 0
  else if u.1.2 = 4 then Δ
  else h • Pi.single ⟨(u.1.2.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩ 1

/-- Coefficient of term `j` of `ckFd m`. -/
def ckfdCoef (t : ckNoise → ℝ) (h : ℝ) (u : ckNoise × Fin 2) : ℝ :=
  t u.1 * (if u.2 = 1 then (if u.1.2 = 0 ∨ u.1.2 = 4 then 0 else -h⁻¹)
    else (if u.1.2 = 0 ∨ u.1.2 = 4 then 1 else h⁻¹))

lemma ckfd_rep {Ω : Type*} (X : Θ → Ω → V4) (Δ : Θ) (h : ℝ) (ω : Ω) (m : ckNoise) :
    ckFd X Δ h ω m = ∑ j : Fin 2, (ckfdCoef (fun _ => 1) h (m, j)) * X (ckfdPt Δ h (m, j)) ω m.1 := by
  rw [Fin.sum_univ_two]
  simp only [ckfdCoef, ckfdPt, ckFd]
  by_cases h0 : m.2 = 0
  · simp [h0]
  · by_cases h4 : m.2 = 4
    · simp [h0, h4]
    · simp [h0, h4, div_eq_mul_inv]
      ring

lemma ckfd_sum {Ω : Type*} (X : Θ → Ω → V4) (Δ : Θ) (t : ckNoise → ℝ) (h : ℝ) (ω : Ω) :
    ∑ m, t m * ckFd X Δ h ω m =
      ∑ u : ckNoise × Fin 2, ckfdCoef t h u * X (ckfdPt Δ h u) ω u.1.1 := by
  rw [Fintype.sum_prod_type (α₁ := ckNoise) (α₂ := Fin 2)
    (fun u => ckfdCoef t h u * X (ckfdPt Δ h u) ω u.1.1)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ckfd_rep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ckfdCoef]
  ring

lemma ckfd_proc (hX : IsMIQField P X) (Δ : Θ) (t : ckNoise → ℝ) (h : ℝ) :
    IsGaussianProcess (fun (u : ckNoise × Fin 2) ω => ckfdCoef t h u * X (ckfdPt Δ h u) ω u.1.1) P := by
  have h1 := (hX.gaussian.comp_right (ckfdPt Δ h))
  have h2 := h1.comp_left (fun u : ckNoise × Fin 2 =>
    (ckfdCoef t h u) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) u.1.1))
  exact h2

lemma ckfd_gauss (hX : IsMIQField P X) (Δ : Θ) (t : ckNoise → ℝ) (h : ℝ) :
    HasGaussianLaw (fun ω => ∑ m, t m * ckFd X Δ h ω m) P := by
  have := (ckfd_proc hX Δ t h).hasGaussianLaw_fun_sum (I := Finset.univ)
  simpa only [ckfd_sum] using this

lemma ckfd_integrable (hX : IsMIQField P X) (θ : Θ) (i : Fin 4) : Integrable (fun ω => X θ ω i) P :=
  ((hX.gaussian.hasGaussianLaw_eval θ).map_fun
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)).integrable

lemma ckfd_mean (hX : IsMIQField P X) (Δ : Θ) (t : ckNoise → ℝ) (h : ℝ) :
    ∫ ω, ∑ m, t m * ckFd X Δ h ω m ∂P = 0 := by
  simp_rw [ckfd_sum]
  rw [integral_finsetSum _ (fun u _ => (ckfd_integrable hX _ _).const_mul _)]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [integral_const_mul, hX.mean_zero, mul_zero]

lemma ckfd_memLp (hX : IsMIQField P X) (Δ : Θ) (h : ℝ) (m : ckNoise) :
    MemLp (fun ω => ckFd X Δ h ω m) 2 P := by
  have := (ckfd_gauss hX Δ (Pi.single m 1) h).memLp_two
  simpa [Pi.single_apply] using this

theorem ck_fd_lin_law (hX : IsMIQField P X) (Δ : Θ) {h : ℝ} (hh : h ≠ 0) (t : ckNoise → ℝ) :
    P.map (fun ω => ∑ m, t m * ckFd X Δ h ω m) =
      gaussianReal 0 (∑ m, ∑ n, t m * t n * ∫ ω, ckFd X Δ h ω m * ckFd X Δ h ω n ∂P).toNNReal := by
  have := hX.isProb
  have hg := ckfd_gauss hX Δ t h
  rw [hg.map_eq_gaussianReal, ckfd_mean hX Δ t h]
  congr 2
  rw [variance_eq_sub hg.memLp_two, ckfd_mean hX Δ t h]
  have hint : ∀ p q, Integrable (fun ω => ckFd X Δ h ω p * ckFd X Δ h ω q) P :=
    fun p q => (ckfd_memLp hX Δ h p).integrable_mul (ckfd_memLp hX Δ h q)
  have : (fun ω => (∑ p, t p * ckFd X Δ h ω p) ^ 2) =
      fun ω => ∑ p, ∑ q, t p * t q * (ckFd X Δ h ω p * ckFd X Δ h ω q) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [Pi.pow_apply, this]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => (hint p q).const_mul _)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => (hint p q).const_mul _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]

end GwPaper.Cr
