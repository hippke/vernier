-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q2 : the concrete independent-cell model. Cells `x : Fin n → ℝ`, null law
`P₀ = ⊗ᵢ ν`, planted law `P_u` = cell `u` drawn from `Q = ν.withDensity Λ`, the others from `ν`,
and the population alternative `P₁ = n⁻¹ ∑_u P_u` (uniformly random planted cell).
We show that this model satisfies the structural hypotheses of `q2_main`
(independence, common law, `P₁ = P₀.withDensity (n⁻¹ ∑ Λ(xᵢ))`).
-/
import Mathlib
import TauCeti.Statistics.Experiments.Density
import GwQ2.Final

noncomputable section

namespace GwQ2

open MeasureTheory ProbabilityTheory Real Finset TauCeti
open scoped ENNReal

/-- Planted product law: cell `u` has law `Q`, every other cell law `ν`. -/
def plantedLaw (n : ℕ) (ν Q : Measure ℝ) (u : Fin n) : Measure (Fin n → ℝ) :=
  Measure.pi (Function.update (fun _ : Fin n => ν) u Q)

/-- Population alternative: the planted cell is uniform over the `n` cells. -/
def altLaw (n : ℕ) (ν Q : Measure ℝ) : Measure (Fin n → ℝ) :=
  ((n : ℝ≥0∞)⁻¹) • ∑ u, plantedLaw n ν Q u

/-- Null law: all cells iid `ν`. -/
def nullLaw (n : ℕ) (ν : Measure ℝ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => ν

variable {n : ℕ} {ν : Measure ℝ} {Λ : ℝ → ℝ}

/-- The planted law has density `x ↦ Λ (x u)` with respect to the null law. -/
theorem plantedLaw_hasDensity [SigmaFinite ν] (hΛm : Measurable Λ) (hΛ0 : ∀ y, 0 ≤ Λ y)
    (u : Fin n) :
    HasDensity (plantedLaw n ν (ν.withDensity fun y => ENNReal.ofReal (Λ y)) u) (nullLaw n ν)
      (fun x => Λ (x u)) := by
  classical
  set Q := ν.withDensity fun y => ENNReal.ofReal (Λ y)
  let f : Fin n → ℝ → ℝ := fun i => if i = u then Λ else fun _ => 1
  have hf : ∀ i, HasDensity (Function.update (fun _ : Fin n => ν) u Q i) ν (f i) := by
    intro i
    by_cases hi : i = u
    · subst hi
      simp only [Function.update_self, f, ite_true]
      exact hasDensity_withDensity_ofReal hΛm (ae_of_all _ hΛ0)
    · simp only [Function.update_of_ne hi, f, hi, ite_false]
      exact ⟨measurable_const, ae_of_all _ fun _ => zero_le_one, by simp⟩
  have h := HasDensity.pi (μ := fun _ : Fin n => ν) hf
  have heq : (fun x : Fin n → ℝ => ∏ i, f i (x i)) = fun x => Λ (x u) := by
    funext x
    rw [Finset.prod_eq_single u]
    · simp [f]
    · intro i _ hi; simp [f, hi]
    · intro h'; exact absurd (mem_univ u) h'
  rw [heq] at h
  exact h

/-- **The population likelihood ratio.** `P₁ = P₀.withDensity (n⁻¹ ∑_u Λ(x_u))`. -/
theorem altLaw_eq_withDensity [SigmaFinite ν] (hn : 0 < n) (hΛm : Measurable Λ)
    (hΛ0 : ∀ y, 0 ≤ Λ y) :
    altLaw n ν (ν.withDensity fun y => ENNReal.ofReal (Λ y)) =
      (nullLaw n ν).withDensity fun x => ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, Λ (x i)) := by
  classical
  ext s hs
  rw [altLaw, smul_apply, Measure.finsetSum_apply, withDensity_apply _ hs]
  have hP : ∀ u, plantedLaw n ν (ν.withDensity fun y => ENNReal.ofReal (Λ y)) u s =
      ∫⁻ x in s, ENNReal.ofReal (Λ (x u)) ∂nullLaw n ν := fun u =>
    (plantedLaw_hasDensity hΛm hΛ0 u).measure_apply hs
  simp_rw [hP]
  have hfun : (fun x : Fin n → ℝ => ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, Λ (x i))) =
      fun x => (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (Λ (x i)) := by
    funext x
    rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hΛ0 _), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast]
  have hm : ∀ i ∈ (univ : Finset (Fin n)),
      Measurable fun x : Fin n → ℝ => ENNReal.ofReal (Λ (x i)) := fun i _ =>
    (hΛm.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [hfun, lintegral_const_mul _ (Finset.measurable_sum _ hm), lintegral_finsetSum _ hm,
    smul_eq_mul]

/-- **Q2 in the concrete product model.** The structural hypotheses of `q2_main` hold for the
product model (`iIndepFun_pi`, `measurePreserving_eval`, `altLaw_eq_withDensity`); what remains are
the certificate tables. Conclusion: every test of size at most `α` against the uniform-planted-cell
alternative has power below `β`. -/
theorem q2_product (hn : 1 ≤ n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Λ : ℝ → ℝ) (hΛm : Measurable Λ) (hΛ0 : ∀ y, 0 ≤ Λ y) (hΛi : Integrable Λ ν)
    (hΛ1 : ∫ y, Λ y ∂ν = 1)
    (ystar bΛ : ℝ) (hbΛ0 : 0 ≤ bΛ) (hbΛ : ∀ y, y < ystar → Λ y ≤ bΛ)
    (θlo θup Elo Eup : ℝ) (hθlo : 0 ≤ θlo) (hθup : 0 ≤ θup)
    (hElo : ∫ y, (exp (-θlo * lowPart Λ ystar y) - 1 - (-θlo) * lowPart Λ ystar y) ∂ν ≤ Elo)
    (hEup : ∫ y, (exp (θup * lowPart Λ ystar y) - 1 - θup * lowPart Λ ystar y) ∂ν ≤ Eup)
    (h x elo eup : ℝ) (hx : 0 ≤ x) (Wlo Wup : ℝ → ℝ) (hWlom : Measurable Wlo)
    (hWupm : Measurable Wup)
    (hWlo : ∀ y, h * Wlo y ≤ Λ y - lowPart Λ ystar y)
    (hWup0 : ∀ y, 0 ≤ h * Wup y)
    (hWup : ∀ y, Λ y - lowPart Λ ystar y ≤ h * Wup y ∨ x - eup ≤ h * Wup y)
    (sLo : ℝ) (hsLo : sLo ≤ (nullLaw n ν).real {ω | x + elo ≤ ∑ i, h * Wlo (ω i)})
    (K : ℕ) (yg Vup b SF : ℕ → ℝ) (hyg : Monotone yg) (hVup : Monotone Vup)
    (hΛV : ∀ k < K, ∀ y, y < yg (k + 1) → Λ y ≤ Vup k)
    (hb : ∀ u : Fin n, ∀ k < K,
      (nullLaw n ν).real {ω | x - eup - Vup k ≤ ∑ j ∈ univ.erase u, h * Wup (ω j)} ≤ b k)
    (hbK : b K = 1) (hbm : ∀ i < K, b i ≤ b (i + 1))
    (hSF : ∀ i < K, ∫ y, (if yg (i + 1) ≤ y then (1 : ℝ) else 0) * Λ y ∂ν ≤ SF (i + 1))
    (α β : ℝ) (hsize : α ≤ sLo - exp (-θlo * elo + n * Elo))
    (hpow : b 0 + ∑ i ∈ range K, (b (i + 1) - b i) * SF (i + 1) +
      exp (-θup * eup + ((n : ℝ) - 1) * Eup) < β) :
    ∀ ψ : (Fin n → ℝ) → ℝ, IsStatisticalTest ψ → ∫ ω, ψ ω ∂nullLaw n ν ≤ α →
      ∫ ω, ψ ω ∂altLaw n ν (ν.withDensity fun y => ENNReal.ofReal (Λ y)) < β := by
  classical
  have hP₁ := altLaw_eq_withDensity (n := n) (ν := ν) (by omega) hΛm hΛ0
  haveI : IsProbabilityMeasure (nullLaw n ν) := by unfold nullLaw; infer_instance
  have hVi : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => Λ (x i)) (nullLaw n ν) := fun i => by
    have hmap : (nullLaw n ν).map (fun x => x i) = ν := (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
    have : Integrable Λ ((nullLaw n ν).map (fun x => x i)) := by rw [hmap]; exact hΛi
    exact this.comp_measurable (measurable_pi_apply i)
  have : IsFiniteMeasure (altLaw n ν (ν.withDensity fun y => ENNReal.ofReal (Λ y))) := by
    rw [hP₁]
    exact isFiniteMeasure_withDensity_ofReal
      ((integrable_finsetSum _ fun i _ => hVi i).const_mul _).hasFiniteIntegral
  exact q2_main (P₀ := nullLaw n ν) (Y := fun i x => x i) (fun i => measurable_pi_apply i)
    (iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable))
    ν (fun i => (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq) Λ hΛm hΛ0 hΛi hΛ1 hn _ hP₁
    ystar bΛ hbΛ0 hbΛ θlo θup Elo Eup hθlo hθup hElo hEup h x elo eup hx Wlo Wup hWlom hWupm
    hWlo hWup0 hWup sLo hsLo K yg Vup b SF hyg hVup hΛV hb hbK hbm hSF α β hsize hpow

end GwQ2
