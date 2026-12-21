-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q9: Theorem A averaged over templates and the population (inclination c ~ U(0,1)).

The population power of an adaptive algorithm (design `d`, transcript test `φ`) is
 `popPower = ∫_0^1 ∫_Θ ∫ power(signal (w θ) m) d isoPrior(λ(c)) (m) dν(θ) dc`
(templates `θ ~ ν`, each with its own waveform `w θ`; amplitude isotropic on `|m|² = λ(c)`), written as a
Lebesgue integral of the non-negative power in `ℝ≥0∞` (for measurable integrands it is the usual average).
H0 (pure noise) does not depend on `θ` or `c`, so one size hypothesis covers every template.

* `theoremA_population_Q4`: `popPower ≤ ∫_0^1 Q4(α, λ(c)) dc` (Theorem A + integral monotonicity).
* `theoremA_population`: `popPower ≤ ∫_0^1 P(ncx2_4(λ(c)) > t) dc` for every `t ≥ 0` with
 `α ≤ P(chi2_4 > t)`; at the exact threshold the two right-hand sides coincide (`Q4_eq_Qtail`).
* `theoremA_population_riemann`: `popPower ≤ (1/M) Σ_{k<M} UBnd J t λ((k+1)/M)` for `λ` monotone
 on `[0,1]` (the form that is evaluated by the kernel).
-/
import GwQ9.NP
import GwQ9.UBnd
import GwQ9.Model

noncomputable section

namespace GwQ9

open MeasureTheory ProbabilityTheory TauCeti GwQ7 GwQ1 Set
open scoped ENNReal

variable {T : Type*} [Fintype T] [DecidableEq T] {C : ℕ}

/-- Population power of an adaptive algorithm: average over inclination `c ∈ [0,1]` (uniform),
templates `θ ~ ν` and the isotropic amplitude prior at `|m|² = λ(c)`. -/
def popPower (d : Design T C) {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (w : Θ → T → Fin 4 → ℝ) (lamF : ℝ → ℝ) (φ : (Fin C → ℝ) → ℝ) : ℝ≥0∞ :=
  ∫⁻ c in Icc (0 : ℝ) 1, ∫⁻ θ, ENNReal.ofReal
    (∫ m, (∫ x, φ (d.tr x) ∂dataLaw (signal (w θ) m)) ∂isoPrior 4 (lamF c)) ∂ν

/-- **Theorem A, population form with the abstract oracle power.** -/
theorem theoremA_population_Q4 (d : Design T C) {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (w : Θ → T → Fin 4 → ℝ) (hframe : ∀ θ, d.IsFrame (w θ))
    (lamF : ℝ → ℝ) (α : ℝ) (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ α) :
    popPower d ν w lamF φ ≤ ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Q4 α (lamF c)) := by
  unfold popPower
  refine lintegral_mono fun c => ?_
  calc ∫⁻ θ, ENNReal.ofReal
        (∫ m, (∫ x, φ (d.tr x) ∂dataLaw (signal (w θ) m)) ∂isoPrior 4 (lamF c)) ∂ν
      ≤ ∫⁻ _θ, ENNReal.ofReal (Q4 α (lamF c)) ∂ν :=
        lintegral_mono fun θ => ENNReal.ofReal_le_ofReal
          (theoremA_iso d (w θ) (hframe θ) α (lamF c) φ hφ hsize)
    _ = ENNReal.ofReal (Q4 α (lamF c)) := by simp

/-- **Theorem A, population form, oracle power identified.** For every `t ≥ 0` with
`α ≤ P(chi2_4 > t)`: population power `≤ ∫_0^1 P(ncx2_4(λ(c)) > t) dc`. -/
theorem theoremA_population (d : Design T C) {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (w : Θ → T → Fin 4 → ℝ) (hframe : ∀ θ, d.IsFrame (w θ))
    (lamF : ℝ → ℝ) (hlam : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ lamF c) {α t : ℝ} (ht : 0 ≤ t)
    (hα : α ≤ chiSf 1 t) (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ α) :
    popPower d ν w lamF φ ≤ ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Qtail t (lamF c)) := by
  refine (theoremA_population_Q4 d ν w hframe lamF α φ hφ hsize).trans ?_
  exact setLIntegral_mono' measurableSet_Icc fun c hc =>
    ENNReal.ofReal_le_ofReal (Q4_le_Qtail (hlam c hc) ht hα)

/-- At the exact level-α threshold the identified bound equals the abstract one. -/
theorem population_bound_eq (lamF : ℝ → ℝ) (hlam : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ lamF c)
    {α t : ℝ} (ht : 0 ≤ t) (hα : chiSf 1 t = α) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Q4 α (lamF c)) =
      ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Qtail t (lamF c)) :=
  setLIntegral_congr_fun measurableSet_Icc fun c hc => by rw [Q4_eq_Qtail (hlam c hc) ht hα]

/-- **The kernel-evaluated form.** With `λ` non-negative and non-decreasing on `[0,1]`, the population
power is at most the right Riemann sum of the monotone upper bound `UBnd J t`. -/
theorem theoremA_population_riemann (d : Design T C) {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (w : Θ → T → Fin 4 → ℝ)
    (hframe : ∀ θ, d.IsFrame (w θ)) (lamF : ℝ → ℝ) (hlam : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ lamF c)
    (hmono : MonotoneOn lamF (Icc 0 1)) {α t : ℝ} (ht : 0 ≤ t) (hα : α ≤ chiSf 1 t)
    (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ α) (J M : ℕ) (hM : 0 < M) :
    popPower d ν w lamF φ ≤
      ENNReal.ofReal ((∑ k ∈ Finset.range M, UBnd J t (lamF ((k + 1 : ℕ) / M))) / M) := by
  refine (theoremA_population d ν w hframe lamF hlam ht hα φ hφ hsize).trans ?_
  refine riemann_upper _ (fun c => UBnd J t (lamF c)) ?_ ?_ ?_ M hM
  · intro a ha b hb hab
    exact UBnd_monotoneOn J ht (hlam a ha) (hlam b hb) (hmono ha hb hab)
  · intro c hc; exact UBnd_nonneg J ht (hlam c hc)
  · intro c hc; exact ENNReal.ofReal_le_ofReal (Qtail_le_UBnd J ht (hlam c hc))

end GwQ9
