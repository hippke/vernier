-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbDefs

/-!
# SbGradRadial: smoothness and gradient of radial functions `x ↦ H(|x|²)` on `ℝ⁴`

`H` differentiable with continuous derivative `H'` ⇒ `x ↦ H(|x|²)` is `C¹`,
`grad (H ∘ |·|²) x i = 2 xᵢ H'(|x|²)`, and `Σᵢ grad² = 4 |x|² H'(|x|²)²`.

Source: SgDefs header (`|∇_x H(|x|²)|² = 4|x|² H'(|x|²)²`), the U4 smooth-cap notes, sect. 2.

## Proof plan
* `sbNsq_hasFDerivAt x`: `HasFDerivAt (fun x => ∑ i, x i ^ 2) (∑ i, (2 * x i) • ContinuousLinearMap.proj i) x`
  from `HasFDerivAt.sum` of `(hasFDerivAt_apply i x).pow 2` (or `hasStrictFDerivAt` versions); then the
  value on `Pi.single i 1` is `2 * x i` (`ContinuousLinearMap.sum_apply`, `Pi.single_apply`,
  `Finset.sum_ite_eq'`). State it via the value: `fderiv ℝ nsq x (Pi.single i 1) = 2 * x i`.
* `sbRadial_contDiff`: `ContDiff ℝ 1 H` from `contDiff_one_iff_deriv.2 ⟨fun y => (hH y).differentiableAt,
  by rwa [show deriv H = H' from funext fun y => (hH y).deriv]⟩`; the map `x ↦ ∑ i, x i ^ 2` is `ContDiff ℝ ⊤`
  (`contDiff_finset_sum`/`fun_prop`/`ContDiff.sum` of `(contDiff_apply ..).pow 2`); compose (`ContDiff.comp`).
* `sbRadial_grad`: `unfold GWCeiling.Q10.grad`; chain rule `((hH _).hasFDerivAt.comp x (sbNsq_hasFDerivAt x)).fderiv`
  (`HasDerivAt.hasFDerivAt`, `HasFDerivAt.comp`), evaluate: `ContinuousLinearMap.comp_apply`,
  `ContinuousLinearMap.smulRight_apply`, `one_smul`; `ring`.
* `sbRadial_gradSq`: `simp_rw [sbRadial_grad hH]`; `Σ (2 xᵢ a)² = 4 a² Σ xᵢ²` (`mul_pow`, `Finset.sum_mul`,
  `Finset.mul_sum`, `ring_nf`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbNsq_hasFDerivAt (x : Fin 4 → ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ => ∑ j, x j ^ 2)
      (∑ j : Fin 4, (2 * x j) • (ContinuousLinearMap.proj j : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
  have h := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4)))
    (A := fun (j : Fin 4) (x : Fin 4 → ℝ) => x j ^ 2)
    (A' := fun j => (2 * x j) • (ContinuousLinearMap.proj j : (Fin 4 → ℝ) →L[ℝ] ℝ))
    (fun j _ => by
      have h2 := (hasFDerivAt_apply (𝕜 := ℝ) j x).pow 2
      convert h2 using 1
      simp [two_mul])
  exact h

theorem sbNsq_fderiv (x : Fin 4 → ℝ) (i : Fin 4) :
    fderiv ℝ (fun x : Fin 4 → ℝ => ∑ j, x j ^ 2) x (Pi.single i 1) = 2 * x i := by
  rw [(sbNsq_hasFDerivAt x).fderiv]
  simp [Pi.single_apply]

theorem sbRadial_contDiff {H H' : ℝ → ℝ} (hH : ∀ y, HasDerivAt H (H' y) y) (hH' : Continuous H') :
    ContDiff ℝ 1 (fun x : Fin 4 → ℝ => H (∑ i, x i ^ 2)) := by
  have h1 : ContDiff ℝ 1 H := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (hH y).differentiableAt, ?_⟩
    rwa [show deriv H = H' from funext fun y => (hH y).deriv]
  have h2 : ContDiff ℝ 1 (fun x : Fin 4 → ℝ => ∑ i, x i ^ 2) := by
    fun_prop
  exact h1.comp h2

theorem sbRadial_grad {H H' : ℝ → ℝ} (hH : ∀ y, HasDerivAt H (H' y) y) (x : Fin 4 → ℝ) (i : Fin 4) :
    GWCeiling.Q10.grad (fun x : Fin 4 → ℝ => H (∑ j, x j ^ 2)) x i = 2 * x i * H' (∑ j, x j ^ 2) := by
  unfold GWCeiling.Q10.grad
  have h := HasFDerivAt.comp (g := H) (f := fun x : Fin 4 → ℝ => ∑ j, x j ^ 2) x
    (hH (∑ j, x j ^ 2)).hasFDerivAt (sbNsq_hasFDerivAt x)
  rw [show (fun x : Fin 4 → ℝ => H (∑ j, x j ^ 2)) = H ∘ (fun x : Fin 4 → ℝ => ∑ j, x j ^ 2) from rfl,
    h.fderiv]
  have := sbNsq_fderiv x i
  rw [(sbNsq_hasFDerivAt x).fderiv] at this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, this,
    smul_eq_mul]

theorem sbRadial_gradSq {H H' : ℝ → ℝ} (hH : ∀ y, HasDerivAt H (H' y) y) (x : Fin 4 → ℝ) :
    ∑ i, GWCeiling.Q10.grad (fun x : Fin 4 → ℝ => H (∑ j, x j ^ 2)) x i ^ 2 =
      4 * (∑ j, x j ^ 2) * H' (∑ j, x j ^ 2) ^ 2 := by
  simp_rw [sbRadial_grad hH]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end GwPaper.Sg
