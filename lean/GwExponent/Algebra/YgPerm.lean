-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDefs

/-!
# Yg package: permutation of the slots of a sampled k-fold sum

Statement: for `σ ∈ S_k`, `yeDisc ε t A = yeDisc (ε ∘ σ) t (ygPermT σ A)` with `ygPermT σ A J = A (J ∘ σ⁻¹)`, and
`yeFrob (ygPermT σ A) = yeFrob A`; every pattern of net sign `0` is a permutation of the reference pattern
(`k = 2`: `(+,-)`; `k = 4`: `yeEps4 = (+,-,+,-)`). Source:, plan item 1. Difficulty: easy.

Proof plan.
* `yg_disc_perm`: unfold `yeDisc`, `ygPermT`. Reindex the sum over `J : Fin k → Fin n` on the right by the bijection
  `K ↦ K ∘ σ` (`Equiv.arrowCongr σ.symm (Equiv.refl _)`, or `Fintype.sum_equiv` with that equivalence): the right side
  becomes `∑_K A (K ∘ σ ∘ σ⁻¹) · yePhase λ (yeF (ε ∘ σ) (t ∘ K ∘ σ))`; `σ.symm_apply_apply`/`Equiv.apply_symm_apply`
  simplifies the tensor argument to `A K`; `yeF (ε ∘ σ) (t ∘ K ∘ σ) = ∑ᵢ yeSgn (ε (σ i)) • p (t (K (σ i)))
  = yeF ε (t ∘ K)` by `Equiv.sum_comp σ`.
* `yg_frob_perm`: the same reindexing in `yeFrob` (`Equiv.sum_comp` with the equivalence `J ↦ J ∘ σ.symm`).
* `yg_perm_exists2`, `yg_perm_exists4`: finite case analysis. Write `ε = ![ε 0, ε 1, …]`, case on each Boolean
  (`cases h0 : ε 0 <;> cases h1 : ε 1 …`), evaluate `yeNet` by `simp [yeNet, Fin.sum_univ_two, Fin.sum_univ_four, h0, …]`
  (the cases with net `≠ 0` close by `norm_num at h`), and give `σ` explicitly as a product of `Equiv.swap`s
  (e.g. `ε = (+,+,-,-)`: `σ = Equiv.swap 1 2`); verify `ε ∘ σ = …` by `funext i; fin_cases i <;> simp [yeEps4, h0, …]`
  (`Equiv.swap_apply_of_ne_of_ne`, `Equiv.swap_apply_left`, `Equiv.swap_apply_right`). `decide` after reverting may also work.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Reindexing the slots of a signed sum: `yeF ε (y ∘ σ⁻¹) = yeF (ε ∘ σ) y`. -/
private lemma yg_yeF_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (y : Fin k → ℝ) :
    yeF ε (fun i => y (σ.symm i)) = yeF (ε ∘ σ) y := by
  unfold yeF
  exact Fintype.sum_equiv σ.symm _ _ (fun i => by simp [Function.comp_apply])

/-- Permuting the slots of the pattern and of the tensor does not change the sampled sum. -/
theorem yg_disc_perm {k n : ℕ} (σ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (t : Fin n → ℝ)
    (A : (Fin k → Fin n) → ℂ) (lam : ℝ × ℝ × ℝ) :
    yeDisc ε t A lam = yeDisc (ε ∘ σ) t (ygPermT σ A) lam := by
  unfold yeDisc ygPermT
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n)))
  intro J
  have key : yeF (ε ∘ σ) (fun i => t (J i)) = yeF ε (fun i => t (J (σ.symm i))) :=
    (yg_yeF_perm σ ε (fun i => t (J i))).symm
  show (A fun i => J (σ.symm i)) * yePhase lam (yeF (ε ∘ σ) fun i => t (J i)) =
    A (fun i => J (σ.symm i)) * yePhase lam (yeF ε fun i => t (J (σ.symm i)))
  rw [key]

/-- Permuting the slots does not change the Frobenius norm. -/
theorem yg_frob_perm {k n : ℕ} (σ : Equiv.Perm (Fin k)) (A : (Fin k → Fin n) → ℂ) :
    yeFrob (ygPermT σ A) = yeFrob A := by
  unfold yeFrob ygPermT
  exact Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n))) _ _ (fun J => rfl)

/-- A pattern of order 2 with net sign 0 is a permutation of `(+, -)`. -/
theorem yg_perm_exists2 (ε : Fin 2 → Bool) (h : yeNet ε = 0) :
    ∃ σ : Equiv.Perm (Fin 2), ε ∘ σ = ![true, false] := by
  cases h0 : ε 0 <;> cases h1 : ε 1 <;> simp [yeNet, Fin.sum_univ_two, h0, h1] at h <;>
    first
    | (refine ⟨1, ?_⟩; funext i; fin_cases i <;> (simp [h0, h1]; done))
    | (refine ⟨Equiv.swap 0 1, ?_⟩; funext i; fin_cases i <;> (simp [h0, h1]))

/-- A pattern of order 4 with net sign 0 is a permutation of `yeEps4 = (+, -, +, -)`. -/
theorem yg_perm_exists4 (ε : Fin 4 → Bool) (h : yeNet ε = 0) :
    ∃ σ : Equiv.Perm (Fin 4), ε ∘ σ = yeEps4 := by
  cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;>
    simp [yeNet, Fin.sum_univ_four, h0, h1, h2, h3] at h <;>
    first
    | (refine ⟨1, ?_⟩; funext i; fin_cases i <;> (simp [yeEps4, h0, h1, h2, h3]; done))
    | (refine ⟨Equiv.swap 1 2, ?_⟩; funext i; fin_cases i <;> (simp [yeEps4, Equiv.swap_apply_def, h0, h1, h2, h3]; done))
    | (refine ⟨Equiv.swap 2 3, ?_⟩; funext i; fin_cases i <;> (simp [yeEps4, Equiv.swap_apply_def, h0, h1, h2, h3]; done))
    | (refine ⟨Equiv.swap 0 1, ?_⟩; funext i; fin_cases i <;> (simp [yeEps4, Equiv.swap_apply_def, h0, h1, h2, h3]; done))
    | (refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ?_⟩; funext i; fin_cases i <;> (simp [yeEps4, Equiv.swap_apply_def, h0, h1, h2, h3]; done))
    | (refine ⟨Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 2 3, ?_⟩; funext i; fin_cases i <;> (simp [yeEps4, Equiv.swap_apply_def, h0, h1, h2, h3]))

end GwExponent.Algebra
