-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDefs

/-!
# Yg package: products of sampled sums

Statement: `yeDisc ε t A λ · yeDisc ε' t A' λ = yeDisc (Fin.append ε ε') t (ygTensor A A') λ`,
`yeFrob (ygTensor A A') = yeFrob A · yeFrob A'`, `yeNet (Fin.append ε ε') = yeNet ε + yeNet ε'`.
Source:, plan item 1 (the products `|E f|² = E (f ⊗ f̄)` of SKELETON_REPORT_Ye sect. 1). Difficulty: easy-medium.

Proof plan.
* `yg_phase_add` (helper): `yePhase λ (y + y') = yePhase λ y · yePhase λ y'`: unfold `yePhase`, `dot3`; `Prod.fst_add`,
  `Prod.snd_add`; `push_cast`; `← Complex.exp_add`; `congr 1; ring`.
* `yg_yeF_append` (helper): `yeF (Fin.append ε ε') (Fin.append x y) = yeF ε x + yeF ε' y`: unfold `yeF`;
  `Fin.sum_univ_add`; `Fin.append_left`, `Fin.append_right`.
* `yg_disc_mul`: unfold `yeDisc`; `Finset.sum_mul_sum` turns the left side into a sum over pairs
  (`Fintype.sum_prod_type'`); reindex the right side by `Fin.appendEquiv k k' : (Fin k → Fin n) × (Fin k' → Fin n) ≃
  (Fin (k + k') → Fin n)` (`(Fin.appendEquiv k k').sum_comp`; `Fin.appendEquiv_apply`); then termwise
  `ygTensor A A' (Fin.append x y) = A x · A' y` (`ygTensor`, `Fin.append_left`, `Fin.append_right`, `funext`), the
  composition `(fun i => t (Fin.append x y i)) = Fin.append (t ∘ x) (t ∘ y)` (`Fin.append_left/right` after
  `funext i; refine Fin.addCases ?_ ?_ i`, or `Fin.comp_append`), `yg_yeF_append`, `yg_phase_add`, `ring`.
* `yg_frob_tensor`: same reindexing; `norm_mul`, `mul_pow`, `Finset.sum_mul_sum`.
* `yg_net_append`: `Fin.sum_univ_add`, `Fin.append_left`, `Fin.append_right`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The phase factor is a character. -/
theorem yg_phase_add (lam y y' : ℝ × ℝ × ℝ) : yePhase lam (y + y') = yePhase lam y * yePhase lam y' := by
  unfold yePhase
  rw [← Complex.exp_add]
  congr 1
  have h : dot3 lam (y + y') = dot3 lam y + dot3 lam y' := by
    unfold dot3
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  rw [h]
  push_cast
  ring

/-- The phase map of an appended pattern is the sum of the phase maps. -/
theorem yg_yeF_append {k k' : ℕ} (ε : Fin k → Bool) (ε' : Fin k' → Bool) (x : Fin k → ℝ) (y : Fin k' → ℝ) :
    yeF (Fin.append ε ε') (Fin.append x y) = yeF ε x + yeF ε' y := by
  simp only [yeF, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The product of two sampled sums is the sampled sum of the appended pattern with the tensor product. -/
theorem yg_disc_mul {k k' n : ℕ} (ε : Fin k → Bool) (ε' : Fin k' → Bool) (t : Fin n → ℝ)
    (A : (Fin k → Fin n) → ℂ) (A' : (Fin k' → Fin n) → ℂ) (lam : ℝ × ℝ × ℝ) :
    yeDisc ε t A lam * yeDisc ε' t A' lam = yeDisc (Fin.append ε ε') t (ygTensor A A') lam := by
  -- phase of an appended multi-index splits into a product of phases
  have h : ∀ (J : Fin k → Fin n) (J' : Fin k' → Fin n),
      yePhase lam (yeF (Fin.append ε ε') (fun i => t (Fin.append J J' i)))
        = yePhase lam (yeF ε (fun i => t (J i))) * yePhase lam (yeF ε' (fun i => t (J' i))) := by
    intro J J'
    have hf : (fun i => t (Fin.append J J' i)) = Fin.append (fun i => t (J i)) (fun i => t (J' i)) := by
      funext i
      induction i using Fin.addCases with
      | left i => simp
      | right i => simp
    rw [hf, yg_yeF_append, yg_phase_add]
  unfold yeDisc
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv k k') _ _ (fun p => ?_)
  simp only [Fin.appendEquiv_apply, ygTensor, Fin.append_left, Fin.append_right, h]
  ring

/-- The Frobenius norm is multiplicative on tensor products. -/
theorem yg_frob_tensor {k k' n : ℕ} (A : (Fin k → Fin n) → ℂ) (A' : (Fin k' → Fin n) → ℂ) :
    yeFrob (ygTensor A A') = yeFrob A * yeFrob A' := by
  unfold yeFrob
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv k k') _ _ (fun p => ?_)
  simp only [Fin.appendEquiv_apply, ygTensor, Fin.append_left, Fin.append_right, norm_mul, mul_pow]

/-- The net sign is additive under appending patterns. -/
theorem yg_net_append {k k' : ℕ} (ε : Fin k → Bool) (ε' : Fin k' → Bool) :
    yeNet (Fin.append ε ε') = yeNet ε + yeNet ε' := by
  unfold yeNet
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

end GwExponent.Algebra
