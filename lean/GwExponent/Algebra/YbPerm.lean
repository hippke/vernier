-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbDefs

/-!
# Yb: relabelling the indices of a piece (`YbPerm`)

Mathematics. For `σ : Perm (Fin k)` the coordinate permutation `x ↦ x ∘ σ` preserves Lebesgue measure, maps
`yePiece (σ a) (σ b) (σ m)` onto `yePiece a b m`, and `yeF (ε ∘ σ) (x ∘ σ) = yeF ε x`, `yeNet (ε ∘ σ) = yeNet ε`. Hence
the integral over a piece with arbitrary distinct indices equals the integral over a piece with indices `0, 1, 2` for
the permuted signs (brief item 7).

Proof plan.
`yb_piece_comp` (about 30 lines): `simp only [yePiece, yeNearDist, Set.mem_setOf_eq, Function.comp]`; the
`∀ i` conditions are reindexed with `σ.forall_congr_left`/`Equiv.forall_congr` (`∀ i, P (σ i) ↔ ∀ j, P j`); the
other conjuncts are literally equal. `Iff.rfl` after the reindexing.
`yb_yeF_comp`, `yb_yeNet_comp` (5 lines each): `simp only [yeF, yeNet, Function.comp]`, `Equiv.sum_comp σ`.
`yb_comp_mp` (about 10 lines): the map is `(MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ).symm`
(`Equiv.piCongrLeft_symm_apply`: `(piCongrLeft P e).symm g = fun b => g (e b)`); measure preserving by
`(volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ).symm` (`MeasureTheory/Constructions/Pi.lean:743`);
`convert ... using 1; funext x; rfl` (or `simp [MeasurableEquiv.piCongrLeft]`).
`yb_lintegral_piece_comp` (about 20 lines): with `Ψ x = x ∘ σ`, `Ψ ⁻¹' (yePiece a b m) = yePiece (σ a) (σ b) (σ m)`
(`Set.ext`, `yb_piece_comp`), rewrite the integrand by `yb_yeF_comp`, then
`MeasurePreserving.setLIntegral_comp_preimage_emb (yb_comp_mp σ) (measurable embedding of the MeasurableEquiv)`.
`yb_volume_piece_comp` (about 10 lines): `MeasurePreserving.measure_preimage_equiv` (or `measure_preimage` with
`MeasurableEquiv`) and the same preimage identity.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Relabelling a piece: `x ∘ σ ∈ yePiece a b m ↔ x ∈ yePiece (σ a) (σ b) (σ m)`. -/
theorem yb_piece_comp {k : ℕ} (σ : Equiv.Perm (Fin k)) (a b m : Fin k) (R c δ : ℝ) (x : Fin k → ℝ) :
    x ∘ σ ∈ yePiece a b m R c δ ↔ x ∈ yePiece (σ a) (σ b) (σ m) R c δ := by
  simp only [yePiece, yeNearDist, Set.mem_ofPred_eq, Function.comp]
  have h1 : (∀ i, x (σ a) ≤ x (σ i) ∧ x (σ i) ≤ x (σ b)) ↔ ∀ i, x (σ a) ≤ x i ∧ x i ≤ x (σ b) :=
    (σ.surjective.forall (p := fun i => x (σ a) ≤ x i ∧ x i ≤ x (σ b))).symm
  have h2 : (∀ i, min (x (σ i) - x (σ a)) (x (σ b) - x (σ i)) ≤ min (x (σ m) - x (σ a)) (x (σ b) - x (σ m))) ↔
      ∀ i, min (x i - x (σ a)) (x (σ b) - x i) ≤ min (x (σ m) - x (σ a)) (x (σ b) - x (σ m)) :=
    (σ.surjective.forall (p := fun i => min (x i - x (σ a)) (x (σ b) - x i) ≤
      min (x (σ m) - x (σ a)) (x (σ b) - x (σ m)))).symm
  rw [h1, h2]

/-- `yeF (ε ∘ σ) (x ∘ σ) = yeF ε x`. -/
theorem yb_yeF_comp {k : ℕ} (σ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (x : Fin k → ℝ) :
    yeF (ε ∘ σ) (x ∘ σ) = yeF ε x := by
  simp only [yeF, Function.comp]
  exact Equiv.sum_comp σ (fun i => yeSgn (ε i) • cubicp (x i))

/-- `yeNet (ε ∘ σ) = yeNet ε`. -/
theorem yb_yeNet_comp {k : ℕ} (σ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) : yeNet (ε ∘ σ) = yeNet ε := by
  simp only [yeNet, Function.comp]
  exact Equiv.sum_comp σ (fun i => if ε i then (1 : ℤ) else -1)

/-- Coordinate permutations preserve Lebesgue measure on `Fin k → ℝ`. -/
theorem yb_comp_mp {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun x : Fin k → ℝ => x ∘ σ) volume volume := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) σ).symm
  convert h using 1
  funext x
  rfl

/-- The relabelling as a measurable equivalence. -/
private noncomputable def ybPermEquiv {k : ℕ} (σ : Equiv.Perm (Fin k)) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ).symm

private theorem ybPermEquiv_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → ℝ) :
    ybPermEquiv σ x = x ∘ σ := rfl

/-- The preimage of a piece under the relabelling. -/
private theorem preimage_piece {k : ℕ} (σ : Equiv.Perm (Fin k)) (a b m : Fin k) (R c δ : ℝ) :
    (fun x : Fin k → ℝ => x ∘ σ) ⁻¹' yePiece a b m R c δ = yePiece (σ a) (σ b) (σ m) R c δ := by
  ext x
  exact yb_piece_comp σ a b m R c δ x

/-- The integral over a relabelled piece. -/
theorem yb_lintegral_piece_comp {k : ℕ} (σ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) (a b m : Fin k)
    (R c δ : ℝ) (φ : ℝ × ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ x in yePiece (σ a) (σ b) (σ m) R c δ, φ (yeF ε x) =
      ∫⁻ x in yePiece a b m R c δ, φ (yeF (ε ∘ σ) x) := by
  have hmp : MeasurePreserving (ybPermEquiv σ) volume volume := yb_comp_mp σ
  have := hmp.setLIntegral_comp_preimage_emb (ybPermEquiv σ).measurableEmbedding
    (fun y => φ (yeF (ε ∘ σ) y)) (yePiece a b m R c δ)
  rw [← preimage_piece σ a b m R c δ]
  rw [← this]
  refine lintegral_congr (fun x => ?_)
  simp only [ybPermEquiv_apply, yb_yeF_comp]

/-- The volume of a relabelled piece. -/
theorem yb_volume_piece_comp {k : ℕ} (σ : Equiv.Perm (Fin k)) (a b m : Fin k) (R c δ : ℝ) :
    volume (yePiece (σ a) (σ b) (σ m) R c δ) = volume (yePiece a b m R c δ) := by
  have hmp : MeasurePreserving (ybPermEquiv σ) volume volume := yb_comp_mp σ
  rw [← preimage_piece σ a b m R c δ]
  exact hmp.measure_preimage_equiv _

end GwExponent.Algebra
