-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnDefs

/-!
# PnFlip: coordinate sign flips preserve `gaussPi k`; shifted measures of flip-invariant events

Statements.
* `pn_flip_measurePreserving`: for `ε_j ∈ {1, -1}`, `x ↦ (ε_j x_j)_j` preserves `gaussPi k`.
* `pn_shift_flip_eq`: if `E` is measurable and flip-invariant, `gaussPi{x | x + εa ∈ E} = gaussPi{x | x + a ∈ E}`
  (`(ε a)_j = ε_j a_j`): the power of a flip-invariant test does not see the signs of the signal components.

Proof plan.
* `pn_flip_measurePreserving`: `unfold gaussPi`; `MeasureTheory.measurePreserving_pi (fun _ => gaussianReal 0 1)
  (fun _ => gaussianReal 0 1) (f := fun j t => ε j * t)` (SigmaFinite instance automatic); for each `j`, `rcases hε j with h | h`:
  `ε j = 1`: `simp only [h, one_mul]`, `MeasurePreserving.id`; `ε j = -1`: `simp only [h, neg_one_mul]`,
  `⟨measurable_neg, by simpa using (gaussianReal_map_neg (μ := 0) (v := 1))⟩` (`ProbabilityTheory.gaussianReal_map_neg :
  (gaussianReal μ v).map (fun x ↦ -x) = gaussianReal (-μ) v`, and `-0 = 0`).
* `pn_shift_flip_eq`: let `F x := fun j => ε j * x j`. Set identity
  `{x | x + (fun j => ε j * a j) ∈ E} = F ⁻¹' {x | x + a ∈ E}`: for `x`, `F x + a ∈ E ↔ (fun j => ε j * (F x + a) j) ∈ E`
  (`hinv ε hε`, symm) and `ε j * (ε j * x j + a j) = x j + ε j * a j` because `ε j * ε j = 1` (case split on `hε j`,
  `ring`/`norm_num`); `Set.ext`, `funext`. Then `(pn_flip_measurePreserving ε hε).measure_preimage` with
  `NullMeasurableSet` from `(hE.preimage (measurable_id.add_const a)).nullMeasurableSet`
  (`{x | x + a ∈ E} = (· + a) ⁻¹' E`; `measurable_add_const`).

Helper lemmas: `private` or prefix `pnFlip_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_flip_measurePreserving {k : ℕ} (ε : Fin k → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    MeasurePreserving (fun x : Fin k → ℝ => fun j => ε j * x j) (gaussPi k) (gaussPi k) := by
  unfold gaussPi
  have hf : ∀ j : Fin k, MeasurePreserving (fun t : ℝ => ε j * t)
      (gaussianReal 0 1) (gaussianReal 0 1) := by
    intro j
    rcases hε j with h | h
    · simp only [h, one_mul]
      exact MeasurePreserving.id _
    · simp only [h, neg_one_mul]
      refine ⟨measurable_neg, ?_⟩
      simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  exact MeasureTheory.measurePreserving_pi (fun _ : Fin k => gaussianReal 0 1)
    (fun _ : Fin k => gaussianReal 0 1) (f := fun j t => ε j * t) hf

theorem pn_shift_flip_eq {k : ℕ} (ε : Fin k → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) (a : Fin k → ℝ)
    (E : Set (Fin k → ℝ)) (hE : MeasurableSet E) (hinv : IsFlipInv E) :
    gaussPi k {x | x + (fun j => ε j * a j) ∈ E} = gaussPi k {x | x + a ∈ E} := by
  have hset : {x : Fin k → ℝ | x + (fun j => ε j * a j) ∈ E} =
      (fun x : Fin k → ℝ => fun j => ε j * x j) ⁻¹' {x | x + a ∈ E} := by
    ext x
    have key : (fun j => ε j * (x + fun j => ε j * a j) j) = (fun j => ε j * x j) + a := by
      funext j
      simp only [Pi.add_apply]
      rcases hε j with h | h <;> rw [h] <;> ring
    show x + (fun j => ε j * a j) ∈ E ↔ (fun j => ε j * x j) + a ∈ E
    rw [← key]
    exact (hinv ε hε _).symm
  have hS : NullMeasurableSet {x : Fin k → ℝ | x + a ∈ E} (gaussPi k) :=
    (MeasurableSet.preimage hE (measurable_add_const a)).nullMeasurableSet
  rw [hset]
  exact (pn_flip_measurePreserving ε hε).measure_preimage hS

end GwPaper.Pm
