-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbMain
import GwPaper.SfBin

/-!
# Sf package `SfCap`: the δ-family of caps below the checkpoint likelihood

Part Sf. Used by `SfAct`.

The `hact` clause of the region theorem needs, for every `δ > 0`, a regular nonnegative `h'` below
`Lmix ((depthPrior νGW D c).map (Ack mb))` with Gaussian mass `≥ H0 - δ` and gradient energy `≤ E`.
With `λ = lamGW mb D c`: the checkpoint prior is `isoPrior 4 λ` (`priorGW_map_Ack`, Sa; note
`priorGW D c` is by definition `GWCeiling.Q12.depthPrior νGW D c`), and `cap_exists` (Sb) gives the
family with mass `≥ capH0 λ t s - δ ≥ H0 - δ` and energy `≤ capE λ t s ≤ E`.

## Proof plan
`intro δ hδ`;
`obtain ⟨h', Bh, Bd, hR, hnn, hle, hmass, hen⟩ :=
   cap_exists (sf_lamGW_nonneg mb D c) ht hs ht0 hst δ hδ`;
`have hmap : (GWCeiling.Q12.depthPrior νGW D c).map (Ack mb) = GwQ7.isoPrior 4 (lamGW mb D c) :=
   priorGW_map_Ack mb hD c` (definitional unfolding of `priorGW`: `exact`, or `show` first);
`refine ⟨h', Bh, Bd, hR, hnn, ?_, by linarith, hen.trans hE⟩`; `rw [hmap]; exact hle`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sf_cap_family (mb : ℕ) {D : ℝ} (hD : 0 < D) (c : ℝ) {t s H0 E : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (ht0 : t = 0 → s = 0) (hst : s ≤ sTan (lamGW mb D c) t)
    (hH0 : H0 ≤ capH0 (lamGW mb D c) t s) (hE : capE (lamGW mb D c) t s ≤ E) :
    ∀ δ > 0, ∃ (h' : (Fin 4 → ℝ) → ℝ) (Bh' Bd' : ℝ), GWCeiling.Q10.Reg h' Bh' Bd' ∧
      (∀ x, 0 ≤ h' x) ∧
      (∀ y, h' y ≤ GWCeiling.Q11.Lmix ((GWCeiling.Q12.depthPrior νGW D c).map (Ack mb)) y) ∧
      H0 - δ ≤ ∫ z, h' z ∂(GWCeiling.Q10.μn 4) ∧
      ∫ z, ∑ i, GWCeiling.Q10.grad h' z i ^ 2 ∂(GWCeiling.Q10.μn 4) ≤ E := by
  intro δ hδ
  obtain ⟨h', Bh, Bd, hR, hnn, hle, hmass, hen⟩ :=
    cap_exists (sf_lamGW_nonneg mb D c) ht hs ht0 hst δ hδ
  have hmap : (GWCeiling.Q12.depthPrior νGW D c).map (Ack mb) =
      GwQ7.isoPrior 4 (lamGW mb D c) :=
    priorGW_map_Ack mb hD c
  refine ⟨h', Bh, Bd, hR, hnn, ?_, by linarith, hen.trans hE⟩
  rw [hmap]
  exact hle

end GwPaper.Sg
