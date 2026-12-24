-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpCapProf2
import GwPaper.SpCapMass
import GwPaper.SpCapSq
import GwPaper.SpCapEn

/-!
# SpCapExists

**The d = 2 cap family** (analogue of Sb's `cap_exists`).
Plan: `η = min (t/2) (δ / (2 (ℓ₂'(t) + 1)))`; `H = spCapH λ t η`; `SpCapProf2`, `SpCapMass` (`2 η ℓ₂'(t) ≤ δ`),
`SpCapSq`, `SpCapEn`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_cap_exists {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    ∀ δ > 0, ∃ H : ℝ → ℝ, Prof2 lam H ∧ spMassIdeal lam t - δ ≤ mass2 H ∧ sq2 H ≤ spSqIdeal lam t ∧
      en2 H ≤ spEnIdeal lam t := by
  intro δ hδ
  have hD0 : 0 ≤ spEll2D lam t := sp_ell2D_nonneg hlam ht.le
  have hden : 0 < 2 * (spEll2D lam t + 1) := by linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (t / 2) (δ / (2 * (spEll2D lam t + 1))) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min (half_pos ht) (div_pos hδ hden)
  have hηt : η ≤ t / 2 := by
    rw [hηdef]
    exact min_le_left _ _
  have hηD : η ≤ δ / (2 * (spEll2D lam t + 1)) := by
    rw [hηdef]
    exact min_le_right _ _
  have h1 : η * (2 * (spEll2D lam t + 1)) ≤ δ := (le_div_iff₀ hden).1 hηD
  have h2 : 2 * η * spEll2D lam t ≤ δ := by
    have h3 : 2 * η * spEll2D lam t = η * (2 * (spEll2D lam t + 1)) - 2 * η := by ring
    linarith
  refine ⟨spCapH lam t η, sp_capH_prof2 hlam ht hη, ?_, sp_capH_sq hlam ht hη, sp_capH_en hlam ht hη⟩
  have hm := sp_capH_mass hlam ht hη hηt
  linarith

end GwPaper.Sp
