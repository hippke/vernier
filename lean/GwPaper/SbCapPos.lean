-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbCapMass
import GwPaper.SbCapEnergy

/-!
# SbCapPos: `cap_exists` for `t > 0`

Source: the design notes of part Sb step 4.

## Proof plan
`intro δ hδ`; `M := sbCapM λ t s` (`sbCapM_nonneg`); `obtain ⟨R, hR1, htail⟩ := sbCap_tail hlam ht hs
(half_pos hδ)`; `η := min (t/2) (min 1 (δ / (4 * (M + 1))))` (`0 < η`: `lt_min`, `div_pos`); `η ≤ t/2`
(`min_le_left`), `η ≤ 1` so `t + η ≤ R`. Take `h' := sbCapFun λ t s η R`, `Bh', Bd'` from `sbCapFun_reg`.
Clauses: `sbCapFun_reg`, `sbCapFun_nonneg`, `sbCapFun_le_lmix`, mass from `sbCap_mass` with
`2ηM ≤ δ/2` (`η ≤ δ/(4(M+1))`, `M/(M+1) ≤ 1`: `div_le_one`, `nlinarith`) and `htail`; energy `sbCap_energy`
(`t ≤ R` from `t + η ≤ R`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCap_exists_pos {lam t s : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s)
    (hst : s ≤ sTan lam t) :
    ∀ δ > 0, ∃ (h' : (Fin 4 → ℝ) → ℝ) (Bh' Bd' : ℝ), GWCeiling.Q10.Reg h' Bh' Bd' ∧
      (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ GWCeiling.Q11.Lmix (GwQ7.isoPrior 4 lam) y) ∧
      capH0 lam t s - δ ≤ ∫ z, h' z ∂(GWCeiling.Q10.μn 4) ∧
      ∫ z, ∑ i, GWCeiling.Q10.grad h' z i ^ 2 ∂(GWCeiling.Q10.μn 4) ≤ capE lam t s := by
  intro δ hδ
  have hM : 0 ≤ sbCapM lam t s := sbCapM_nonneg hlam ht hs
  obtain ⟨R, hR1, htail⟩ := sbCap_tail hlam ht hs (half_pos hδ)
  set M := sbCapM lam t s with hMdef
  set η := min (t / 2) (min 1 (δ / (4 * (M + 1)))) with hηdef
  have hpos : (0 : ℝ) < M + 1 := by linarith
  have hη : 0 < η := by
    apply lt_min (half_pos ht)
    apply lt_min one_pos
    exact div_pos hδ (by linarith)
  have hηt : η ≤ t / 2 := min_le_left _ _
  have hηδ : η ≤ δ / (4 * (M + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hη1 : η ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hR : t + η ≤ R := by linarith
  have htR : t ≤ R := by linarith
  have h1 : η * (M + 1) ≤ δ / 4 := by
    calc η * (M + 1) ≤ (δ / (4 * (M + 1))) * (M + 1) :=
          mul_le_mul_of_nonneg_right hηδ hpos.le
      _ = δ / 4 := by field_simp
  have hM2 : 2 * η * M ≤ δ / 2 := by
    have h2 : η * M ≤ η * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    linarith
  refine ⟨sbCapFun lam t s η R, sbCapH lam t s η R (R + 1),
    2 * Real.sqrt (R + 1) * sbCapM lam t s, sbCapFun_reg hlam ht hs hη htR,
    fun x => sbCapFun_nonneg hlam ht hs x,
    fun y => sbCapFun_le_lmix hlam ht hs hst hη y, ?_, sbCap_energy hlam ht hs hη htR⟩
  have hm := sbCap_mass hlam ht hs hη hηt hR
  linarith

end GwPaper.Sg
