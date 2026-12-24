-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IdSize
import GwPaper.IdSigDet

/-!
# IdBracket (sub-part Id, group Ik): generic bracket of the max-statistic depth `maxDepth`

`maxDepth n α x = sSup S`, `S = {D | 0 < D ∧ ∃ t, 0 ≤ t ∧ maxSize n t ≤ α ∧ x ≤ sigDet D t}`.
If a threshold `t_hi` of size `≤ α` detects a fraction `≥ x` at `D_lo`, and a threshold `t_lo` of size `> α`
detects `< x` at `D_hi`, then `D_lo ≤ maxDepth n α x ≤ D_hi`.

## Proof plan
* `hmem : D_lo ∈ S := ⟨hDlo, t_hi, hthi, hsize_hi, hdet_lo⟩`.
* `hub : ∀ D ∈ S, D ≤ D_hi`: take `⟨hD0, t, ht0, hts, hxt⟩`; `by_contra hlt; push_neg at hlt` (`D_hi < D`).
  First `t_lo ≤ t`: otherwise `t < t_lo` and `id_maxSize_antitoneOn n ht0 htlo (le_of_lt _)` gives
  `maxSize n t_lo ≤ maxSize n t ≤ α < maxSize n t_lo`. Then
  `sigDet D t ≤ sigDet D_hi t_lo` (`id_sigDet_anti hDhi hlt.le htlo h`) `< x ≤ sigDet D t`: contradiction (`linarith`).
* `le_csSup ⟨D_hi, hub⟩ hmem` and `csSup_le ⟨D_lo, hmem⟩ hub` (`maxDepth` unfolds to `sSup S`; `unfold maxDepth`).
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Ik

/-- **Bracket lemma for the max-statistic depth.** -/
theorem id_bracket {n : ℕ} {α x D_lo D_hi t_hi t_lo : ℝ} (hDlo : 0 < D_lo) (hDhi : 0 < D_hi)
    (hthi : 0 ≤ t_hi) (hsize_hi : maxSize n t_hi ≤ α) (hdet_lo : x ≤ sigDet D_lo t_hi)
    (htlo : 0 ≤ t_lo) (hsize_lo : α < maxSize n t_lo) (hdet_hi : sigDet D_hi t_lo < x) :
    D_lo ≤ maxDepth n α x ∧ maxDepth n α x ≤ D_hi := by
  have hmem : D_lo ∈ {D : ℝ | 0 < D ∧ ∃ t : ℝ, 0 ≤ t ∧ maxSize n t ≤ α ∧ x ≤ sigDet D t} :=
    ⟨hDlo, t_hi, hthi, hsize_hi, hdet_lo⟩
  have hub : ∀ D ∈ {D : ℝ | 0 < D ∧ ∃ t : ℝ, 0 ≤ t ∧ maxSize n t ≤ α ∧ x ≤ sigDet D t}, D ≤ D_hi := by
    rintro D ⟨hD0, t, ht0, hts, hxt⟩
    by_contra hlt
    push_neg at hlt
    have h1 : t_lo ≤ t := by
      by_contra h
      push_neg at h
      have := id_maxSize_antitoneOn n (Set.mem_Ici.2 ht0) (Set.mem_Ici.2 htlo) h.le
      linarith
    have h2 := id_sigDet_anti hDhi hlt.le htlo h1
    linarith
  unfold maxDepth
  exact ⟨le_csSup ⟨D_hi, hub⟩ hmem, csSup_le ⟨D_lo, hmem⟩ hub⟩

end GwPaper.Ik
