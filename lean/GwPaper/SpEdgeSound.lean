-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScTangent
import GwPaper.SpProfSound

/-!
# SpEdgeSound

**Soundness of the physical edge checker.**
Plan: unfold `spCheckEdge`/`spCheckEdgeQ`; trivial branch `Or.inl`; otherwise `Or.inr` with the side conditions
(`Rat.cast_nonneg`, casts), `sp_profOk_sound` for both sides (the existential of `EdgePhysValid`), and
`ScTangent.sc_tanOk1_sound`/`sc_tanOk2_sound` with `H0 = mR mL`, `E = eR sL + sR eL` (`push_cast`).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem spCheckEdgeQ_sound (e : EdgePhysQ) (tR tL : ℚ) (h : spCheckEdgeQ e tR tL = true) : EdgePhysValid e := by
  unfold spCheckEdgeQ at h
  unfold EdgePhysValid
  intro lamR hR lamL hL
  split_ifs at h with h1 h2
  · left
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  · right
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hR', hL'⟩, hT1⟩, hT2⟩ := h
    obtain ⟨H1, hP1, hm1, hs1, he1⟩ := sp_profOk_sound hR' lamR hR
    obtain ⟨H2, hP2, hm2, hs2, he2⟩ := sp_profOk_sound hL' lamL hL
    obtain ⟨m1, m2, s1, s2, e1, e2, p1, p2, c1⟩ := h2
    have hE : (0 : ℚ) ≤ e.eR * e.sL + e.sR * e.eL :=
      add_nonneg (mul_nonneg e1 s2) (mul_nonneg s1 e2)
    have hp0R : (0 : ℝ) < e.p0 := by exact_mod_cast p1
    have hp1R : (e.p0 : ℝ) < 1 := by exact_mod_cast p2
    have t1 := sc_tanOk1_sound p1 p2 c1 hE hT1
    have t2 := sc_tanOk2_sound p1 p2 c1 hE hT2
    refine ⟨by exact_mod_cast m1, by exact_mod_cast m2, by exact_mod_cast s1,
      by exact_mod_cast s2, by exact_mod_cast e1, by exact_mod_cast e2,
      hp0R, hp1R, ⟨H1, H2, hP1, hP2, hm1, hm2, hs1, hs2, he1, he2⟩, ?_⟩
    intro H0 E v₀ v₁ σ
    push_cast at t2
    exact ⟨t1, t2⟩

theorem spCheckEdge_sound (r : SpEdge) (h : spCheckEdge r = true) : EdgePhysValid r.toEdgePhysQ := by
  unfold spCheckEdge at h
  exact spCheckEdgeQ_sound _ _ _ h

end GwPaper.Sp
