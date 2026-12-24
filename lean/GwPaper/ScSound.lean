-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScNumsSound
import GwPaper.ScTangent

/-!
# Sc package `ScSound`: `checkEdge_sound : checkEdge e = true → EdgeValid e`

(Name and type fixed by the design notes; Sd and ScMain use it.)

Source: `ScDefs.lean` (`checkEdge`), SgDefs `EdgeValid`.

## Proof plan
`unfold checkEdge`; `split_ifs with htriv hside`.
* Trivial branch `e.u ≤ 0 ∧ e.u + e.sAct ≤ 0`: `intro lam _; left`; cast (`exact_mod_cast`,
  `Rat.cast_add`).
* Main branch: `hside` gives `0 ≤ lamLo`, `0 < t`, `0 ≤ s`, `0 < p0 < 1`, `0 ≤ cF`; `split` on
  `scEdgeNums e` (the `none` branch gives `false = true`); from `sOk && tanOk1 && tanOk2 = true`
  (`Bool.and_eq_true`) get the three tests. `sc_edgeNums_sound` gives `0 ≤ H0`, `0 ≤ E` and the bounds.
  `intro lam hlam; right; refine ⟨H0, E, ...⟩` with every clause: casts of the side conditions,
  `(e.t : ℝ) = 0 → _` absurd from `0 < t`, `s ≤ sTan` (from `sOk`), the two bounds, and the `let` block
  (`simp only []`/`show`) from `sc_tanOk1_sound`, `sc_tanOk2_sound` (with `Rat.cast_nonneg` for `E ≥ 0`).
-/

open Real

namespace GwPaper.Sg

theorem checkEdge_sound (e : EdgeQ) : checkEdge e = true → EdgeValid e := by
  intro h
  unfold checkEdge at h
  split_ifs at h with htriv hside
  · intro lam _
    left
    obtain ⟨h1, h2⟩ := htriv
    refine ⟨by exact_mod_cast h1, ?_⟩
    have : ((e.u + e.sAct : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h2
    simpa [Rat.cast_add] using this
  · obtain ⟨hlo, ht, hs, hp0, hp1, hcF⟩ := hside
    revert h
    cases hnums : scEdgeNums e with
    | none => intro h; exact absurd h (by simp)
    | some r =>
      obtain ⟨H0, E, b⟩ := r
      intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hb, h1⟩, h2⟩ := h
      obtain ⟨hH0, hE, hmain⟩ := sc_edgeNums_sound hnums hlo ht hs
      intro lam hlam
      right
      obtain ⟨hcap, hcapE, hsb⟩ := hmain lam hlam
      have hp0r : (0 : ℝ) < e.p0 := by exact_mod_cast hp0
      have hp1r : (e.p0 : ℝ) < 1 := by exact_mod_cast hp1
      have htr : (0 : ℝ) < e.t := by exact_mod_cast ht
      have hsr : (0 : ℝ) ≤ e.s := by exact_mod_cast hs
      have hEr : (0 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
      have hH0r : (0 : ℝ) ≤ (H0 : ℝ) := by exact_mod_cast hH0
      refine ⟨(H0 : ℝ), (E : ℝ), hH0r, hEr, hp0r, hp1r, htr.le, hsr,
        fun h0 => absurd h0 htr.ne', hsb hb, hcap, hcapE, ?_⟩
      exact ⟨sc_tanOk1_sound hp0 hp1 hcF hE h1, sc_tanOk2_sound hp0 hp1 hcF hE h2⟩

end GwPaper.Sg
