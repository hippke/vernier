-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): number of admissible gap vectors

Difficulty: medium.

Statement: `|{g ∈ [0, 2^{i+1})⁴ : GapOK i j g}| ≤ 4 · 2^{i+1} · 8^{j+1}`.

Plan: the set is contained in `⋃_{q : Fin 4} B_q`, `B_q = piFinset (fun s => if s = q then
range (2^{i+1}) else range (2^{j+1}))` (if no gap is large take any `q`; if gap `q` is large, all
others are small by `GapOK`; but note `2^{j+1}` may exceed `2^{i+1}`: membership only needs
`g s < 2^{j+1}` for `s ≠ q`, which `GapOK` gives directly or, when no gap is large, trivially).
`Finset.card_biUnion_le`, `Fintype.card_piFinset`, `Fin.prod_univ_four`, then
`|B_q| = 2^{i+1} (2^{j+1})³ = 2^{i+1} 8^{j+1}` (`pow_mul`, `mul_pow`; `8 = 2^3`).
-/

open Finset

namespace GwExponent.Algebra

/-- The box `B_q`: gap `q` ranges over `[0, 2^{i+1})`, the other three gaps over `[0, 2^{j+1})`. -/
private def gapBox (i j : ℕ) (q : Fin 4) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun s : Fin 4 => if s = q then range (2 ^ (i + 1)) else range (2 ^ (j + 1))

/-- Size of `B_q`: `2^{i+1} · (2^{j+1})^3`. -/
private lemma card_gapBox (i j : ℕ) (q : Fin 4) :
    (gapBox i j q).card = 2 ^ (i + 1) * (2 ^ (j + 1)) ^ 3 := by
  unfold gapBox
  rw [Fintype.card_piFinset]
  fin_cases q <;> simp [Fin.prod_univ_four, card_range] <;> ring

/-- `(2^{j+1})^3 = 8^{j+1}`. -/
private lemma pow_two_cube (j : ℕ) : (2 ^ (j + 1)) ^ 3 = 8 ^ (j + 1) := by
  rw [← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm]

/-- If `GapOK` holds, some gap `q` is such that all the other gaps are below `2^{j+1}`. -/
private lemma exists_small_others (i j : ℕ) (g : Fin 4 → ℕ) (hok : GapOK i j g) :
    ∃ q : Fin 4, ∀ s, s ≠ q → g s < 2 ^ (j + 1) := by
  by_contra h
  push Not at h
  obtain ⟨s, hs, hgs⟩ := h 0
  obtain ⟨t, ht, hgt⟩ := h s
  rcases hok.2 s t (Ne.symm ht) with h1 | h1
  · exact absurd h1 (not_lt.mpr hgs)
  · exact absurd h1 (not_lt.mpr hgt)

theorem gapset_card (i j : ℕ) :
    ((Fintype.piFinset fun _ : Fin 4 => range (2 ^ (i + 1))).filter fun g => GapOK i j g).card
      ≤ 4 * 2 ^ (i + 1) * 8 ^ (j + 1) := by
  have hsub : (Fintype.piFinset fun _ : Fin 4 => range (2 ^ (i + 1))).filter (fun g => GapOK i j g)
      ⊆ (Finset.univ : Finset (Fin 4)).biUnion (gapBox i j) := by
    intro g hg
    rw [mem_filter, Fintype.mem_piFinset] at hg
    obtain ⟨_, hok⟩ := hg
    obtain ⟨q, hq⟩ := exists_small_others i j g hok
    rw [mem_biUnion]
    refine ⟨q, mem_univ _, ?_⟩
    unfold gapBox
    rw [Fintype.mem_piFinset]
    intro s
    by_cases hs : s = q
    · subst hs
      simpa using hok.1 s
    · simpa [hs] using hq s hs
  calc _ ≤ ((Finset.univ : Finset (Fin 4)).biUnion (gapBox i j)).card := card_le_card hsub
    _ ≤ ∑ q : Fin 4, (gapBox i j q).card := card_biUnion_le
    _ = 4 * 2 ^ (i + 1) * 8 ^ (j + 1) := by
      simp only [card_gapBox, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        pow_two_cube]
      ring

end GwExponent.Algebra
