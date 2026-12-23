-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Gaps

/-!
# Box8 (part C): the five other entries of a typed tuple form an admissible 5-tuple

Difficulty: medium.

Statements.
* `oth_strictMono`: `oth p` is strictly increasing (unfold `oth`, `split_ifs`, `Fin.lt_def`, `omega`).
* `oth_ne`: `oth p s ∉ {0, 7, p}` (same).
* `pdist_zero_seven`: `pdist l 0 = 0`, `pdist l 7 = 0` (`pdist`, `Nat.sub_self`, `min_eq`).
* `proj_mem_oset5`: `l ∈ tset8 n e c w p i j → l ∘ oth p ∈ oset5 n i j`.

Plan for `proj_mem_oset5`: unpack `tset8` (`Finset.mem_filter`, `Fintype.mem_piFinset`). The 5-tuple
`x = l ∘ oth p` is sorted (monotone `l`, `Fin.monotone_iff_le_succ`, and `oth_strictMono.monotone`),
entries `< n`. Apply `gapOK_of_near` with `u = l 0`, `v = l 7`: `u ≤ x 0` and `x 4 ≤ v` by
monotonicity; `v - u < 2^{i+1}` from `Typ8`; nearness from `pdist l (oth p s) ≤ pdist l p < 2^{j+1}`
and `pdist = min (·) (·)` (`min_lt_iff`).
-/

open Finset

namespace GwExponent.Algebra

/-- `oth p` is strictly increasing: it skips the value `p` and is an increasing enumeration. -/
theorem oth_strictMono (p : Fin 8) : StrictMono (oth p) := by
  intro a b hab
  have hab' := Fin.lt_def.mp hab
  unfold oth
  split_ifs <;> simp only [Fin.lt_def] <;> omega

/-- The five "other" positions avoid the two extremes `0`, `7` and the pivot `p`. -/
theorem oth_ne (p : Fin 8) (s : Fin 5) : oth p s ≠ 0 ∧ oth p s ≠ 7 ∧ oth p s ≠ p := by
  have hs := s.isLt
  unfold oth
  split_ifs with h <;> simp only [ne_eq, Fin.ext_iff] <;>
    refine ⟨?_, ?_, ?_⟩ <;> (try simp only [Fin.val_zero]) <;> omega

/-- The two extremes have pdist zero. -/
theorem pdist_zero_seven (l : Fin 8 → ℕ) : pdist l 0 = 0 ∧ pdist l 7 = 0 := by
  constructor
  · simp [pdist]
  · simp [pdist]

/-- Projection of a typed tuple onto the five other positions is an admissible 5-tuple. -/
theorem proj_mem_oset5 {n : ℕ} {e : Fin 8 → Bool} {c w : Fin 3 → ℝ} {p : Fin 8} {i j : ℕ}
    {l : Fin 8 → ℕ} (hl : l ∈ tset8 n e c w p i j) : l ∘ oth p ∈ oset5 n i j := by
  rw [tset8, Finset.mem_filter] at hl
  obtain ⟨hgrid, hsort, -, htyp⟩ := hl
  obtain ⟨-, hdiam, -, hpd, hmax⟩ := htyp
  have hg : ∀ k, l k < n := fun k => Finset.mem_range.mp (Fintype.mem_piFinset.mp hgrid k)
  have hmono : Monotone l := Fin.monotone_iff_le_succ.mpr hsort
  have hS : Sorted5 (l ∘ oth p) := by
    intro s
    exact hmono (oth_strictMono p (Fin.castSucc_lt_succ (i := s))).le
  have hu : l 0 ≤ (l ∘ oth p) 0 := hmono (Fin.zero_le _)
  have hv : (l ∘ oth p) 4 ≤ l 7 := by
    apply hmono
    show oth p 4 ≤ 7
    exact Fin.le_def.mpr (Nat.le_of_lt_succ (oth p 4).isLt)
  have hvu : l 7 - l 0 < 2 ^ (i + 1) := hdiam
  have hnear : ∀ s, (l ∘ oth p) s - l 0 < 2 ^ (j + 1) ∨ l 7 - (l ∘ oth p) s < 2 ^ (j + 1) := by
    intro s
    have h1 : pdist l (oth p s) < 2 ^ (j + 1) := lt_of_le_of_lt (hmax (oth p s)) hpd
    unfold pdist at h1
    rcases min_lt_iff.mp h1 with h | h
    · exact Or.inl h
    · exact Or.inr h
  unfold oset5
  rw [Finset.mem_filter]
  refine ⟨?_, hS, gapOK_of_near i j (l ∘ oth p) (l 0) (l 7) hS hu hv hvu hnear⟩
  unfold grid5
  rw [Fintype.mem_piFinset]
  intro s
  exact Finset.mem_range.mpr (hg _)

end GwExponent.Algebra
