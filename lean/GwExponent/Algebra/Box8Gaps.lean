-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): the gap lemma for the five other entries

Difficulty: medium.

Statement: let `x` be a sorted 5-tuple inside `[u, v]` with `v - u < 2^{i+1}`, each entry within
`2^{j+1}` of `u` or of `v` (`x s - u < 2^{j+1}` or `v - x s < 2^{j+1}`). Then all gaps are
`< 2^{i+1}` and at most one gap is `≥ 2^{j+1}` (`GapOK i j (gap5 x)`).

Proof plan.
* A gap `x_{s+1} - x_s ≤ x 4 - x 0 ≤ v - u` (sortedness: `x 0 ≤ x s`, `x (s+1) ≤ x 4`; prove the
  needed chain inequalities by `fin_cases` + `omega`, or via `Fin.monotone_iff_le_succ`).
* Two large gaps `s < t`: `x_{s+1} ≥ x_s + 2^{j+1} ≥ u + 2^{j+1}`, so `x_{s+1}` is not near `u`, hence
  `v - x_{s+1} < 2^{j+1}`; then `x_{t+1} ≥ x_t + 2^{j+1} ≥ x_{s+1} + 2^{j+1} > v ≥ x 4`, contradiction.
  For `s > t` swap. Everything is `ℕ` arithmetic: `fin_cases s <;> fin_cases t` and `omega` with
  the sortedness facts specialised (`gap5`, `Fin.succ`, `Fin.castSucc` simp lemmas).
-/

open Finset

namespace GwExponent.Algebra

/-- Two large gaps are impossible: if `s < t` and both gaps are `≥ 2^{j+1}`, then the point
`x (s+1)` is at distance `≥ 2^{j+1}` from `u` (since `x s ≥ u`), hence within `2^{j+1}` of `v`;
but `x (t+1) ≥ x (s+1) + 2^{j+1}` and `x (t+1) ≤ v`, a contradiction. -/
private theorem box8gap_pair (j : ℕ) (x : Fin 5 → ℕ) (u v : ℕ) (hs : Sorted5 x) (hu : u ≤ x 0)
    (hv : x 4 ≤ v)
    (hnear : ∀ s, x s - u < 2 ^ (j + 1) ∨ v - x s < 2 ^ (j + 1))
    (s t : Fin 4) (hst : s < t)
    (hgs : 2 ^ (j + 1) ≤ gap5 x s) (hgt : 2 ^ (j + 1) ≤ gap5 x t) : False := by
  have hmono : Monotone x := Fin.monotone_iff_le_succ.mpr hs
  have hx0 : ∀ a, x 0 ≤ x a := fun a => hmono (Fin.zero_le a)
  have hx4 : ∀ a, x a ≤ x 4 := fun a => hmono (Fin.le_last a)
  have hsucc : x s.succ ≤ x t.castSucc :=
    hmono (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hst))
  unfold gap5 at hgs hgt
  have hA := hx0 s.castSucc
  have hB := hx4 t.succ
  have hC := hnear s.succ
  have hE := hs s
  have hF := hs t
  omega

/-- Gap lemma: under the hypotheses, all four gaps of the 5-tuple are `< 2^{i+1}` and at most one
gap is `≥ 2^{j+1}`. -/
theorem gapOK_of_near (i j : ℕ) (x : Fin 5 → ℕ) (u v : ℕ) (hs : Sorted5 x) (hu : u ≤ x 0)
    (hv : x 4 ≤ v) (hvu : v - u < 2 ^ (i + 1))
    (hnear : ∀ s, x s - u < 2 ^ (j + 1) ∨ v - x s < 2 ^ (j + 1)) :
    GapOK i j (gap5 x) := by
  have hmono : Monotone x := Fin.monotone_iff_le_succ.mpr hs
  have hx0 : ∀ a, x 0 ≤ x a := fun a => hmono (Fin.zero_le a)
  have hx4 : ∀ a, x a ≤ x 4 := fun a => hmono (Fin.le_last a)
  refine ⟨fun s => ?_, fun s t hst => ?_⟩
  · have h1 := hx0 s.castSucc
    have h2 := hx4 s.succ
    unfold gap5
    omega
  · by_contra hcon
    simp only [not_or, not_lt] at hcon
    rcases lt_or_gt_of_ne hst with h | h
    · exact box8gap_pair j x u v hs hu hv hnear s t h hcon.1 hcon.2
    · exact box8gap_pair j x u v hs hu hv hnear t s h hcon.2 hcon.1

end GwExponent.Algebra
