-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): volumes of boxes and of disjoint unions of small cubes

Difficulty: medium.

Statements.
* `volume_box3`: `vol (∏_d [a_d, a_d + w_d)) = ∏_d ofReal (w_d)` (`Real.volume_pi_Ico`, `add_sub_cancel_left`).
* `volume_cube3`: `vol (cube3 h p) = ofReal ((h/2)^3)` for `h ≥ 0` (`Real.volume_pi_Ico`,
  `Fin.prod_univ_three`, `ENNReal.ofReal_mul`, `(p + h/4) - (p - h/4) = h/2`).
* `cube3_disjoint`: if `h ≤ |p k - q k|` for some `k` then `cube3 h p` and `cube3 h q` are disjoint
  (`Set.disjoint_left`, `Set.mem_univ_pi`, the `k`-th intervals `[p_k ± h/4)` and `[q_k ± h/4)` are
  disjoint since `|p_k - q_k| ≥ h > h/2`; `abs_le`, `linarith`).
* `measurableSet_union_cubes`: finite union of measurable boxes (`Finset.measurableSet_biUnion`,
  `MeasurableSet.univ_pi`, `measurableSet_Ico`).
* `volume_union_cubes`: for an `h`-separated finite set `P` (`h > 0`):
  `vol (⋃ p ∈ P, cube3 h p) = |P| · ofReal ((h/2)^3)` (`MeasureTheory.measure_biUnion_finset`
  with pairwise disjointness from `cube3_disjoint`, then `Finset.sum_const`, `nsmul_eq_mul`).
-/

open MeasureTheory

namespace GwExponent.Algebra

theorem volume_box3 (a w : Fin 3 → ℝ) :
    volume (Set.pi Set.univ fun d => Set.Ico (a d) (a d + w d)) = ∏ d, ENNReal.ofReal (w d) := by
  rw [Real.volume_pi_Ico]
  simp only [add_sub_cancel_left]

/-- A cube of side `h/2` is a product of three half-open intervals (unfolded form). -/
private lemma measurableSet_cube3 (h : ℝ) (p : Fin 3 → ℝ) : MeasurableSet (cube3 h p) := by
  unfold cube3
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cube3 (h : ℝ) (hh : 0 ≤ h) (p : Fin 3 → ℝ) :
    volume (cube3 h p) = ENNReal.ofReal ((h / 2) ^ 3) := by
  unfold cube3
  have key : ∀ k, (p k + h / 4) - (p k - h / 4) = h / 2 := fun k => by ring
  have hq : 0 ≤ h / 2 := by linarith
  have hq2 : 0 ≤ h / 2 * (h / 2) := mul_nonneg hq hq
  rw [Real.volume_pi_Ico, Fin.prod_univ_three]
  simp only [key]
  rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul hq2]
  congr 1
  ring

/-- Two cubes are disjoint once the centres differ by at least `h` in one coordinate. -/
theorem cube3_disjoint {h : ℝ} (hh : 0 < h) {p q : Fin 3 → ℝ} (hpq : ∃ k, h ≤ |p k - q k|) :
    Disjoint (cube3 h p) (cube3 h q) := by
  obtain ⟨k, hk⟩ := hpq
  rw [Set.disjoint_left]
  intro x hxp hxq
  unfold cube3 at hxp hxq
  have h1 := Set.mem_univ_pi.mp hxp k
  have h2 := Set.mem_univ_pi.mp hxq k
  simp only [Set.mem_Ico] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rcases abs_cases (p k - q k) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
    (rw [habs] at hk; linarith)

theorem measurableSet_union_cubes (h : ℝ) (P : Finset (Fin 3 → ℝ)) :
    MeasurableSet (⋃ p ∈ P, cube3 h p) := by
  exact Finset.measurableSet_biUnion P fun p _ => measurableSet_cube3 h p

theorem volume_union_cubes {h : ℝ} (hh : 0 < h) (P : Finset (Fin 3 → ℝ))
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃ k, h ≤ |p k - q k|) :
    volume (⋃ p ∈ P, cube3 h p) = (P.card : ENNReal) * ENNReal.ofReal ((h / 2) ^ 3) := by
  have hd : Set.PairwiseDisjoint (↑P : Set (Fin 3 → ℝ)) (cube3 h) := by
    intro p hp q hq hpq
    exact cube3_disjoint hh (hsep p hp q hq hpq)
  have hm : ∀ p ∈ P, MeasurableSet (cube3 h p) := fun p _ => measurableSet_cube3 h p
  rw [measure_biUnion_finset hd hm, Finset.sum_congr rfl fun p _ => volume_cube3 h hh.le p,
    Finset.sum_const, nsmul_eq_mul]

end GwExponent.Algebra
