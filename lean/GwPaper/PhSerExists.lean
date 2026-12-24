-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhCubeDist

/-!
# Ph: the serial floor is attained up to constants (non-vacuity and tightness of `SerRead`)

Statement: for every `M` there is a serial reader `R : SerRead P M` (values in the cube layout, processor at the
origin, reads back to back) with `R.T ≤ M · 2√3 a (M^{1/3} + 1) / c`. Together with `ser_read_floor` the serial
light-travel time for `M` reads is `Θ(M^{4/3})`.

Source: the physical-limits notes sect. 2.2 item 4 / sect. 2.3.

Proof plan (~150 lines):
* `site i := embedZ P.a (cubePt (cubeSide M) i)` (separated: `cube_separated`), `proc := origin3`,
  `rt i := 2 * dist3 (site i) origin3 / P.c ≥ 0`,
  `issue k := ∑ j ∈ Finset.univ.filter (fun j => j < k), rt j`, `reply k := issue k + rt k`, `T := ∑ j, rt j`.
* `hT`, `h0`: sums of non-negative terms (`Finset.sum_nonneg`, `dist3_nonneg`). `roundtrip`: equality.
* `sequential i j (h : i < j)`: `reply i = ∑_{j' < i} rt + rt i = ∑_{j' ≤ i} rt ≤ ∑_{j' < j} rt = issue j`
  (`Finset.sum_filter_add_sum_filter_not`/`Finset.sum_insert` with `filter (· ≤ i) = insert i (filter (· < i))`,
  then `Finset.sum_le_sum_of_subset_of_nonneg` since `{j' ≤ i} ⊆ {j' < j}`).
* `done k`: `reply k = ∑_{j ≤ k} rt ≤ ∑ j, rt` (`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.filter_subset`).
* Bound: `T = ∑ rt j ≤ M · (2 √3 a (M^{1/3}+1) / c)` by `cube_dist_origin` termwise and `Finset.sum_const`.
-/

noncomputable section

open scoped BigOperators

namespace GwPaper.Ph

theorem ser_read_exists (P : Phys) (M : ℕ) :
    ∃ R : SerRead P M, R.T ≤ M * (2 * Real.sqrt 3 * P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c) := by
  classical
  set site : Fin M → P3 := fun i => embedZ P.a (cubePt (cubeSide M) i) with hsite
  set rt : Fin M → ℝ := fun i => 2 * dist3 (site i) origin3 / P.c with hrt
  have hrt0 : ∀ i, 0 ≤ rt i := fun i =>
    div_nonneg (mul_nonneg (by norm_num) (dist3_nonneg _ _)) P.hc.le
  set issue : Fin M → ℝ := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < k), rt j with hissue
  have hins : ∀ k : Fin M, issue k + rt k =
      ∑ j ∈ insert k (Finset.univ.filter (fun j : Fin M => j < k)), rt j := by
    intro k
    rw [Finset.sum_insert (by simp)]
    ring
  have hTnn : 0 ≤ ∑ j, rt j := Finset.sum_nonneg (fun j _ => hrt0 j)
  refine ⟨{ site := site, sep := cube_separated P M, proc := origin3, issue := issue,
            reply := fun k => issue k + rt k, T := ∑ j, rt j, hT := hTnn,
            h0 := fun i => Finset.sum_nonneg (fun j _ => hrt0 j),
            roundtrip := fun i => le_of_eq (by simp only [hrt]),
            sequential := ?_, done := ?_ }, ?_⟩
  · intro i j hij
    show issue i + rt i ≤ issue j
    rw [hins i]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_insert] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | hx
      · exact hij
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.trans hij
    · intro x _ _
      exact hrt0 x
  · intro k
    show issue k + rt k ≤ ∑ j, rt j
    rw [hins k]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hrt0 x)
  · show ∑ j, rt j ≤ _
    have hterm : ∀ j : Fin M, rt j ≤ 2 * Real.sqrt 3 * P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c := by
      intro j
      have h1 := cube_dist_origin P M j
      have h2 : 2 * dist3 (site j) origin3 ≤ 2 * Real.sqrt 3 * P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) + 1) := by
        have : dist3 (site j) origin3 ≤ Real.sqrt 3 * P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) + 1) := h1
        linarith
      exact div_le_div_of_nonneg_right h2 P.hc.le
    calc ∑ j, rt j ≤ ∑ _j : Fin M, 2 * Real.sqrt 3 * P.a * ((M : ℝ) ^ ((1 : ℝ) / 3) + 1) / P.c :=
          Finset.sum_le_sum (fun j _ => hterm j)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end GwPaper.Ph
