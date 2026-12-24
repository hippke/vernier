-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaKvol

/-!
# Ca: finite-range measurable approximations of the identity on `Kbox`

**Plan.** `Kbox` is compact (`ca_Kbox_compact`), so for `δ = 1/(n+1)` there is a finite set `t ⊆ Kbox` with
`Kbox ⊆ ⋃_{p∈t} ball p δ` (`IsCompact.finite_cover_balls`, centres in `Kbox`). Enumerate `t = {p_1..p_r}`
(`Finset.equivFin`) and let `g θ = p_k` for the first `k` with `θ ∈ ball p_k δ`, `g θ = θ₀` (a fixed point of `Kbox`,
e.g. `![20, 0, 0]`) if there is none (`Nat.find` or a `Fin`-indexed if-cascade); preimages are finite Boolean
combinations of balls, so `g` is measurable (`Measurable.piecewise`/`measurable_of_finite_range`-type:
`measurable_to_countable'` with measurable fibres). About 80 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

open scoped Classical in
private theorem ca_grid_meas (δ : ℝ) (θ₀ : Θ) (l : List Θ) :
    Measurable (fun θ : Θ => (l.find? (fun p => decide (θ ∈ Metric.ball p δ))).getD θ₀) := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : (fun θ : Θ => ((a :: l).find? (fun p => decide (θ ∈ Metric.ball p δ))).getD θ₀) =
        fun θ => if θ ∈ Metric.ball a δ then a else
          (l.find? (fun p => decide (θ ∈ Metric.ball p δ))).getD θ₀ := by
      funext θ
      by_cases hθ : θ ∈ Metric.ball a δ
      · rw [List.find?_cons, decide_eq_true hθ]; simp only [hθ, ↓reduceIte]; rfl
      · rw [List.find?_cons, decide_eq_false hθ]; simp only [hθ, ↓reduceIte]
    rw [h]
    exact Measurable.ite Metric.isOpen_ball.measurableSet measurable_const ih

theorem ca_grid (n : ℕ) : ∃ g : Θ → Θ, Measurable g ∧ (Set.range g).Finite ∧ (∀ θ ∈ Kbox, g θ ∈ Kbox) ∧
    ∀ θ ∈ Kbox, dist (g θ) θ ≤ 1 / ((n : ℝ) + 1) := by
  classical
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδdef
  obtain ⟨t, htK, htfin, hcov⟩ := ca_Kbox_compact.finite_cover_balls hδ
  have hne : Kbox.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := ca_volK_pos
    rw [h] at this
    simp at this
  obtain ⟨θ₀, hθ₀⟩ := hne
  set l : List Θ := htfin.toFinset.toList with hl
  have hmem : ∀ p, p ∈ l ↔ p ∈ t := by
    intro p; simp [hl]
  refine ⟨fun θ => (l.find? (fun p => decide (θ ∈ Metric.ball p δ))).getD θ₀,
    ca_grid_meas δ θ₀ l, ?_, ?_, ?_⟩
  · apply (htfin.insert θ₀).subset
    rintro _ ⟨θ, rfl⟩
    cases h : l.find? (fun p => decide (θ ∈ Metric.ball p δ)) with
    | none => simp only [h, Option.getD_none]; exact Or.inl rfl
    | some p =>
      have := (hmem p).1 (List.mem_of_find?_eq_some h)
      simp only [h, Option.getD_some]; exact Or.inr this
  · intro θ hθ
    cases h : l.find? (fun p => decide (θ ∈ Metric.ball p δ)) with
    | none => simp only [h, Option.getD_none]; exact hθ₀
    | some p => simp only [h, Option.getD_some]; exact htK ((hmem p).1 (List.mem_of_find?_eq_some h))
  · intro θ hθ
    have hc := hcov hθ
    simp only [Set.mem_iUnion] at hc
    obtain ⟨q, hq, hqb⟩ := hc
    have hs : (l.find? (fun p => decide (θ ∈ Metric.ball p δ))).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨q, (hmem q).2 hq, by simpa using hqb⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hs
    have := List.find?_some hp
    simp only [decide_eq_true_eq, Metric.mem_ball] at this
    simp only [hp, Option.getD_some]
    rw [dist_comm]; exact this.le

end GwPaper.Cr
