-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDefs

/-!
# Ph: at most `T/τ + 1` times in `[0, T]` that are pairwise `≥ τ` apart

Statement: a finite set `s` of reals in `[0, T]` (`T ≥ 0`) with pairwise gaps `≥ τ > 0` has `card s ≤ T/τ + 1`.

Source: bounded speed of one bounded-size processor (used in `reuse_floor`).

Proof plan (~90 lines):
* Generalise over `T` and induct with `Finset.induction_on_max` (statement `∀ T, 0 ≤ T → (∀ x ∈ s, 0 ≤ x ∧ x ≤ T) → gaps → card ≤ T/τ + 1`).
  Empty: `0 ≤ T/τ + 1` (`div_nonneg`). Insert the maximum `m` (all `x ∈ s` satisfy `x < m`): gaps give `x ≤ m - τ` for
  `x ∈ s` (`abs_sub_comm`, `abs_of_pos`). If `s = ∅` then `card = 1 ≤ T/τ + 1`. Otherwise `m - τ ≥ x ≥ 0`, apply the
  hypothesis with `T' = m - τ`: `card s ≤ (m - τ)/τ + 1 = m/τ ≤ T/τ` (`m ≤ T`, `div_le_div_of_nonneg_right`), and
  `card (insert m s) = card s + 1` (`Finset.card_insert_of_not_mem`, `m ∉ s` since all of `s` are `< m`).
-/

noncomputable section

namespace GwPaper.Ph

theorem card_le_of_gaps (s : Finset ℝ) (τ T : ℝ) (hτ : 0 < τ) (hT : 0 ≤ T) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ T)
    (hgap : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → τ ≤ |x - y|) : (s.card : ℝ) ≤ T / τ + 1 := by
  have key : ∀ s : Finset ℝ, ∀ T : ℝ, 0 ≤ T → (∀ x ∈ s, 0 ≤ x ∧ x ≤ T) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → τ ≤ |x - y|) → (s.card : ℝ) ≤ T / τ + 1 := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      intro T hT _ _
      simp only [Finset.card_empty, Nat.cast_zero]
      have := div_nonneg hT hτ.le
      linarith
    | insert a s hlt ih =>
      intro T hT hs hgap
      have hna : a ∉ s := fun h => lt_irrefl a (hlt a h)
      rw [Finset.card_insert_of_notMem hna, Nat.cast_add, Nat.cast_one]
      have ha : 0 ≤ a ∧ a ≤ T := hs a (Finset.mem_insert_self _ _)
      rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
      · subst he
        have := div_nonneg hT hτ.le
        simp only [Finset.card_empty, Nat.cast_zero]
        linarith
      · have hle : ∀ y ∈ s, y ≤ a - τ := by
          intro y hy
          have h1 := hgap a (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)
            (ne_of_gt (hlt y hy))
          rw [abs_of_pos (sub_pos.mpr (hlt y hy))] at h1
          linarith
        have hx0 := (hs x (Finset.mem_insert_of_mem hx)).1
        have hxa := hle x hx
        have hT' : 0 ≤ a - τ := by linarith
        have h2 := ih (a - τ) hT'
          (fun y hy => ⟨(hs y (Finset.mem_insert_of_mem hy)).1, hle y hy⟩)
          (fun u hu v hv huv => hgap u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) huv)
        have h3 : (a - τ) / τ + 1 = a / τ := by field_simp; ring
        have h4 : a / τ ≤ T / τ := div_le_div_of_nonneg_right ha.2 hτ.le
        have h5 : a / τ = (a - τ) / τ + 1 := by field_simp; ring
        linarith
  exact key s T hT hs hgap

end GwPaper.Ph
