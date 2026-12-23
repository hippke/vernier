-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcDefs

/-!
# Yc package `YcCoverIdx`: choice of the extreme indices and of the third point

Statements:
* `yc_nearDist_nonneg`: if `x a ≤ x i ≤ x b` then `0 ≤ yeNearDist x a b i`, and `≤ (x b - x a)/2`.
* `yc_nearDist_end`: `yeNearDist x a b a ≤ 0` and `yeNearDist x a b b ≤ 0` when `x a ≤ x b`.
* `yc_cover_idx`: for `k ≥ 3` and pairwise distinct coordinates there are distinct `a, b, m` with
  `x a = min`, `x b = max` (`∀ i, x a ≤ x i ≤ x b`) and `∀ i, yeNearDist x a b i ≤ yeNearDist x a b m`.

Source: EXTENSION.md B1 ("Choose extreme indices a,b, and choose index c maximizing distance to the nearer
endpoint").

Proof plan:
* `yc_nearDist_nonneg`: `unfold yeNearDist`; `le_min` (both `≥ 0` by `sub_nonneg`); upper bound: `min_le_iff` /
  `min u v ≤ (u + v)/2` (`min_le_left`, `min_le_right`, `linarith`).
* `yc_nearDist_end`: `unfold yeNearDist`; `simp` (`sub_self`, `min_le_left`, `min_le_right`).
* `yc_cover_idx`: `Finset.exists_min_image Finset.univ x Finset.univ_nonempty` gives `a`;
  `Finset.exists_max_image` gives `b` (`Fin k` nonempty since `k ≥ 3`: `⟨⟨0, by omega⟩⟩`).
  `a ≠ b`: take `i₀ = ⟨0, _⟩`, `i₁ = ⟨1, _⟩` (distinct); if `a = b` then `x i₀ = x a = x i₁` (antisymmetry),
  contradicting `hinj`. `m`: `Finset.exists_max_image (Finset.univ.filter (fun i => i ≠ a ∧ i ≠ b))
  (yeNearDist x a b)`, nonempty because `card (univ.filter ..) ≥ k - 2 ≥ 1` (`Finset.card_filter`, or exhibit an
  element among `⟨0,_⟩, ⟨1,_⟩, ⟨2,_⟩`, which are pairwise distinct, so one of them avoids `{a, b}`).
  Maximality over all `i`: for `i ∉ {a, b}` from `exists_max_image`; for `i = a` or `i = b`,
  `yeNearDist x a b i ≤ 0 ≤ yeNearDist x a b m` (`yc_nearDist_end`, `yc_nearDist_nonneg`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_nearDist_nonneg {k : ℕ} (x : Fin k → ℝ) (a b i : Fin k) (hai : x a ≤ x i) (hib : x i ≤ x b) :
    0 ≤ yeNearDist x a b i ∧ yeNearDist x a b i ≤ (x b - x a) / 2 := by
  unfold yeNearDist
  refine ⟨le_min (by linarith) (by linarith), ?_⟩
  have h1 := min_le_left (x i - x a) (x b - x i)
  have h2 := min_le_right (x i - x a) (x b - x i)
  linarith

theorem yc_nearDist_end {k : ℕ} (x : Fin k → ℝ) (a b : Fin k) (hab : x a ≤ x b) :
    yeNearDist x a b a ≤ 0 ∧ yeNearDist x a b b ≤ 0 := by
  unfold yeNearDist
  exact ⟨(min_le_left _ _).trans (sub_self _).le, (min_le_right _ _).trans (sub_self _).le⟩

theorem yc_cover_idx {k : ℕ} (hk : 3 ≤ k) (x : Fin k → ℝ) (hinj : ∀ i j, i ≠ j → x i ≠ x j) :
    ∃ a b m : Fin k, a ≠ b ∧ a ≠ m ∧ b ≠ m ∧ (∀ i, x a ≤ x i ∧ x i ≤ x b) ∧
      (∀ i, yeNearDist x a b i ≤ yeNearDist x a b m) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, -, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨b, -, hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hmin' : ∀ i, x a ≤ x i := fun i => hmin i (Finset.mem_univ _)
  have hmax' : ∀ i, x i ≤ x b := fun i => hmax i (Finset.mem_univ _)
  have hab : x a ≤ x b := hmin' b
  -- a ≠ b: otherwise all coordinates coincide, contradicting injectivity on indices 0, 1
  have hab_ne : a ≠ b := by
    intro h
    have hx : ∀ i, x i = x a := fun i =>
      le_antisymm (le_of_le_of_eq (hmax' i) (by rw [h])) (hmin' i)
    exact hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (fun e => by simp [Fin.ext_iff] at e)
      ((hx _).trans (hx _).symm)
  -- some index differs from both a and b
  have h3 : ∃ i : Fin k, i ≠ a ∧ i ≠ b := by
    by_contra hc
    push_neg at hc
    have key : ∀ i : Fin k, (i : ℕ) ≠ (a : ℕ) → (i : ℕ) = (b : ℕ) := fun i hi =>
      congrArg Fin.val (hc i (fun e => hi (congrArg Fin.val e)))
    have k0 : (0 : ℕ) ≠ a → (0 : ℕ) = b := key ⟨0, by omega⟩
    have k1 : (1 : ℕ) ≠ a → (1 : ℕ) = b := key ⟨1, by omega⟩
    have k2 : (2 : ℕ) ≠ a → (2 : ℕ) = b := key ⟨2, by omega⟩
    have hab' : (a : ℕ) ≠ b := fun e => hab_ne (Fin.ext e)
    have ha := a.isLt
    have hb := b.isLt
    omega
  have hne : (Finset.univ.filter (fun i : Fin k => i ≠ a ∧ i ≠ b)).Nonempty := by
    obtain ⟨i, hi1, hi2⟩ := h3
    exact ⟨i, by simp [hi1, hi2]⟩
  obtain ⟨m, hm, hmmax⟩ :=
    Finset.exists_max_image _ (yeNearDist x a b) hne
  have hm' : m ≠ a ∧ m ≠ b := by simpa using hm
  refine ⟨a, b, m, hab_ne, fun h => hm'.1 h.symm, fun h => hm'.2 h.symm,
    fun i => ⟨hmin' i, hmax' i⟩, ?_⟩
  intro i
  have hm_nonneg := (yc_nearDist_nonneg x a b m (hmin' m) (hmax' m)).1
  by_cases hia : i = a
  · rw [hia]
    exact (yc_nearDist_end x a b hab).1.trans hm_nonneg
  by_cases hib : i = b
  · rw [hib]
    exact (yc_nearDist_end x a b hab).2.trans hm_nonneg
  exact hmmax i (by simp [hia, hib])

end GwExponent.Algebra
