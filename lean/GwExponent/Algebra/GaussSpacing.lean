-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Spaced points in an open interval (package `GaussSpacing`, GE L1 sub-lemma and Thm 2.1 (i))

Source: GE.md Thm 2.1 (i) and Step 4: points with pairwise gaps `≥ δ` in an open interval of length `L` number
at most `L/δ + 1`.

Proof plan.
* `spaced_card_le`: strengthen to `S.Nonempty → lo + (S.card - 1) δ < S.max' _` and prove it with
  `Finset.induction_on_max`: for `insert a s` with every `x ∈ s` below `a`, either `s = ∅` (card 1, `lo < a`) or
  `s.max' < a`, `δ ≤ |a - s.max'| = a - s.max'` (hypothesis `hsep`), and the induction hypothesis for `s`
  (`Finset.card_insert_of_not_mem`, `Finset.max'_mem`). Then `S.max' < hi`; divide by `δ` (`le_div_iff₀`).
  Empty `S`: `0 ≤ (hi - lo)/δ + 1` needs `lo ≤ hi`; if `S` is empty and `hi < lo` the claim can fail, hence the
  hypothesis `hlohi`.
* `spaced_index_card_le`: apply `spaced_card_le` to `K.image t`; `t` is injective on `K` since `δ > 0` and
  `hsep` (`Finset.card_image_of_injOn`).
* `count_inner`: the times with `|t_k| < w` lie in `(-w, w)`; `δ = 1/B`, `(w - (-w)) / (1/B) = 2 B w`.
-/

open Finset

namespace GwExponent.Algebra

/-- Helper for `spaced_card_le`: a nonempty `δ`-separated finite subset of `(lo, ∞)` has a maximum `m` with
`card · δ ≤ (m - lo) + δ`. Proved by induction on the maximum: adding a new maximum `a` at distance `≥ δ`
from the old maximum `m` adds `δ` to the left side and at least `δ` to the right side. -/
private theorem spaced_aux (lo δ : ℝ) (S : Finset ℝ) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) → (∀ x ∈ S, lo < x) → S.Nonempty →
      ∃ m ∈ S, (∀ x ∈ S, x ≤ m) ∧ (S.card : ℝ) * δ ≤ m - lo + δ := by
  induction S using Finset.induction_on_max with
  | empty => intro _ _ hne; exact absurd hne Finset.not_nonempty_empty
  | insert a s hlt ih =>
    intro hsep hlo _
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hsep_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y| :=
      fun x hx y hy hxy => hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hlo_s : ∀ x ∈ s, lo < x := fun x hx => hlo x (Finset.mem_insert_of_mem hx)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨a, Finset.mem_insert_self a ∅, fun x hx => ?_, ?_⟩
      · have hxa : x = a := by simpa using hx
        exact hxa.le
      · rw [Finset.card_insert_of_notMem has, Finset.card_empty]
        have := hlo a (Finset.mem_insert_self a ∅)
        push_cast
        linarith
    · obtain ⟨m, hm, _, hcard⟩ := ih hsep_s hlo_s hne
      have hma : m < a := hlt m hm
      have hδa : δ ≤ a - m := by
        have h := hsep a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm) hma.ne'
        rwa [abs_of_pos (sub_pos.2 hma)] at h
      refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hxs
        · exact le_rfl
        · exact (hlt x hxs).le
      · rw [Finset.card_insert_of_notMem has]
        push_cast
        rw [add_mul, one_mul]
        linarith

/-- Points with pairwise gaps `≥ δ` in an open interval `(lo, hi)` number at most `(hi - lo)/δ + 1`. -/
theorem spaced_card_le (S : Finset ℝ) {lo hi δ : ℝ} (hδ : 0 < δ) (hlohi : lo ≤ hi)
    (hS : ∀ x ∈ S, lo < x ∧ x < hi) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (S.card : ℝ) ≤ (hi - lo) / δ + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (hi - lo) / δ := div_nonneg (by linarith) hδ.le
    linarith
  · obtain ⟨m, hm, _, hcard⟩ :=
      spaced_aux lo δ S hsep (fun x hx => (hS x hx).1) hne
    have hmhi : m < hi := (hS m hm).2
    have h1 : (S.card : ℝ) * δ ≤ (hi - lo) + δ := by linarith
    have h2 : ((hi - lo) + δ) / δ = (hi - lo) / δ + 1 := by
      rw [add_div, div_self hδ.ne']
    rw [← h2, le_div_iff₀ hδ]
    exact h1

theorem spaced_index_card_le {N : ℕ} (t : Fin N → ℝ) (K : Finset (Fin N)) {lo hi δ : ℝ} (hδ : 0 < δ)
    (hlohi : lo ≤ hi) (hK : ∀ k ∈ K, lo < t k ∧ t k < hi)
    (hsep : ∀ i j, i ≠ j → δ ≤ |t i - t j|) :
    (K.card : ℝ) ≤ (hi - lo) / δ + 1 := by
  have hinj : Set.InjOn t (K : Set (Fin N)) := by
    intro i _ j _ h
    by_contra hne
    have h0 := hsep i j hne
    rw [h, sub_self, abs_zero] at h0
    linarith
  have hcard : (K.image t).card = K.card := Finset.card_image_of_injOn hinj
  have hS' : ∀ x ∈ K.image t, lo < x ∧ x < hi := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact hK k hk
  have hsep' : ∀ x ∈ K.image t, ∀ y ∈ K.image t, x ≠ y → δ ≤ |x - y| := by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    exact hsep i j (fun h => hxy (by rw [h]))
  have key := spaced_card_le (K.image t) hδ hlohi hS' hsep'
  rw [hcard] at key
  exact key

/-- GE Thm 2.1 (i), counting step: at most `2Bw + 1` times with `|t_k| < w`. -/
theorem count_inner {N : ℕ} (t : Fin N → ℝ) {B w : ℝ} (hB : 0 < B) (hw : 0 ≤ w)
    (hsep : ∀ i j, i ≠ j → 1 / B ≤ |t i - t j|) :
    ((univ.filter (fun k => |t k| < w)).card : ℝ) ≤ 2 * B * w + 1 := by
  have hδ : (0 : ℝ) < 1 / B := one_div_pos.2 hB
  have key := spaced_index_card_le t (univ.filter (fun k => |t k| < w)) (lo := -w) (hi := w)
    (δ := 1 / B) hδ (by linarith) ?_ hsep
  · have h2 : (w - -w) / (1 / B) = 2 * B * w := by
      field_simp
      ring
    rw [h2] at key
    exact key
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact abs_lt.1 hk.2

end GwExponent.Algebra
