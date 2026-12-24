-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxTrackCount — at most n (2δ+1)^N admissible tracks (target 2)

**Statement.** `|window δ j| ≤ 2δ + 1` and the number of admissible tracks over `N + 1` segments is at most
`n (2δ+1)^N` (`n` start cells, `2δ+1` choices at each of the `N` boundaries; paper "(2δ+1)^{N-1}
branching tracks" with `N` segments).

**Proof plan.**
* `mx_card_window_le`: the map `i ↦ (i : ℤ)` is injective on `Fin n` and sends `window δ j` into
  `Finset.Icc ((j:ℤ) - δ) ((j:ℤ) + δ)` (from `Int.natAbs ((i:ℤ) - j) ≤ δ` via `Int.natAbs_le`/`abs_le`, `omega`).
  `Finset.card_le_card_of_injOn`, `Int.card_Icc` (`(j + δ + 1 - (j - δ)).toNat = 2δ+1`, `omega`).
* `mx_card_tracks_le`: induction on `N`.
  - `N = 0`: `tracks δ 0 n ⊆ univ`, `Fintype.card (Fin 1 → Fin n) = n` (`Fintype.card_fun`, `pow_one`).
  - `N + 1`: inject `tracks δ (N+1) n` into `(tracks δ N n).sigma (fun t' => window δ (t' (Fin.last N)))`
    via `t ↦ ⟨Fin.init t, t (Fin.last (N+1))⟩` (`Finset.card_le_card_of_injOn`; injectivity from
    `Fin.init` + last value: `Fin.snoc_init_self`). Membership: `Fin.init t` is a track (boundaries `g.castSucc`)
    and the last cell is within `δ` of `t (Fin.last N).castSucc` (`Int.natAbs_sub_comm`).
    `Finset.card_sigma`, `Finset.sum_le_sum` with `mx_card_window_le`, `Finset.sum_const`, IH, `pow_succ`.


-/

noncomputable section

namespace GwPaper.Mx

open Finset

theorem mx_card_window_le (δ : ℕ) {n : ℕ} (j : Fin n) : (window δ j).card ≤ 2 * δ + 1 := by
  have h : (window δ j).card ≤ (Finset.Icc ((j : ℤ) - δ) ((j : ℤ) + δ)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin n => (i : ℤ))
    · intro i hi
      have hi' : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ δ := by
        simpa [window] using hi
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    · intro a _ b _ hab
      exact Fin.ext (by simpa using hab)
  rw [Int.card_Icc] at h
  omega

/-- **Track count.** -/
theorem mx_card_tracks_le (δ N n : ℕ) : (tracks δ N n).card ≤ n * (2 * δ + 1) ^ N := by
  induction N with
  | zero =>
    calc (tracks δ 0 n).card ≤ (Finset.univ : Finset (Fin 1 → Fin n)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = n * (2 * δ + 1) ^ 0 := by simp
  | succ N ih =>
    have hinj : (tracks δ (N + 1) n).card ≤
        ((tracks δ N n).sigma
          (fun t' : Fin (N + 1) → Fin n => window δ (t' (Fin.last N)))).card := by
      apply Finset.card_le_card_of_injOn
        (fun t : Fin (N + 2) → Fin n => (⟨Fin.init t, t (Fin.last (N + 1))⟩ :
          Σ _ : (Fin (N + 1) → Fin n), Fin n))
      · intro t ht
        have ht' : IsTrack δ (N + 1) t := by simpa [tracks] using ht
        simp only [Finset.mem_coe, Finset.mem_sigma]
        refine ⟨?_, ?_⟩
        · simp only [tracks, Finset.mem_filter, Finset.mem_univ, true_and]
          intro g
          have := ht' g.castSucc
          simpa [Fin.init] using this
        · have := ht' (Fin.last N)
          simp only [window, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Fin.init, Fin.succ_last] at *
          simpa using this
      · intro a _ b _ hab
        simp only [Sigma.mk.injEq] at hab
        obtain ⟨h1, h2⟩ := hab
        have h2' : a (Fin.last (N + 1)) = b (Fin.last (N + 1)) := by
          simpa using eq_of_heq h2
        rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, h1, h2']
    rw [Finset.card_sigma] at hinj
    calc (tracks δ (N + 1) n).card
        ≤ ∑ t' ∈ tracks δ N n, (window δ (t' (Fin.last N))).card := hinj
      _ ≤ ∑ t' ∈ tracks δ N n, (2 * δ + 1) :=
          Finset.sum_le_sum fun t' _ => mx_card_window_le δ _
      _ = (tracks δ N n).card * (2 * δ + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n * (2 * δ + 1) ^ N) * (2 * δ + 1) := Nat.mul_le_mul_right _ ih
      _ = n * (2 * δ + 1) ^ (N + 1) := by ring

end GwPaper.Mx
