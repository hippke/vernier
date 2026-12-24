-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDefs

/-!
# Ph: sequential round trips fit into the run time

Statement: in the serial model `SerRead` (read `j` is issued only after every earlier reply arrived, all replies by
time `T`, issue times `≥ 0`), the total round-trip time `∑ i, (reply i - issue i)` is at most `T`.

Source: "m strictly sequential, data-dependent (unpipelined) accesses", the physical-limits notes sect. 2.2 item 4.

Proof plan (~90 lines):
* Claim by induction on `k`: for `k < M`, `∑_{i ≤ k} (reply i - issue i) ≤ reply k`.
  Base `k = 0`: `reply 0 - issue 0 ≤ reply 0` from `R.h0`.
  Step: `∑_{i ≤ k+1} = ∑_{i ≤ k} + (reply (k+1) - issue (k+1)) ≤ reply k + reply (k+1) - issue (k+1) ≤ reply (k+1)`
  by `R.sequential k (k+1)`.
  In Lean: state it for `Finset.univ.filter (fun i : Fin M => i ≤ j)` or prove the stronger statement on `Fin (n+1)` via
  `Fin.sum_univ_castSucc` with an induction on `n` after `cases M`.
* `M = 0`: the sum is `0 ≤ R.T` (`R.hT`). Otherwise apply the claim with `k = Fin.last` and `R.done`.
-/

noncomputable section

open scoped BigOperators

namespace GwPaper.Ph

/-- Telescoping on `ℕ`-indexed sequences: `r n` is the reply and `s n` the issue time of read `n`. -/
theorem ph_serTime_aux (r s : ℕ → ℝ) (N : ℕ) (hs0 : ∀ i, i < N → 0 ≤ s i)
    (hseq : ∀ i j, i < j → j < N → r i ≤ s j) :
    ∀ n, n < N → ∑ i ∈ Finset.range (n + 1), (r i - s i) ≤ r n := by
  intro n
  induction n with
  | zero =>
    intro hn
    rw [zero_add, Finset.sum_range_one]
    linarith [hs0 0 hn]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hseq n (n + 1) (by omega) hn
    rw [Finset.sum_range_succ]
    linarith

theorem sum_roundtrips_le (P : Phys) {M : ℕ} (R : SerRead P M) :
    ∑ i, (R.reply i - R.issue i) ≤ R.T := by
  have key : ∑ i : Fin M, (R.reply i - R.issue i)
      = ∑ n ∈ Finset.range M, ((fun k : ℕ => if h : k < M then R.reply ⟨k, h⟩ else 0) n
          - (fun k : ℕ => if h : k < M then R.issue ⟨k, h⟩ else 0) n) := by
    rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => (fun k : ℕ => if h : k < M then R.reply ⟨k, h⟩ else 0) n
          - (fun k : ℕ => if h : k < M then R.issue ⟨k, h⟩ else 0) n) M]
    apply Finset.sum_congr rfl
    intro i _
    simp [i.isLt]
  rw [key]
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · simp [h0, R.hT]
  · obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    have hmain : ∑ i ∈ Finset.range (n + 1),
        ((fun k : ℕ => if h : k < n + 1 then R.reply ⟨k, h⟩ else 0) i
          - (fun k : ℕ => if h : k < n + 1 then R.issue ⟨k, h⟩ else 0) i)
        ≤ (fun k : ℕ => if h : k < n + 1 then R.reply ⟨k, h⟩ else 0) n :=
      ph_serTime_aux (fun k : ℕ => if h : k < n + 1 then R.reply ⟨k, h⟩ else 0)
        (fun k : ℕ => if h : k < n + 1 then R.issue ⟨k, h⟩ else 0) (n + 1)
        (fun i hi => by
          simp only [dif_pos hi]
          exact R.h0 _)
        (fun i j hij hj => by
          simp only [dif_pos (lt_trans hij hj), dif_pos hj]
          exact R.sequential _ _ (Fin.mk_lt_mk.mpr hij))
        n (Nat.lt_succ_self n)
    have hr : (fun k : ℕ => if h : k < n + 1 then R.reply ⟨k, h⟩ else 0) n ≤ R.T := by
      simp only [dif_pos (Nat.lt_succ_self n)]
      exact R.done _
    exact le_trans hmain hr

end GwPaper.Ph
