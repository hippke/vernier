-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlCut1D
import GwExponent.Algebra.YlTapeDec

/-!
# The random offset: crossings average to at most `W/q` (package `YlTapeOffset`)

Source: LOCALITY.md sect. 1: "Partition the line into intervals of length `q` with an independent public shift
uniform on the `q` possible offsets ... Each step crosses a cut with probability at most `1/q` averaged over the
independent offset, even for data-dependent backtracking. Expected communication is at most
`O(1 + (S+1) E₀W/q)`." Here the expectation over the offset is replaced by the choice of one good offset (the machine
and the null law do not depend on the offset), and the expected communication by a budget `C` and Markov's inequality.

Statements (`q ≥ 1`).
* `yl_tape_offset_sum`: `∑_{o < q} crossings q o x ≤ W(x)` for every input `x` (exact, no probability).
* `yl_tape_good_offset`: for every budget `C` there is an offset `o < q` with
  `P₀(crossings q o > C) · q (C + 1) ≤ E₀ W`.

Proof plan.
* `yl_tape_offset_sum`: `crossings` is a filter-card over `range W`; swap the sums
  (`Finset.card_eq_sum_ones`, `Finset.sum_filter`, `Finset.sum_comm`): `∑_o crossings = ∑_{t < W} #{o < q : the cut
  of offset o separates p_t and p_{t+1}}`; each inner count is `≤ |p_{t+1} - p_t| ≤ 1` (`yl_cut1d` with
  `a = p_{t+1}`, `b = p_t`, `ylParty`; `yl_tape_move` with `M.cfg x (t+1) = M.step (M.cfg x t)`,
  `Function.iterate_succ_apply'`; `Int.natAbs_le` from `|·| ≤ 1`); `Finset.sum_le_card_nsmul`.
* `yl_tape_good_offset`: Markov pointwise: `1[C < k] ≤ k/(C+1)` (`Nat.cast` inequalities, `div`), so
  `(C+1) P₀(crossings_o > C) ≤ E₀ crossings_o` (`expect`, `Finset.sum_le_sum`, `nullLaw` nonnegative: `nullLaw_pos`
  of `Streaming/BlockKL` or `prodLaw_isProb`). Summing over `o < q` and `yl_tape_offset_sum`:
  `(C+1) ∑_o P₀(·) ≤ E₀ W` (`Finset.sum_comm` inside `expect`, linearity of `expect`). If every `o < q` had
  `P₀ · q(C+1) > E₀ W`, summing would give `q (C+1) ∑ P₀ > q E₀ W`: contradiction (`Finset.sum_lt_sum_of_nonempty`,
  `Finset.nonempty_range_iff`, `q ≥ 1`); or use `Finset.exists_le_of_sum_le`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι St Γ : Type*} (M : YlTape ι St Γ)

/-- One step of the machine changes the head cell by at most one. -/
private lemma yl_cfg_move (x : ι → Bool) (t : ℕ) :
    ((M.cfg x (t + 1)).1.2 - (M.cfg x t).1.2).natAbs ≤ 1 := by
  have h := yl_tape_move M (M.cfg x t)
  have e : M.cfg x (t + 1) = M.step (M.cfg x t) := by
    unfold YlTape.cfg; rw [Function.iterate_succ_apply']
  rw [e]
  have h' := abs_le.1 h
  omega

theorem yl_tape_offset_sum (q : ℕ) (hq : 1 ≤ q) (x : ι → Bool) :
    ∑ o ∈ range q, M.crossings q (o : ℤ) x ≤ M.haltTime x := by
  unfold YlTape.crossings
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ t ∈ range (M.haltTime x), 1 := by
        apply Finset.sum_le_sum
        intro t _
        rw [← Finset.card_filter]
        refine le_trans ?_ (yl_cfg_move M x t)
        have := yl_cut1d q hq (M.cfg x (t + 1)).1.2 (M.cfg x t).1.2
        simp only [ylParty]
        exact this
    _ = M.haltTime x := by simp

/-- Markov's inequality: the indicator of more than `C` crossings is at most `crossings/(C+1)`. -/
private lemma yl_markov (C k : ℕ) :
    (if C < k then (1 : ℝ) else 0) * ((C : ℝ) + 1) ≤ (k : ℝ) := by
  split_ifs with h
  · have : (C : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith
  · simp

theorem yl_tape_good_offset [Fintype ι] [DecidableEq ι] (q : ℕ) (hq : 1 ≤ q) (C : ℕ) :
    ∃ o : ℕ, o < q ∧
      expect nullLaw (fun x => if C < M.crossings q (o : ℤ) x then (1 : ℝ) else 0) * ((q : ℝ) * ((C : ℝ) + 1)) ≤
        expect nullLaw (fun x => (M.haltTime x : ℝ)) := by
  set P : ℕ → ℝ := fun o => expect nullLaw (fun x => if C < M.crossings q (o : ℤ) x then (1 : ℝ) else 0)
    with hP
  set E : ℝ := expect nullLaw (fun x => (M.haltTime x : ℝ)) with hE
  have hsum : (∑ o ∈ range q, P o) * ((C : ℝ) + 1) ≤ E := by
    have h1 : (∑ o ∈ range q, P o) * ((C : ℝ) + 1) =
        ∑ x, nullLaw x * ∑ o ∈ range q,
          (if C < M.crossings q (o : ℤ) x then (1 : ℝ) else 0) * ((C : ℝ) + 1) := by
      simp only [hP, Streaming.expect, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro o _
      apply Finset.sum_congr rfl; intro x _
      ring
    rw [h1, hE]
    unfold Streaming.expect
    apply Finset.sum_le_sum
    intro x _
    have hpos : 0 ≤ nullLaw (ι := ι) x := by
      simp only [nullLaw, prodLaw]
      exact Finset.prod_nonneg (fun j _ => by simp)
    apply mul_le_mul_of_nonneg_left _ hpos
    calc _ ≤ ∑ o ∈ range q, ((M.crossings q (o : ℤ) x : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun o _ => yl_markov C _)
      _ = ((∑ o ∈ range q, M.crossings q (o : ℤ) x : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ _ := Nat.cast_le.2 (yl_tape_offset_sum M q hq x)
  by_contra hcon
  push Not at hcon
  have hne : (range q).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  have := Finset.sum_lt_sum_of_nonempty hne (fun o ho => hcon o (Finset.mem_range.1 ho))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have h2 : (q : ℝ) * E < (∑ o ∈ range q, P o) * ((q : ℝ) * ((C : ℝ) + 1)) := by
    rw [Finset.sum_mul]; exact this
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  nlinarith [mul_le_mul_of_nonneg_left hsum hq'.le]

end GwExponent.Algebra
