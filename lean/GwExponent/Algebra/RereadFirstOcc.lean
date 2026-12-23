-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadDefs

/-!
# A re-read within the gap is in the window (package `RereadFirstOcc`)

Source: REREAD.md Thm 3 proof: "If j had been read before, its most recent read is at most w steps back by hypothesis,
hence in the FIFO."

Statement (`gap_window`): if `M.GapBounded T w`, `R = (M.unroll 0 T M.init).reads x`, `t < R.length` and `R[t]` occurs
among the first `t` entries, then it occurs at some position `i` with `t - w ≤ i < t`.

Proof plan. Let `I = {i < t : R[i]? = some R[t]}` (nonempty by hypothesis, `List.mem_iff_getElem?` on `R.take t`,
`List.getElem?_take`), `i₀ = I.max'`. No position strictly between `i₀` and `t` holds `R[t]` (maximality), so
`GapBounded` (with `i = i₀`, `k = t`) gives `t - i₀ ≤ w`, i.e. `t - w ≤ i₀` (`omega`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- List form of the first-occurrence window: if `R[t]` occurs before `t`, its latest earlier occurrence `i`
satisfies `t - w ≤ i`, provided the gap bound `hgap` holds for every latest earlier occurrence. The latest
earlier occurrence is `Nat.findGreatest`. -/
private theorem list_gap_window {α : Type*} [DecidableEq α] (R : List α) (w t : ℕ) (ht : t < R.length)
    (hmem : R[t] ∈ R.take t)
    (hgap : ∀ i, i < t → R[i]? = some R[t] → (∀ l, i < l → l < t → R[l]? ≠ some R[t]) → t - i ≤ w) :
    ∃ i, t - w ≤ i ∧ i < t ∧ R[i]? = some R[t] := by
  classical
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hmem
  rw [List.getElem?_take] at hn
  split_ifs at hn with hnt
  · -- `hn : R[n]? = some R[t]` with `n < t`
    have hnt' : n < t := hnt
    set P : ℕ → Prop := fun i => R[i]? = some R[t] with hP_def
    have hPn : P n := hn
    set i₀ := Nat.findGreatest P (t - 1) with hi₀
    have hPi : P i₀ := Nat.findGreatest_spec (P := P) (m := n) (by omega) hPn
    have hle : i₀ ≤ t - 1 := Nat.findGreatest_le (t - 1)
    have hmax : ∀ l, i₀ < l → l < t → R[l]? ≠ some R[t] := by
      intro l h1 h2
      exact Nat.findGreatest_is_greatest (P := P) (n := t - 1) (k := l) h1 (by omega)
    have hdist : t - i₀ ≤ w := hgap i₀ (by omega) hPi hmax
    exact ⟨i₀, by omega, by omega, hPi⟩

namespace AMachine

variable {ι St : Type*} [DecidableEq ι]

theorem gap_window (M : AMachine ι St) {T w : ℕ} (hG : M.GapBounded T w) (x : ι → Bool) (t : ℕ)
    (ht : t < ((M.unroll 0 T M.init).reads x).length)
    (hmem : ((M.unroll 0 T M.init).reads x)[t] ∈ ((M.unroll 0 T M.init).reads x).take t) :
    ∃ i, t - w ≤ i ∧ i < t ∧
      ((M.unroll 0 T M.init).reads x)[i]? = some (((M.unroll 0 T M.init).reads x)[t]) := by
  exact list_gap_window _ w t ht hmem (fun i hi hR hmax => hG x i t ht hi hR hmax)

end AMachine

end GwExponent.Algebra
