-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShInstStep

/-!
# ShInstPrefix: instant-level predictability of the first-use instant order


Statement `inst_prefix`: for every program `p` over `B × Fin r`, if `x'` agrees with `x` at every
position whose instant is among the first `i` instants of `lpad (instsOf (used p x))`, then the
first `i + 1` instants of `lpad (instsOf (used p x'))` and of `lpad (instsOf (used p x))` coincide.
(The `k`-th touched instant depends only on the values at the first `k - 1` touched instants.)

## Proof plan
Let `U = used p x`, `P = lpad (instsOf U)`, `Q s := s.1 ∈ P.take i`.
* Case `∀ s ∈ U, Q s`: `out_congr_used p x x' (fun s hs => h s (…))` gives `used p x' = U`; `rw`.
* Otherwise `∃ s ∈ U, ¬ Q s`. Let `n := U.findIdx (fun s => decide (s.1 ∉ P.take i))`.
  `hn : n < U.length` (`List.findIdx_lt_length_of_exists`), `t := U[n]` with `¬ Q t`
  (`List.findIdx_getElem` + `decide_eq_true_iff`), and every `s ∈ U.take n` satisfies `Q s`
  (`s = U[j]`, `j < n`, `List.not_of_lt_findIdx`; membership in `take` via `List.mem_iff_getElem`
  and `List.getElem_take`).
* `x'` agrees with `x` on `U.take n` (from `h`), so Q13 `agree_prefix p x x' [] [] [] n` gives
  `(used p x').take (n+1) = U.take (n+1)` (`used p y = foA p y [] [] []` by `rfl`).
* Conclude with `insts_step U (used p x') n i t (List.getElem?_eq_getElem hn) … `.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {B : Type} [DecidableEq B] [Fintype B] {r : ℕ}

theorem inst_prefix (p : Prog (B × Fin r)) (x x' : B × Fin r → ℝ) (i : ℕ)
    (h : ∀ s : B × Fin r, s.1 ∈ (lpad (instsOf (used p x))).take i → x' s = x s) :
    (lpad (instsOf (used p x'))).take (i + 1) = (lpad (instsOf (used p x))).take (i + 1) := by
  by_cases hall : ∀ s ∈ used p x, s.1 ∈ (lpad (instsOf (used p x))).take i
  · have := (out_congr_used p x x' (fun s hs => h s (hall s hs))).1
    rw [this]
  · push Not at hall
    set U := used p x with hU
    have hex : ∃ s ∈ U, ¬ (s.1 ∈ (lpad (instsOf U)).take i) := by
      obtain ⟨s, hs, hs'⟩ := hall
      exact ⟨s, hs, hs'⟩
    have hex' : ∃ s ∈ U, (decide (s.1 ∉ (lpad (instsOf U)).take i)) = true := by
      obtain ⟨s, hs, hs'⟩ := hex
      exact ⟨s, hs, by simpa using hs'⟩
    set n := U.findIdx (fun s => decide (s.1 ∉ (lpad (instsOf U)).take i)) with hn
    have hnlt : n < U.length := List.findIdx_lt_length_of_exists hex'
    have ht : decide (U[n].1 ∉ (lpad (instsOf U)).take i) = true := List.findIdx_getElem (w := hnlt)
    have hout : U[n].1 ∉ (lpad (instsOf U)).take i := by simpa using ht
    have hin : ∀ s ∈ U.take n, s.1 ∈ (lpad (instsOf U)).take i := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
      have hjn : j < n := by simp at hj; exact hj.1
      have hjl : j < U.length := by simp at hj; omega
      have := List.not_of_lt_findIdx hjn
      simp only [List.getElem_take]
      by_contra hc
      simp [hc] at this
    have hag : ∀ s ∈ (foA p x [] [] []).take n, x' s = x s := by
      intro s hs
      have hs' : s ∈ U.take n := hs
      exact h s (hin s hs')
    have hap := agree_prefix p x x' [] [] [] n hag
    exact insts_step U (used p x') n i U[n] (List.getElem?_eq_getElem hnlt) hap hin hout

end GwPaper.Sg
