-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs

/-!
# The designated path of a comparison tree (package `AdtDesig`, for ADT Thm 4.2)

Source: `ADT.md` Def 4.1 and the first line of the proof of Thm 4.2 ("the run on input `x` follows `π₀` as long as
every comparison on `π₀` takes its designated branch").

Statements.
* `dCmps_length`: `π₀` has `dCount des T c` comparisons, whatever the input.
* `run_eq_dLeaf_gen`: if the `i`-th entry of `dCmps des y T vs c` takes the designated outcome `des (c + i)` for every `i`,
  the run from `(T, vs)` ends at the leaf of `π₀`.
* `run_eq_dLeaf`: the case `vs = [], c = 0` in terms of `devAt`.
* `devAt_of_ge`: `devAt` is `false` beyond `π₀`.

Proof plan. Induction on `T` generalising `vs, c`.
* `arith g k`: all four functions pass to `k` with `vs ++ [step]`, IH.
* `cmp o t k1 k0`: entry `0` is `(opd vs o, t)`; its hypothesis says `decide (t ≤ v) = des c`, so `run` takes the branch
  `des c`, which is the branch `dLeaf`/`dCmps` follow; shift the index (`i + 1`, `c + 1 + i = c + (i + 1)`,
  `List.getElem_cons_succ`), IH.
* `run_eq_dLeaf`: `devAt … = false` means `(decide (p.2 ≤ p.1) != des i) = false`, i.e. equality (`bne_eq_false_iff_eq`);
  `List.getElem?_eq_getElem` with `dCmps_length`.
* `devAt_of_ge`: `List.getElem?_eq_none` with `dCmps_length`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The designated path has exactly `dCount` comparisons. -/
theorem dCmps_length (des : ℕ → Bool) (y : ι → ℝ) (T : CmpTree ι) (vs : List ℝ) (c : ℕ) :
    (T.dCmps des y vs c).length = T.dCount des c := by
  induction T generalizing vs c with
  | leaf b => simp [CmpTree.dCmps, CmpTree.dCount]
  | arith g k ih => simp [CmpTree.dCmps, CmpTree.dCount, ih]
  | cmp o t k1 k0 ih1 ih0 =>
    cases hd : des c <;> simp [CmpTree.dCmps, CmpTree.dCount, hd, ih1, ih0]

omit [Fintype ι] [DecidableEq ι] in
/-- Run along the designated path when every comparison takes its designated outcome. -/
theorem run_eq_dLeaf_gen (des : ℕ → Bool) (y : ι → ℝ) (T : CmpTree ι) (vs : List ℝ) (c : ℕ)
    (h : ∀ i (hi : i < (T.dCmps des y vs c).length),
      decide ((T.dCmps des y vs c)[i].2 ≤ (T.dCmps des y vs c)[i].1) = des (c + i)) :
    T.run y vs = T.dLeaf des c := by
  induction T generalizing vs c with
  | leaf b => simp [CmpTree.run, CmpTree.dLeaf]
  | arith g k ih => exact ih _ _ h
  | cmp o t k1 k0 ih1 ih0 =>
    cases hd : des c with
    | true =>
      have h0 : decide (t ≤ (realI y).opd vs o) = true := by
        have := h 0 (by rw [dCmps_length]; simp [CmpTree.dCount, hd])
        simpa [CmpTree.dCmps, hd] using this
      have ht := of_decide_eq_true h0
      have h' : ∀ i (hi : i < (k1.dCmps des y vs (c + 1)).length),
          decide ((k1.dCmps des y vs (c + 1))[i].2 ≤ (k1.dCmps des y vs (c + 1))[i].1)
            = des (c + 1 + i) := by
        intro i hi
        have hi2 : i + 1 < ((CmpTree.cmp o t k1 k0).dCmps des y vs c).length := by
          rw [dCmps_length]; simp [CmpTree.dCount, hd]; rw [dCmps_length] at hi; omega
        have := h (i + 1) hi2
        simp only [CmpTree.dCmps, hd, ite_true, List.getElem_cons_succ] at this
        rw [show c + 1 + i = c + (i + 1) by omega]
        exact this
      simp [CmpTree.run, CmpTree.dLeaf, hd, ht, ih1 vs (c + 1) h']
    | false =>
      have h0 : decide (t ≤ (realI y).opd vs o) = false := by
        have := h 0 (by rw [dCmps_length]; simp [CmpTree.dCount, hd])
        simpa [CmpTree.dCmps, hd] using this
      have ht := of_decide_eq_false h0
      have h' : ∀ i (hi : i < (k0.dCmps des y vs (c + 1)).length),
          decide ((k0.dCmps des y vs (c + 1))[i].2 ≤ (k0.dCmps des y vs (c + 1))[i].1)
            = des (c + 1 + i) := by
        intro i hi
        have hi2 : i + 1 < ((CmpTree.cmp o t k1 k0).dCmps des y vs c).length := by
          rw [dCmps_length]; simp [CmpTree.dCount, hd]; rw [dCmps_length] at hi; omega
        have := h (i + 1) hi2
        simp only [CmpTree.dCmps, hd, List.getElem_cons_succ] at this
        rw [show c + 1 + i = c + (i + 1) by omega]
        exact this
      simp [CmpTree.run, CmpTree.dLeaf, hd, ht, ih0 vs (c + 1) h']

omit [Fintype ι] [DecidableEq ι] in
/-- The run on the empty stack ends at the leaf of the designated path, given no alarm on the path. -/
theorem run_eq_dLeaf (des : ℕ → Bool) (T : CmpTree ι) (y : ι → ℝ)
    (h : ∀ i < T.dCount des 0, T.devAt des i y = false) : T.run y [] = T.dLeaf des 0 := by
  apply run_eq_dLeaf_gen des y T [] 0
  intro i hi
  have hi' : i < T.dCount des 0 := by rwa [dCmps_length] at hi
  have h1 := h i hi'
  simp [CmpTree.devAt, List.getElem?_eq_getElem hi] at h1
  simpa using h1

omit [Fintype ι] [DecidableEq ι] in
/-- `devAt` vanishes beyond the designated path. -/
theorem devAt_of_ge (des : ℕ → Bool) (T : CmpTree ι) (y : ι → ℝ) {i : ℕ} (hi : T.dCount des 0 ≤ i) :
    T.devAt des i y = false := by
  unfold CmpTree.devAt
  rw [List.getElem?_eq_none (by rw [dCmps_length]; exact hi)]

end GwExponent.Algebra
