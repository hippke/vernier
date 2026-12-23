-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshTreeBasic
import GwExponent.Streaming.BlockKL

/-!
# The adaptive linear term projects onto `⟨μ, E₀[X | H]⟩` (package `FreshLinCond`)

Source: FRESH.md, proof: "The conditional expectation of the linear sum given H equals `⟨μ, E₀[X | H]⟩` on the
fresh product experiment, since unqueried coordinates have conditional mean zero given the whole path."

Statements (`H = T.eval`, `T` never re-reads):
* `pathLin_path_eq_sum`: `pathLin μ (T.path x) = ∑ j, if j ∈ T.reads x then μ j * sgn (x j) else 0`.
* `expect_unread_sgn`: `E₀[ [j ∉ T.reads x] · g(T.eval x) · sgn (x j) ] = 0` for every `g`.
* `condE0_pathLin`: `condE0 T.eval (pathLin μ ∘ T.path) t = ∑ j, μ j * condE0 T.eval (sgn ∘ (· j)) t`.

Proof plan.
* `pathLin_path_eq_sum`: `QTree.path_snd` rewrites each pair `(j, b)` on the path as `(j, x j)`, so
  `pathLin μ (T.path x) = ((T.reads x).map (fun j => μ j * sgn (x j))).sum` (`List.map_map`, `List.map_congr_left`);
  nodup gives `= ∑ j ∈ (T.reads x).toFinset, …` (`List.sum_toFinset`), then `Finset.sum_filter` /
  `Finset.sum_ite_mem` with `List.mem_toFinset`.
* `expect_unread_sgn`: `BKA.expect_mul_sgn_of_indep` with `G x = (if j ∈ T.reads x then 0 else 1) * g (T.eval x)`;
  invariance under `Function.update x j b`: `QTree.mem_reads_update_iff` for the indicator, and on
  `{j ∉ T.reads x}` `QTree.eval_update_of_not_mem`.
* `condE0_pathLin`: unfold `condE0`; if `tLaw nullLaw T.eval t = 0` both sides are `0` (`div_zero`,
  `mul_zero`, `Finset.sum_const_zero`). Otherwise multiply out: by `pathLin_path_eq_sum`,
  `[j ∈ reads] = 1 - [j ∉ reads]`, and the fibre sum of `nullLaw x · [j ∉ reads x] · sgn (x j)` is
  `expect nullLaw (fun x => [j ∉ reads x] [T.eval x = t] sgn (x j)) = 0` by `expect_unread_sgn` with
  `g = indicator of t` (`expect`, `Finset.sum_filter`). `Finset.sum_comm`, `Finset.sum_div`, `Finset.mul_sum`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace QTree

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- On a path with no repeated index, the linear term is the sum over the read indices of
`μ j sgn (x j)`, the answer on the path being `x j`. -/
theorem pathLin_path_eq_sum (μ : ι → ℝ) (T : QTree ι α) (x : ι → Bool) (hx : (T.reads x).Nodup) :
    pathLin μ (T.path x) = ∑ j, if j ∈ T.reads x then μ j * sgn (x j) else 0 := by
  have hsum : pathLin μ (T.path x) = ((T.reads x).map (fun j => μ j * sgn (x j))).sum := by
    simp only [pathLin, reads, List.map_map]
    congr 1
    apply List.map_congr_left
    intro jb hjb
    simp [Function.comp, QTree.path_snd x T jb hjb]
  rw [hsum, ← List.sum_toFinset _ hx]
  simp_rw [← List.mem_toFinset]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Under the fair law, an unread bit `x j` is uncorrelated with any function of the transcript:
the integrand vanishes unless `j` is read, and flipping `x j` leaves it unchanged when it is not. -/
theorem expect_unread_sgn (T : QTree ι α) (j : ι) (g : α → ℝ) :
    expect nullLaw (fun x => (if j ∈ T.reads x then 0 else 1) * g (T.eval x) * sgn (x j)) = 0 := by
  apply BKA.expect_mul_sgn_of_indep (j := j)
  intro x b
  have hmem : j ∈ T.reads (Function.update x j b) ↔ j ∈ T.reads x := mem_reads_update_iff T x j b
  by_cases hj : j ∈ T.reads x
  · simp [hj, hmem.mpr hj]
  · have hj' : j ∉ T.reads (Function.update x j b) := fun h => hj (hmem.mp h)
    simp only [hj, hj', ite_false, one_mul, eval_update_of_not_mem T x j b hj]

/-- Conditional expectation of the adaptive linear term: it is the `μ`-weighted sum of the
conditional expectations of the signs `sgn (x j)`, because unread coordinates have conditional
mean zero given the transcript. -/
theorem condE0_pathLin [DecidableEq α] (μ : ι → ℝ) (T : QTree ι α) (hT : ∀ x, (T.reads x).Nodup)
    (t : α) :
    condE0 T.eval (fun x => pathLin μ (T.path x)) t =
      ∑ j, μ j * condE0 T.eval (fun x => sgn (x j)) t := by
  by_cases h0 : tLaw nullLaw T.eval t = 0
  · simp [condE0, h0]
  · -- per coordinate: the read part of the numerator equals `μ j` times the sign numerator
    have key : ∀ j, ∑ x, (if T.eval x = t then nullLaw x * (if j ∈ T.reads x then μ j * sgn (x j) else 0)
        else 0) = μ j * ∑ x, (if T.eval x = t then nullLaw x * sgn (x j) else 0) := by
      intro j
      have hz : ∑ x, nullLaw x * ((if j ∈ T.reads x then 0 else 1) *
          (if T.eval x = t then 1 else 0) * sgn (x j)) = 0 :=
        expect_unread_sgn T j (fun a => if a = t then (1 : ℝ) else 0)
      have hdiff : ∀ x, (if T.eval x = t then nullLaw x * (if j ∈ T.reads x then μ j * sgn (x j) else 0)
          else 0) = μ j * (if T.eval x = t then nullLaw x * sgn (x j) else 0)
          + (-μ j) * (nullLaw x * ((if j ∈ T.reads x then 0 else 1) *
            (if T.eval x = t then 1 else 0) * sgn (x j))) := by
        intro x
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun x _ => hdiff x), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      rw [hz, mul_zero, add_zero]
    have hnum : ∑ x, (if T.eval x = t then nullLaw x * pathLin μ (T.path x) else 0) =
        ∑ j, μ j * ∑ x, (if T.eval x = t then nullLaw x * sgn (x j) else 0) := by
      have h1 : ∀ x, (if T.eval x = t then nullLaw x * pathLin μ (T.path x) else 0) =
          ∑ j, (if T.eval x = t then nullLaw x * (if j ∈ T.reads x then μ j * sgn (x j) else 0)
            else 0) := by
        intro x
        split_ifs
        · rw [pathLin_path_eq_sum μ T x (hT x), Finset.mul_sum]
        · simp
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => key j)
    unfold condE0
    simp only [Finset.sum_filter] at hnum ⊢
    rw [hnum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => mul_div_assoc _ _ _)

end QTree

end GwExponent.Algebra
