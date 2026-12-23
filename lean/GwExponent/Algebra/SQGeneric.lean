-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQTree

/-!
# The generic SQ lower bound (package `SQGeneric`)

Source: SQ.md sect. 2.1, Theorem 1. Setting: finite label set `Θ` (uniform, non-empty), arbitrary query type `Q`,
null values `e0 : Q → ℝ`, an oracle family `a : Θ → Q → ℝ` and bad sets `bad P` with `|bad P| ≤ ε |Θ|`, such that
`a θ P = e0 P` whenever `θ ∉ bad P` (e.g. `lazyOracle` with `badSet`). A randomized algorithm `(ρ, A)` with depth
`≤ q`, false-alarm probability `≤ α0` against the null oracle `e0` and average miss probability `≤ α1` against the
family `a`, satisfies `1 - α0 - α1 ≤ q ε` (for `ε ≥ 0`).

Statements.
* `lazyOracle_eq_of_not_mem`: the standard lazy oracle answers the null value off its bad set.
* `lazyOracle_valid`: it is a valid oracle (`|answer - truth| ≤ T P`) when `T ≥ 0`.
* `card_run_ne_le`: for one tree, `#{θ : run (a θ) ≠ run e0} ≤ q ε |Θ|` (for `ε ≥ 0`).
* `sq_generic`: Theorem 1 (with the actual error probabilities); `sq_generic_alpha`: with bounds `α0`, `α1`.

Proof plan.
* `lazyOracle_eq_of_not_mem`: `simp [badSet, lazyOracle]` and `not_lt`.
* `lazyOracle_valid`: `unfold lazyOracle; split_ifs`; first case `abs_sub_comm`, second `simp [hT]`.
* `card_run_ne_le`: the filter is contained in `(t.path e0).toFinset.biUnion bad`: if `θ` is in no `bad P`
  for `P` on the null path, then `a θ P = e0 P` there and `SQTree.run_congr` gives equal outputs (contrapose).
  `Finset.card_le_card`, `Finset.card_biUnion_le`, then each term `≤ ε |Θ|` (`Finset.sum_le_card_nsmul`) and
  `(t.path e0).toFinset.card ≤ (t.path e0).length ≤ q` (`List.toFinset_card_le`, `SQTree.path_length_le`).
  The hypothesis `hε : 0 ≤ ε` is needed (added 2026-12-23): without it the statements are false, e.g. for
  empty `Q`, a leaf tree, `q = 1` and `ε = -1` the bound reads `0 ≤ -1`. (Implemented proof: induction on
  `DepthLe`; at a node the filter lies in `bad P ∪ filter(child k (e0 P))`, `card_union_le`, `hbad P`, IH.)
* `sq_generic`: write `1 - accProb ρ A (a θ) = ∑ ρ r [run (A r) (a θ) = false]` (`hρ1`, `Finset.mul_sum`,
  `Bool` case split), then for each `r`:
  `[run (a θ) = false] ≥ [run e0 = false] - [run (a θ) ≠ run e0]`. Average over `θ` (`eθ` linear,
  `Finset.sum_comm`), use `card_run_ne_le` divided by `|Θ| > 0` (`Fintype.card_pos`), multiply by `ρ r ≥ 0`
  and sum (`hρ1`). `linarith` at the end.
* `sq_generic_alpha`: `linarith [sq_generic ...]`.
-/

open Finset

namespace GwExponent.Algebra

variable {Q Θ R : Type*} [Fintype Θ] [Fintype R]

theorem lazyOracle_eq_of_not_mem (e0 : Q → ℝ) (e : Θ → Q → ℝ) (T : Q → ℝ) (θ : Θ) (P : Q)
    (h : θ ∉ badSet e0 e T P) : lazyOracle e0 e T θ P = e0 P := by
  have h' : |e θ P - e0 P| ≤ T P := by
    simpa [badSet] using h
  simp [lazyOracle, h']

theorem lazyOracle_valid (e0 : Q → ℝ) (e : Θ → Q → ℝ) (T : Q → ℝ) (hT : ∀ P, 0 ≤ T P) (θ : Θ) (P : Q) :
    |lazyOracle e0 e T θ P - e θ P| ≤ T P := by
  unfold lazyOracle
  split_ifs with h1
  · rw [abs_sub_comm]
    exact h1
  · simp [hT P]

theorem card_run_ne_le (e0 : Q → ℝ) (a : Θ → Q → ℝ) (bad : Q → Finset Θ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ P, ((bad P).card : ℝ) ≤ ε * Fintype.card Θ)
    (hlazy : ∀ θ P, θ ∉ bad P → a θ P = e0 P) (t : SQTree Q) {q : ℕ} (ht : t.DepthLe q) :
    ((univ.filter (fun θ => (t.run (a θ)) ≠ t.run e0)).card : ℝ) ≤ q * ε * Fintype.card Θ := by
  classical
  induction ht with
  | leaf b q =>
    have hE : univ.filter (fun θ => (SQTree.leaf b).run (a θ) ≠ (SQTree.leaf b).run e0) = ∅ := by
      ext θ
      simp [SQTree.run]
    rw [hE, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (Nat.cast_nonneg _)
  | node P k q h ih =>
    have hsub : univ.filter (fun θ => (SQTree.node P k).run (a θ) ≠ (SQTree.node P k).run e0) ⊆
        bad P ∪ univ.filter (fun θ => (k (e0 P)).run (a θ) ≠ (k (e0 P)).run e0) := by
      intro θ hθ
      rw [Finset.mem_filter] at hθ
      by_cases hb : θ ∈ bad P
      · exact Finset.mem_union_left _ hb
      · apply Finset.mem_union_right
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hlazy θ P hb
        have hθ2 := hθ.2
        simp only [SQTree.run, h1] at hθ2
        exact hθ2
    have h1 : ((univ.filter (fun θ => (SQTree.node P k).run (a θ) ≠ (SQTree.node P k).run e0)).card : ℝ)
        ≤ ((bad P ∪ univ.filter (fun θ => (k (e0 P)).run (a θ) ≠ (k (e0 P)).run e0)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : ((bad P ∪ univ.filter (fun θ => (k (e0 P)).run (a θ) ≠ (k (e0 P)).run e0)).card : ℝ)
        ≤ (bad P).card + (univ.filter (fun θ => (k (e0 P)).run (a θ) ≠ (k (e0 P)).run e0)).card := by
      exact_mod_cast Finset.card_union_le _ _
    have h3 := hbad P
    have h4 := ih (e0 P)
    have h5 : ((q + 1 : ℕ) : ℝ) * ε * (Fintype.card Θ : ℝ) = ε * Fintype.card Θ + q * ε * Fintype.card Θ := by
      push_cast; ring
    rw [h5]
    linarith

/-- SQ.md Theorem 1. -/
theorem sq_generic [Nonempty Θ] (e0 : Q → ℝ) (a : Θ → Q → ℝ) (bad : Q → Finset Θ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ P, ((bad P).card : ℝ) ≤ ε * Fintype.card Θ)
    (hlazy : ∀ θ P, θ ∉ bad P → a θ P = e0 P)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree Q) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) :
    1 - accProb ρ A e0 - eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ q * ε := by
  classical
  have hZ : (0:ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  have hmiss : ∀ θ, 1 - accProb ρ A (a θ) = ∑ r, ρ r * (1 - (if (A r).run (a θ) then (1:ℝ) else 0)) := by
    intro θ
    unfold accProb
    simp only [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hρ1]
  have hpt : ∀ r θ, (1 - (if (A r).run e0 then (1:ℝ) else 0)) -
      (if (A r).run (a θ) ≠ (A r).run e0 then (1:ℝ) else 0) ≤ 1 - (if (A r).run (a θ) then (1:ℝ) else 0) := by
    intro r θ
    cases h1 : (A r).run e0 <;> cases h2 : (A r).run (a θ) <;> simp [h1, h2]
  have hX : ∑ r, ρ r * ((Fintype.card Θ : ℝ) * (1 - (if (A r).run e0 then (1:ℝ) else 0)) -
      ((univ.filter (fun θ => (A r).run (a θ) ≠ (A r).run e0)).card : ℝ)) ≤ ∑ θ, (1 - accProb ρ A (a θ)) := by
    calc ∑ r, ρ r * ((Fintype.card Θ : ℝ) * (1 - (if (A r).run e0 then (1:ℝ) else 0)) -
          ((univ.filter (fun θ => (A r).run (a θ) ≠ (A r).run e0)).card : ℝ))
        = ∑ r, ∑ θ, ρ r * ((1 - (if (A r).run e0 then (1:ℝ) else 0)) -
            (if (A r).run (a θ) ≠ (A r).run e0 then (1:ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.sum_boole]
      _ = ∑ θ, ∑ r, ρ r * ((1 - (if (A r).run e0 then (1:ℝ) else 0)) -
            (if (A r).run (a θ) ≠ (A r).run e0 then (1:ℝ) else 0)) := Finset.sum_comm
      _ ≤ ∑ θ, (1 - accProb ρ A (a θ)) := by
          apply Finset.sum_le_sum
          intro θ _
          rw [hmiss θ]
          apply Finset.sum_le_sum
          intro r _
          exact mul_le_mul_of_nonneg_left (hpt r θ) (hρ0 r)
  have hcard : ∀ r, ((univ.filter (fun θ => (A r).run (a θ) ≠ (A r).run e0)).card : ℝ) ≤
      q * ε * Fintype.card Θ := fun r => card_run_ne_le e0 a bad hε hbad hlazy (A r) (hA r)
  have e1 : ∑ r, ρ r * ((Fintype.card Θ : ℝ) * (1 - (if (A r).run e0 then (1:ℝ) else 0)) -
      ((univ.filter (fun θ => (A r).run (a θ) ≠ (A r).run e0)).card : ℝ)) =
      (Fintype.card Θ : ℝ) * ∑ r, ρ r * (1 - (if (A r).run e0 then (1:ℝ) else 0)) -
        ∑ r, ρ r * ((univ.filter (fun θ => (A r).run (a θ) ≠ (A r).run e0)).card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have e2 : ∑ r, ρ r * (1 - (if (A r).run e0 then (1:ℝ) else 0)) = 1 - accProb ρ A e0 := by
    unfold accProb
    simp only [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hρ1]
  have e3 : ∑ r, ρ r * ((univ.filter (fun θ => (A r).run (a θ) ≠ (A r).run e0)).card : ℝ) ≤
      ∑ r, ρ r * ((q:ℝ) * ε * Fintype.card Θ) :=
    Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hcard r) (hρ0 r))
  have e4 : ∑ r, ρ r * ((q:ℝ) * ε * Fintype.card Θ) = (q:ℝ) * ε * Fintype.card Θ := by
    rw [← Finset.sum_mul, hρ1, one_mul]
  have hmain : (Fintype.card Θ : ℝ) * (1 - accProb ρ A e0) - ∑ θ, (1 - accProb ρ A (a θ)) ≤
      (q:ℝ) * ε * Fintype.card Θ := by
    have := hX
    rw [e1, e2] at this
    linarith
  simp only [eθ]
  have h6 : 1 - accProb ρ A e0 - (∑ θ, (1 - accProb ρ A (a θ))) / (Fintype.card Θ : ℝ) =
      ((Fintype.card Θ : ℝ) * (1 - accProb ρ A e0) - ∑ θ, (1 - accProb ρ A (a θ))) / (Fintype.card Θ : ℝ) := by
    field_simp
  rw [h6, div_le_iff₀ hZ]
  linarith

theorem sq_generic_alpha [Nonempty Θ] (e0 : Q → ℝ) (a : Θ → Q → ℝ) (bad : Q → Finset Θ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ P, ((bad P).card : ℝ) ≤ ε * Fintype.card Θ)
    (hlazy : ∀ θ P, θ ∉ bad P → a θ P = e0 P)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree Q) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A e0 ≤ α0) (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    1 - α0 - α1 ≤ q * ε := by
  linarith [sq_generic e0 a bad hε hbad hlazy ρ hρ0 hρ1 A hA]

end GwExponent.Algebra
