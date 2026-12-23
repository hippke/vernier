-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeCompose

/-!
# Thm 2.1 remarks and Cor. 2.2 (a): executed list, non-adaptive routers, cost form (package `PipeCost`)

Source: COMPOSE.md Thm 2.1 ("Moreover Γ₀ ≤ E₀[∑_{j∈J} δ_j] + P₀(some evaluated test passes) ... Γ₀ = E₀ min(1, ∑_J δ_j) if the
router ignores test results") and Cor. 2.2 (a).

Statements (`δ ≥ 0`).
* `sum_toFinset_le_sum_map`: `∑_{j ∈ l.toFinset} δ j ≤ (l.map δ).sum`.
* `gamma0_le_cost`: `Γ₀ ≤ E₀[∑_{executed} δ] + P₀(anyPass)` (executed list counted with multiplicity).
* `gamma0_nonadaptive`: for a router that ignores results, `Γ₀ = E₀[min(1, ∑_{j ∈ executed.toFinset} δ_j)]`.
* `compose_cost` (Cor. 2.2 (a)): if `δ_j ≤ φ c_j` then
  `P₁(alarm) - (1+ε)∑q - ∑ξ - η - P₀(anyPass) ≤ φ E₀[∑_{executed} c]`.
* `compose_cost_nonadaptive`: the same without the `P₀(anyPass)` term for a router that ignores results.

Proof plan.
* `sum_toFinset_le_sum_map`: induction on `l`; `List.toFinset_cons`, `Finset.sum_insert_of_eq_zero_if_not_mem`
  or case on `a ∈ l.toFinset` (`Finset.insert_eq_of_mem`, `Finset.sum_insert`), `δ a ≥ 0`.
* `gamma0_le_cost`: pointwise in `ω`. If `anyPass` is true, `min 1 _ ≤ 1` and the cost sum is `≥ 0`
  (`List.sum_nonneg`). Otherwise `runList_fst_of_noPass` (with `bs = []`) identifies the executed tests with
  `failList`, `min 1 x ≤ x`, and `sum_toFinset_le_sum_map` (`List.map_map`). Multiply by `P0 ω ≥ 0` and sum;
  `evProb` unfolds to `∑ ω, if _ then P0 ω else 0`.
* `gamma0_nonadaptive`: `runList_fst_nonadaptive`, rewrite inside the sum.
* `compose_cost`: `compose_bound`, `gamma0_le_cost`, and `(l.map δ).sum ≤ φ (l.map c).sum`
  (`List.sum_le_sum`, `List.sum_map_mul_left`), `Finset.mul_sum`.
* `compose_cost_nonadaptive`: `compose_bound`, `gamma0_nonadaptive`, `min 1 x ≤ x`, `sum_toFinset_le_sum_map`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Summing over the distinct elements of a list is at most summing over the list with multiplicity
(the weights `δ` are nonnegative). -/
theorem sum_toFinset_le_sum_map {J : Type*} [DecidableEq J] (δ : J → ℝ) (hδ0 : ∀ j, 0 ≤ δ j) :
    ∀ l : List J, ∑ j ∈ l.toFinset, δ j ≤ (l.map δ).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem h]
      linarith [hδ0 a]
    · rw [Finset.sum_insert h]
      linarith

variable {Θ Ω O J : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Ω] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]

/-- Termwise comparison of weighted list sums: `δ ≤ φ c` entrywise gives `∑ δ ≤ φ ∑ c` on lists. -/
private theorem list_sum_map_le (δ c : J → ℝ) (φ : ℝ) (hδc : ∀ j, δ j ≤ φ * c j) :
    ∀ l : List J, (l.map δ).sum ≤ φ * (l.map c).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add]
    linarith [hδc a]

/-- Cost sum over the executed lists, weighted by the null law, is at most `φ` times the `c`-cost. -/
private theorem cost_sum_le (P0 : Ω → ℝ) (hP0 : IsProb P0) (F : Ω → O) (T : J → Ω → Bool)
    (R : O → List Bool → Option J) (N : ℕ) (δ c : J → ℝ) (φ : ℝ) (hδc : ∀ j, δ j ≤ φ * c j) :
    ∑ ω, P0 ω * ((runList R T (F ω) ω N []).map (fun p => δ p.1)).sum ≤
      φ * ∑ ω, P0 ω * ((runList R T (F ω) ω N []).map (fun p => c p.1)).sum := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have h := list_sum_map_le (fun p => δ p.1) (fun p => c p.1) φ (fun p => hδc p.1)
    ((runList R T (F ω) ω N []))
  have h2 := mul_le_mul_of_nonneg_left h (hP0.1 ω)
  linarith

theorem gamma0_le_cost (P0 : Ω → ℝ) (hP0 : IsProb P0) (F : Ω → O) (T : J → Ω → Bool)
    (R : O → List Bool → Option J) (N : ℕ) (δ : J → ℝ) (hδ0 : ∀ j, 0 ≤ δ j) :
    gamma0 P0 F R δ N ≤
      ∑ ω, P0 ω * ((runList R T (F ω) ω N []).map (fun p => δ p.1)).sum +
        evProb P0 (fun ω => anyPass R T (F ω) ω N) := by
  unfold gamma0 evProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  -- the executed-list cost is nonnegative
  have hS : 0 ≤ ((runList R T (F ω) ω N []).map (fun p => δ p.1)).sum := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    exact hδ0 _
  by_cases hA : anyPass R T (F ω) ω N = true
  · -- some executed test passes: the indicator is `P0 ω` and `min 1 _ ≤ 1`
    rw [if_pos hA]
    have h1 := mul_le_mul_of_nonneg_left (min_le_left 1 (∑ j ∈ (failList R (F ω) N []).toFinset, δ j))
      (hP0.1 ω)
    linarith [mul_nonneg (hP0.1 ω) hS]
  · -- no executed test passes: the executed tests are the fail-assumed list
    rw [if_neg hA]
    have hA' : (runList R T (F ω) ω N []).any (fun p => p.2) = false := by
      unfold anyPass at hA
      simpa using hA
    have hfst := runList_fst_of_noPass R T (F ω) ω N [] hA'
    have hx : ∑ j ∈ (failList R (F ω) N []).toFinset, δ j ≤
        ((runList R T (F ω) ω N []).map (fun p => δ p.1)).sum := by
      have h := sum_toFinset_le_sum_map δ hδ0 ((runList R T (F ω) ω N []).map Prod.fst)
      rw [List.map_map] at h
      rw [hfst] at h
      exact h
    have h2 := mul_le_mul_of_nonneg_left ((min_le_right 1 _).trans hx) (hP0.1 ω)
    linarith

theorem gamma0_nonadaptive (P0 : Ω → ℝ) (F : Ω → O) (T : J → Ω → Bool)
    (R : O → List Bool → Option J) (N : ℕ) (δ : J → ℝ)
    (hna : ∀ o (bs bs' : List Bool), bs.length = bs'.length → R o bs = R o bs') :
    gamma0 P0 F R δ N =
      ∑ ω, P0 ω * min 1 (∑ j ∈ ((runList R T (F ω) ω N []).map Prod.fst).toFinset, δ j) := by
  unfold gamma0
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [runList_fst_nonadaptive R T (F ω) ω (hna (F ω)) N []]

/-- **COMPOSE Cor. 2.2 (a)**, cost form with the executed list. -/
theorem compose_cost (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (hρ : IsProb ρ)
    (hP : ∀ θ, IsProb (P θ)) (hP0 : IsProb P0)
    (F : Ω → O) (T : J → Ω → Bool) (R : O → List Bool → Option J) (N : ℕ)
    (E : J → Finset Θ) (q ξ δ c : J → ℝ) (ε φ : ℝ)
    (hfoot : ∀ j, IsFootprint ρ P (T j) (E j) (q j) ε (ξ j)) (hδ : ∀ j, mass ρ (E j) ≤ δ j)
    (hδ0 : ∀ j, 0 ≤ δ j) (hδc : ∀ j, δ j ≤ φ * c j)
    (alarm : Ω → Bool) (hpos : ∀ ω, alarm ω = true → anyPass R T (F ω) ω N = true) :
    plantedProb ρ P alarm - (1 + ε) * ∑ j, q j - ∑ j, ξ j - decoupDist ρ P P0 F -
        evProb P0 (fun ω => anyPass R T (F ω) ω N) ≤
      φ * ∑ ω, P0 ω * ((runList R T (F ω) ω N []).map (fun p => c p.1)).sum := by
  have hb := compose_bound ρ P P0 hρ hP hP0 F T R N E q ξ δ ε hfoot hδ alarm hpos
  have hc := gamma0_le_cost P0 hP0 F T R N δ hδ0
  have hs := cost_sum_le P0 hP0 F T R N δ c φ hδc
  linarith

/-- Cor. 2.2 (a) for a shortlist fixed before verification (router ignores results). -/
theorem compose_cost_nonadaptive (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (hρ : IsProb ρ)
    (hP : ∀ θ, IsProb (P θ)) (hP0 : IsProb P0)
    (F : Ω → O) (T : J → Ω → Bool) (R : O → List Bool → Option J) (N : ℕ)
    (hna : ∀ o (bs bs' : List Bool), bs.length = bs'.length → R o bs = R o bs')
    (E : J → Finset Θ) (q ξ δ c : J → ℝ) (ε φ : ℝ)
    (hfoot : ∀ j, IsFootprint ρ P (T j) (E j) (q j) ε (ξ j)) (hδ : ∀ j, mass ρ (E j) ≤ δ j)
    (hδ0 : ∀ j, 0 ≤ δ j) (hδc : ∀ j, δ j ≤ φ * c j)
    (alarm : Ω → Bool) (hpos : ∀ ω, alarm ω = true → anyPass R T (F ω) ω N = true) :
    plantedProb ρ P alarm - (1 + ε) * ∑ j, q j - ∑ j, ξ j - decoupDist ρ P P0 F ≤
      φ * ∑ ω, P0 ω * ((runList R T (F ω) ω N []).map (fun p => c p.1)).sum := by
  have hb := compose_bound ρ P P0 hρ hP hP0 F T R N E q ξ δ ε hfoot hδ alarm hpos
  have hle : gamma0 P0 F R δ N ≤
      ∑ ω, P0 ω * ((runList R T (F ω) ω N []).map (fun p => δ p.1)).sum := by
    rw [gamma0_nonadaptive P0 F T R N δ hna]
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hP0.1 ω)
    have h := sum_toFinset_le_sum_map δ hδ0 ((runList R T (F ω) ω N []).map Prod.fst)
    rw [List.map_map] at h
    exact (min_le_right _ _).trans h
  have hs := cost_sum_le P0 hP0 F T R N δ c φ hδc
  linarith

end GwExponent.Algebra
