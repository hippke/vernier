-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeTV
import GwExponent.Algebra.PipeRoute

/-!
# Theorem 2.1: decoupled front end + adaptively routed footprinted bank with reuse (package `PipeCompose`)

Source: COMPOSE.md sect. 2, Thm 2.1 and its proof.

Setting: finite model `(Θ, ρ, Ω, P, P0)` with probability laws, front end `F : Ω → O`, finite bank
`T : J → Ω → Bool` with footprints `(E j, ε, ξ j)` at rates `q j`, `mass ρ (E j) ≤ δ j`, router `R` with fuel `N`,
and a **positive** alarm: `alarm ω = true → anyPass R T (F ω) ω N = true`. Then

  `P₁(alarm) ≤ (1 + ε) ∑_j q_j + ∑_j ξ_j + η(F) + Γ₀`,  `Γ₀ = E₀[min(1, ∑_{j ∈ J0(F)} δ_j)]`.

Statements.
* `alarm_le_hit`: `P₁(alarm) ≤ (1 + ε) ∑ q + ∑ ξ + hitProb ρ P F R E N` (the event `G^c` and `G ∩ A ⊆ H`).
* `hit_null_le_gamma0`: `hitProb ρ (fun _ => P0) F R E N ≤ gamma0 P0 F R δ N`.
* `compose_bound`: Thm 2.1.

Proof plan.
* `alarm_le_hit`. Pointwise in `(θ, ω)`:
  `1[alarm ω] ≤ ∑_j 1[θ ∉ E j] 1[T j ω] + 1[θ ∈ hitSet R E (F ω) N]`.
  Indeed if `alarm ω`, `pass_mem_failList` (with `bs = []`) gives `j ∈ failList` with `T j ω = true`; either
  `θ ∉ E j` (a term of the first sum is 1) or `θ ∈ E j ⊆ hitSet` (`Finset.mem_biUnion`, `List.mem_toFinset`).
  Multiply by `ρ θ * P θ ω ≥ 0`, sum (`Finset.sum_comm`), and use the footprints:
  `∑_θ ρ_θ ∑_ω P θ ω 1[θ ∉ E j] 1[T j ω] = ∑_{θ ∉ E j} ρ_θ evProb (P θ) (T j) ≤ (1 + ε) q_j + ξ_j`
  (`Finset.sum_filter`), then `Finset.sum_add_distrib`, `Finset.mul_sum`.
* `hit_null_le_gamma0`. Swap sums: `∑_θ ρ_θ ∑_ω P0 ω 1[θ ∈ hit(F ω)] = ∑_ω P0 ω · mass ρ (hit(F ω))`;
  `mass ρ (hit) ≤ ∑_{j ∈ J0} mass ρ (E j) ≤ ∑_{j ∈ J0} δ j` (`Finset.sum_biUnion_le`, `ρ ≥ 0`) and
  `mass ρ (hit) ≤ ∑_θ ρ θ = 1` (`Finset.sum_le_sum_of_subset_of_nonneg`); so `≤ min 1 (...)` (`le_min`); `P0 ≥ 0`.
* `compose_bound`. `alarm_le_hit`, then `event_le_decoup` with `A θ o = decide (θ ∈ hitSet R E o N)`
  (this is exactly `hitProb`), then `hit_null_le_gamma0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Prior mass is subadditive on unions of label sets (`ρ ≥ 0`). -/
private theorem mass_union_le' {Θ : Type*} [DecidableEq Θ] (ρ : Θ → ℝ) (hρ : ∀ θ, 0 ≤ ρ θ)
    (s t : Finset Θ) : mass ρ (s ∪ t) ≤ mass ρ s + mass ρ t := by
  unfold mass
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := ρ)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, ρ x := Finset.sum_nonneg fun x _ => hρ x
  linarith

/-- Prior mass of a union of exceptional sets is at most the sum of the masses (`ρ ≥ 0`). -/
private theorem mass_biUnion_le' {Θ ι : Type*} [DecidableEq Θ] [DecidableEq ι] (ρ : Θ → ℝ)
    (hρ : ∀ θ, 0 ≤ ρ θ) (L : Finset ι) (E : ι → Finset Θ) :
    mass ρ (L.biUnion E) ≤ ∑ j ∈ L, mass ρ (E j) := by
  induction L using Finset.induction_on with
  | empty => simp [mass]
  | insert a L ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (mass_union_le' ρ hρ _ _).trans (by linarith)

/-- Pointwise indicator bound: an alarm on `ω` forces, for every label `θ`, either a footprint
test `j` with `θ ∉ E j` and `T j ω = true`, or `θ` in the hit set of `F ω`. -/
private theorem alarm_pointwise {Θ Ω O J : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype J] [DecidableEq J]
    (R : O → List Bool → Option J) (T : J → Ω → Bool) (E : J → Finset Θ) (N : ℕ)
    (o : O) (ω : Ω) (θ : Θ) (alarm : Bool) (h : alarm = true → anyPass R T o ω N = true) :
    (if alarm = true then (1 : ℝ) else 0) ≤
      (∑ j, if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0) +
        (if θ ∈ hitSet R E o N then (1 : ℝ) else 0) := by
  have hnn1 : 0 ≤ ∑ j, (if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hnn2 : 0 ≤ (if θ ∈ hitSet R E o N then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  by_cases ha : alarm = true
  · rw [if_pos ha]
    obtain ⟨j, hj, hTj⟩ := pass_mem_failList R T o ω N [] (h ha)
    by_cases hθ : θ ∈ E j
    · have hmem : θ ∈ hitSet R E o N :=
        Finset.mem_biUnion.2 ⟨j, List.mem_toFinset.2 hj, hθ⟩
      rw [if_pos hmem]
      linarith
    · have hsingle : (if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0) ≤
          ∑ j', (if θ ∉ E j' ∧ T j' ω = true then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun j' => if θ ∉ E j' ∧ T j' ω = true then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
      rw [if_pos ⟨hθ, hTj⟩] at hsingle
      linarith
  · rw [if_neg ha]
    linarith

/-- Footprint term: the sum over labels and samples of the prior-weighted planted mass of
`{θ ∉ E, T ω}` is at most `(1 + ε) q + ξ`. -/
private theorem footprint_term {Θ Ω : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Ω]
    (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (T : Ω → Bool) (E : Finset Θ) (q ε ξ : ℝ)
    (hfoot : IsFootprint ρ P T E q ε ξ) :
    ∑ θ, ∑ ω, ρ θ * P θ ω * (if θ ∉ E ∧ T ω = true then (1 : ℝ) else 0) ≤ (1 + ε) * q + ξ := by
  have h1 : ∀ θ, ∑ ω, ρ θ * P θ ω * (if θ ∉ E ∧ T ω = true then (1 : ℝ) else 0) =
      if θ ∉ E then ρ θ * evProb (P θ) T else 0 := by
    intro θ
    by_cases hθ : θ ∈ E
    · simp [hθ]
    · simp only [hθ, not_false_eq_true, true_and, evProb, Finset.mul_sum, ite_true]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> ring
  simp only [h1]
  rw [← Finset.sum_filter]
  exact hfoot


variable {Θ Ω O J : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Ω] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]

theorem alarm_le_hit (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (hρ : IsProb ρ) (hP : ∀ θ, IsProb (P θ))
    (F : Ω → O) (T : J → Ω → Bool) (R : O → List Bool → Option J) (N : ℕ)
    (E : J → Finset Θ) (q ξ : J → ℝ) (ε : ℝ)
    (hfoot : ∀ j, IsFootprint ρ P (T j) (E j) (q j) ε (ξ j))
    (alarm : Ω → Bool) (hpos : ∀ ω, alarm ω = true → anyPass R T (F ω) ω N = true) :
    plantedProb ρ P alarm ≤ (1 + ε) * ∑ j, q j + ∑ j, ξ j + hitProb ρ P F R E N := by
  have hρ0 : ∀ θ, 0 ≤ ρ θ := hρ.1
  have hP0 : ∀ θ ω, 0 ≤ P θ ω := fun θ ω => (hP θ).1 ω
  -- planted probability as a sum of indicator-weighted terms
  have hlhs : plantedProb ρ P alarm =
      ∑ θ, ∑ ω, ρ θ * P θ ω * (if alarm ω = true then (1 : ℝ) else 0) := by
    simp only [plantedProb, evProb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  -- pointwise domination by footprint terms plus hit-set terms
  have hle : ∑ θ, ∑ ω, ρ θ * P θ ω * (if alarm ω = true then (1 : ℝ) else 0) ≤
      ∑ θ, ∑ ω, ρ θ * P θ ω *
        ((∑ j, if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0) +
          (if θ ∈ hitSet R E (F ω) N then (1 : ℝ) else 0)) := by
    refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun ω _ => ?_
    exact mul_le_mul_of_nonneg_left
      (alarm_pointwise R T E N (F ω) ω θ (alarm ω) (hpos ω)) (mul_nonneg (hρ0 θ) (hP0 θ ω))
  -- split the right-hand side into the footprint sum and the hit-set probability
  have hit_eq : hitProb ρ P F R E N = ∑ θ, ∑ ω, ρ θ * P θ ω *
      (if θ ∈ hitSet R E (F ω) N then (1 : ℝ) else 0) := by
    unfold hitProb evProb
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : θ ∈ hitSet R E (F ω) N <;> simp [h]
  have hsplit : ∑ θ, ∑ ω, ρ θ * P θ ω *
        ((∑ j, if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0) +
          (if θ ∈ hitSet R E (F ω) N then (1 : ℝ) else 0)) =
      ∑ j, (∑ θ, ∑ ω, ρ θ * P θ ω * (if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0)) +
        hitProb ρ P F R E N := by
    rw [hit_eq]
    have e1 : ∀ θ ω, ρ θ * P θ ω *
        ((∑ j, if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0) +
          (if θ ∈ hitSet R E (F ω) N then (1 : ℝ) else 0)) =
        ∑ j, ρ θ * P θ ω * (if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0) +
          ρ θ * P θ ω * (if θ ∈ hitSet R E (F ω) N then (1 : ℝ) else 0) := by
      intro θ ω
      rw [mul_add, Finset.mul_sum]
    simp only [e1, Finset.sum_add_distrib]
    congr 1
    calc ∑ θ, ∑ ω, ∑ j, ρ θ * P θ ω * (if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0)
        = ∑ θ, ∑ j, ∑ ω, ρ θ * P θ ω * (if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun θ _ => Finset.sum_comm
      _ = ∑ j, ∑ θ, ∑ ω, ρ θ * P θ ω * (if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0) :=
          Finset.sum_comm

  -- footprint bound for each test
  have hfoot_sum : ∑ j, (∑ θ, ∑ ω, ρ θ * P θ ω * (if θ ∉ E j ∧ T j ω = true then (1 : ℝ) else 0)) ≤
      ∑ j, ((1 + ε) * q j + ξ j) :=
    Finset.sum_le_sum fun j _ => footprint_term ρ P (T j) (E j) (q j) ε (ξ j) (hfoot j)
  have hfoot_eq : ∑ j, ((1 + ε) * q j + ξ j) = (1 + ε) * ∑ j, q j + ∑ j, ξ j := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hlhs]
  linarith [hle, hsplit, hfoot_sum, hfoot_eq]

theorem hit_null_le_gamma0 (ρ : Θ → ℝ) (hρ : IsProb ρ) (P0 : Ω → ℝ) (hP0 : IsProb P0)
    (F : Ω → O) (R : O → List Bool → Option J) (N : ℕ) (E : J → Finset Θ) (δ : J → ℝ)
    (hδ : ∀ j, mass ρ (E j) ≤ δ j) :
    hitProb ρ (fun _ => P0) F R E N ≤ gamma0 P0 F R δ N := by
  have hρ0 : ∀ θ, 0 ≤ ρ θ := hρ.1
  -- swap the sums: the hit probability is the P0-average of the prior mass of the hit set
  have hswap : hitProb ρ (fun _ => P0) F R E N =
      ∑ ω, P0 ω * mass ρ (hitSet R E (F ω) N) := by
    unfold hitProb evProb mass
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [decide_eq_true_eq, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun θ _ => mul_comm _ _
  -- the prior mass of the hit set is at most `min 1 (∑_{j ∈ J0} δ_j)`
  have hmass : ∀ ω, mass ρ (hitSet R E (F ω) N) ≤
      min 1 (∑ j ∈ (failList R (F ω) N []).toFinset, δ j) := by
    intro ω
    refine le_min ?_ ?_
    · unfold mass
      calc ∑ θ ∈ hitSet R E (F ω) N, ρ θ ≤ ∑ θ, ρ θ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun θ _ _ => hρ0 θ)
        _ = 1 := hρ.2
    · unfold hitSet
      calc mass ρ ((failList R (F ω) N []).toFinset.biUnion E)
          ≤ ∑ j ∈ (failList R (F ω) N []).toFinset, mass ρ (E j) :=
            mass_biUnion_le' ρ hρ0 _ E
        _ ≤ ∑ j ∈ (failList R (F ω) N []).toFinset, δ j :=
            Finset.sum_le_sum fun j _ => hδ j
  rw [hswap]
  unfold gamma0
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hmass ω) (hP0.1 ω)

/-- **COMPOSE Thm 2.1.** -/
theorem compose_bound (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (hρ : IsProb ρ)
    (hP : ∀ θ, IsProb (P θ)) (hP0 : IsProb P0)
    (F : Ω → O) (T : J → Ω → Bool) (R : O → List Bool → Option J) (N : ℕ)
    (E : J → Finset Θ) (q ξ δ : J → ℝ) (ε : ℝ)
    (hfoot : ∀ j, IsFootprint ρ P (T j) (E j) (q j) ε (ξ j)) (hδ : ∀ j, mass ρ (E j) ≤ δ j)
    (alarm : Ω → Bool) (hpos : ∀ ω, alarm ω = true → anyPass R T (F ω) ω N = true) :
    plantedProb ρ P alarm ≤
      (1 + ε) * ∑ j, q j + ∑ j, ξ j + decoupDist ρ P P0 F + gamma0 P0 F R δ N := by
  have h1 := alarm_le_hit ρ P hρ hP F T R N E q ξ ε hfoot alarm hpos
  -- decoupling: the planted hit probability is at most the null hit probability plus `η(F)`
  have h2 : ∑ θ, ρ θ * evProb (P θ) (fun ω => decide (θ ∈ hitSet R E (F ω) N)) ≤
      decoupDist ρ P P0 F + ∑ θ, ρ θ * evProb P0 (fun ω => decide (θ ∈ hitSet R E (F ω) N)) :=
    event_le_decoup ρ P P0 (fun θ => (hP θ).2) hP0.2 F (fun θ o => decide (θ ∈ hitSet R E o N))
  have h3 := hit_null_le_gamma0 ρ hρ P0 hP0 F R N E δ hδ
  have h1' : plantedProb ρ P alarm ≤ (1 + ε) * ∑ j, q j + ∑ j, ξ j +
      ∑ θ, ρ θ * evProb (P θ) (fun ω => decide (θ ∈ hitSet R E (F ω) N)) := h1
  have h3' : ∑ θ, ρ θ * evProb P0 (fun ω => decide (θ ∈ hitSet R E (F ω) N)) ≤
      gamma0 P0 F R δ N := h3
  linarith

end GwExponent.Algebra
