-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs

/-!
# Union form of the generic SQ theorem (package `AdtUnion`, ADT Lemma 3.1)

Source: `ADT.md` Lemma 3.1 (union form of SQ.md Thm 1; part SQ's `sq_generic` charges `q ε`).

Statement. For any oracle family `a θ` that answers the null value `e0 P` off a bad set `bad P`, a label on which the
run differs from the null run lies in the union of the bad sets of the queries on the **null** path
(`run_ne_mem_pathBad`), hence `1 - P₀(accept) - E_θ P_θ(reject) ≤ ∑_r ρ_r |pathBad_r| / |Θ|` (`sq_union`).

Proof plan.
* `mem_pathBad`: `θ ∈ pathBad bad t a ↔ ∃ P ∈ t.path a, θ ∈ bad P` (induction on the list: `List.foldr_cons`,
  `Finset.mem_union`). `pathBad_subset` from it.
* `run_ne_mem_pathBad`: induction on `t` (as `SQGeneric.card_run_ne_le`): node `P k`: if `θ ∈ bad P` done (head of the
  null path); else `a θ P = e0 P` (`hlazy`), so both runs continue in `k (e0 P)`; IH; `SQTree.path` cons.
* `sq_union`: as `SQGeneric.sq_generic` with the per-seed count `|{θ : run_r(a θ) ≠ run_r e0}| ≤ |pathBad_r|`
  (`Finset.card_le_card` + `run_ne_mem_pathBad`) instead of `q ε |Θ|`: pointwise
  `1 - [run e0] - [run aθ ≠ run e0] ≤ 1 - [run aθ]`, average over `θ` (`eθ`, `Finset.sum_boole`), then over `r`
  (`hρ0`, `hρ1`, `Finset.sum_le_sum`).
-/

open Finset

namespace GwExponent.Algebra

variable {Q Θ R : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype R]

/-- Unfolding of `pathBad` at a node: the bad set of the query, united with the bad sets of the rest of the run. -/
private theorem pathBad_node (bad : Q → Finset Θ) (P : Q) (k : ℝ → SQTree Q) (a : Q → ℝ) :
    pathBad bad (SQTree.node P k) a = bad P ∪ pathBad bad (k (a P)) a := by
  simp [pathBad, SQTree.path]

/-- A label lies in the union of the bad sets of the queries on the run (`pathBad`) iff it lies in the bad set of
some query asked on that run. -/
theorem mem_pathBad (bad : Q → Finset Θ) (t : SQTree Q) (a : Q → ℝ) (θ : Θ) :
    θ ∈ pathBad bad t a ↔ ∃ P ∈ t.path a, θ ∈ bad P := by
  induction t with
  | leaf b => simp [pathBad, SQTree.path]
  | node P k ih =>
    rw [pathBad_node, Finset.mem_union, ih (a P)]
    constructor
    · rintro (hb | ⟨Q', hQ', hθ⟩)
      · exact ⟨P, by simp [SQTree.path], hb⟩
      · exact ⟨Q', List.mem_cons_of_mem _ hQ', hθ⟩
    · rintro ⟨Q', hQ', hθ⟩
      rcases List.mem_cons.mp hQ' with rfl | hQ''
      · exact Or.inl hθ
      · exact Or.inr ⟨Q', hQ'', hθ⟩

/-- If every query on the run is bad for at most the set `U`, the union of the bad sets lies in `U`. -/
theorem pathBad_subset (bad : Q → Finset Θ) (t : SQTree Q) (a : Q → ℝ) (U : Finset Θ)
    (h : ∀ P ∈ t.path a, bad P ⊆ U) : pathBad bad t a ⊆ U := by
  intro θ hθ
  obtain ⟨P, hP, hθP⟩ := (mem_pathBad bad t a θ).mp hθ
  exact h P hP hθP

/-- A label on which the run differs from the null run lies in the union of the bad sets of the queries asked on
the null path (lazy oracles agree with `e0` off the bad sets). -/
theorem run_ne_mem_pathBad (e0 : Q → ℝ) (a : Θ → Q → ℝ) (bad : Q → Finset Θ)
    (hlazy : ∀ θ P, θ ∉ bad P → a θ P = e0 P) (t : SQTree Q) (θ : Θ) (h : t.run (a θ) ≠ t.run e0) :
    θ ∈ pathBad bad t e0 := by
  revert h
  induction t with
  | leaf b => intro h; exact absurd (show (SQTree.leaf b).run (a θ) = (SQTree.leaf b).run e0 from rfl) h
  | node P k ih =>
    intro h
    rw [mem_pathBad]
    by_cases hb : θ ∈ bad P
    · exact ⟨P, by simp [SQTree.path], hb⟩
    · have h1 := hlazy θ P hb
      have h2 : (k (e0 P)).run (a θ) ≠ (k (e0 P)).run e0 := by
        simpa [SQTree.run, h1] using h
      obtain ⟨Q', hQ', hθQ'⟩ := (mem_pathBad bad (k (e0 P)) e0 θ).mp (ih (e0 P) h2)
      exact ⟨Q', List.mem_cons_of_mem _ hQ', hθQ'⟩

/-- **ADT Lemma 3.1.** -/
theorem sq_union [Nonempty Θ] (e0 : Q → ℝ) (a : Θ → Q → ℝ) (bad : Q → Finset Θ)
    (hlazy : ∀ θ P, θ ∉ bad P → a θ P = e0 P)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1) (A : R → SQTree Q) :
    1 - accProb ρ A e0 - eθ (fun θ => 1 - accProb ρ A (a θ)) ≤
      ∑ r, ρ r * (((pathBad bad (A r) e0).card : ℝ) / Fintype.card Θ) := by
  have hZ : (0:ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  -- miss probability of a label as a sum over the seeds
  have hmiss : ∀ θ, 1 - accProb ρ A (a θ) = ∑ r, ρ r * (1 - (if (A r).run (a θ) then (1:ℝ) else 0)) := by
    intro θ
    unfold accProb
    simp only [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hρ1]
  have hnull : 1 - accProb ρ A e0 = ∑ r, ρ r * (1 - (if (A r).run e0 then (1:ℝ) else 0)) := by
    unfold accProb
    simp only [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hρ1]
  -- pointwise: false alarm minus changed label is at most the miss indicator
  have hpt : ∀ r θ, (1 - (if (A r).run e0 then (1:ℝ) else 0)) -
      (if (A r).run (a θ) ≠ (A r).run e0 then (1:ℝ) else 0) ≤ 1 - (if (A r).run (a θ) then (1:ℝ) else 0) := by
    intro r θ
    cases h1 : (A r).run e0 <;> cases h2 : (A r).run (a θ) <;> simp [h1, h2]
  -- per seed: the labels that change the run lie in the bad sets of the null path
  have hcount : ∀ r, (Fintype.card Θ : ℝ) * (1 - (if (A r).run e0 then (1:ℝ) else 0)) -
      ∑ θ, (1 - (if (A r).run (a θ) then (1:ℝ) else 0)) ≤ ((pathBad bad (A r) e0).card : ℝ) := by
    intro r
    have h1 : ∑ θ, ((1 - (if (A r).run e0 then (1:ℝ) else 0)) -
        (if (A r).run (a θ) ≠ (A r).run e0 then (1:ℝ) else 0)) ≤
        ∑ θ, (1 - (if (A r).run (a θ) then (1:ℝ) else 0)) :=
      Finset.sum_le_sum (fun θ _ => hpt r θ)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_boole] at h1
    have h2 : ((univ.filter (fun θ => (A r).run (a θ) ≠ (A r).run e0)).card : ℝ) ≤
        ((pathBad bad (A r) e0).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro θ hθ
      exact run_ne_mem_pathBad e0 a bad hlazy (A r) θ (Finset.mem_filter.mp hθ).2
    linarith
  -- per seed, divided by the number of labels
  have hterm : ∀ r, (1 - (if (A r).run e0 then (1:ℝ) else 0)) -
      (∑ θ, (1 - (if (A r).run (a θ) then (1:ℝ) else 0))) / Fintype.card Θ ≤
      ((pathBad bad (A r) e0).card : ℝ) / Fintype.card Θ := by
    intro r
    have hc := hcount r
    have hZ' : (Fintype.card Θ : ℝ) ≠ 0 := ne_of_gt hZ
    have e : (1 - (if (A r).run e0 then (1:ℝ) else 0)) -
        (∑ θ, (1 - (if (A r).run (a θ) then (1:ℝ) else 0))) / Fintype.card Θ =
        ((Fintype.card Θ : ℝ) * (1 - (if (A r).run e0 then (1:ℝ) else 0)) -
          ∑ θ, (1 - (if (A r).run (a θ) then (1:ℝ) else 0))) / Fintype.card Θ := by
      field_simp
    rw [e]
    gcongr
  have hS : ∑ θ, (1 - accProb ρ A (a θ)) =
      ∑ r, ρ r * ∑ θ, (1 - (if (A r).run (a θ) then (1:ℝ) else 0)) := by
    rw [Finset.sum_congr rfl (fun θ _ => hmiss θ), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r _ => by rw [Finset.mul_sum])
  have hL : 1 - accProb ρ A e0 - eθ (fun θ => 1 - accProb ρ A (a θ)) =
      ∑ r, ρ r * ((1 - (if (A r).run e0 then (1:ℝ) else 0)) -
        (∑ θ, (1 - (if (A r).run (a θ) then (1:ℝ) else 0))) / Fintype.card Θ) := by
    unfold eθ
    rw [hnull, hS, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun r _ => by ring)
  rw [hL]
  exact Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hterm r) (hρ0 r))

end GwExponent.Algebra
