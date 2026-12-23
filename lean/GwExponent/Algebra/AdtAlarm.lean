-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDesig

/-!
# The alarm theorem (package `AdtAlarm`, ADT Thm 4.2)

Source: `ADT.md` sect. 4, Def 4.1, Thm 4.2.

Setting. Finite labels `Θ` (non-empty), arbitrary laws `P0`, `P θ` on the cube (`IsProb`; not necessarily product laws),
coins `r` with weights `ρ`, for each `r` a comparison tree `T r` (any arithmetic, any reuse) on the input `sgn ∘ x`, a
designation `des r`, and for each comparison `i < Q_r = dCount` of the designated path an alarm footprint
`(rate r i, E r i)`: `P0(dev_i) ≤ rate`, `P_θ(dev_i) ≤ rate` for `θ ∉ E r i` (ADT (TF)).

Statements.
* `alarm_null_stay`: `P0(no deviation on π₀) ≥ 1 - ∑_i rate r i`.
* `alarm_theorem`: if `∑_i rate r i ≤ α` for every `r` and the acceptance gap `E_θ P_θ(acc) - P0(acc) ≥ Δ`, then
  `Δ - α ≤ ∑_r ρ_r |⋃_{i < Q_r} E r i| / |Θ|`. Nothing is assumed about comparisons off `π₀` or after the first alarm.

Proof plan (seed `r`; `Dev x = ∃ i < Q, devAt i (sgn ∘ x)`).
* `evProb` facts: monotone for non-negative laws, union bound `evProb P (∃ i ∈ s, A i) ≤ ∑_{i ∈ s} evProb P (A i)`
  (induction on `s`, `Finset.sum_insert`), `evProb P (fun _ => true) = 1`, complement `evProb P A + evProb P (!A) = 1`.
* Off `Dev`, `run = dLeaf des 0 =: b₀` (`run_eq_dLeaf`).
* `b₀ = true`: `P0(acc) ≥ P0(¬Dev) ≥ 1 - ∑ rate` (`alarm_null_stay`), `P_θ(acc) ≤ 1`: gap `≤ ∑ rate ≤ α`.
* `b₀ = false`: `P_θ(acc) ≤ P_θ(Dev) ≤ ∑_i P_θ(dev_i)`; for `θ ∉ U = ⋃ E r i` this is `≤ α`, for `θ ∈ U` it is `≤ 1`; average:
  `E_θ P_θ(acc) ≤ α + |U|/|Θ|` (uses `α ≥ ∑ rate ≥ ∑ P0(dev_i) ≥ 0`); `P0(acc) ≥ 0`.
* Average over `r` with `ρ` (`hρ0`, `hρ1`, `Finset.sum_le_sum`, `eθ` is linear: `Finset.sum_comm`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
  {R : Type*} [Fintype R]

/-- Probabilities of a nonnegative law are nonnegative. -/
private lemma aa_evProb_nonneg {α : Type*} [Fintype α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (A : α → Bool) :
    0 ≤ evProb p A := by
  unfold evProb
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact hp a
  · exact le_rfl

/-- `evProb` is monotone in the event for a nonnegative law. -/
private lemma aa_evProb_mono {α : Type*} [Fintype α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (A B : α → Bool)
    (h : ∀ a, A a = true → B a = true) : evProb p A ≤ evProb p B := by
  unfold evProb
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : A a = true
  · rw [if_pos ha, if_pos (h a ha)]
  · rw [if_neg ha]
    split_ifs
    · exact hp a
    · exact le_rfl

/-- A probability is at most `1`. -/
private lemma aa_evProb_le_one {α : Type*} [Fintype α] (p : α → ℝ) (hp : IsProb p) (A : α → Bool) :
    evProb p A ≤ 1 := by
  unfold evProb
  rw [← hp.2]
  apply Finset.sum_le_sum
  intro a _
  split_ifs
  · exact le_rfl
  · exact hp.1 a

/-- Union bound: the probability that some `i < n` deviates is at most the sum of the probabilities. -/
private lemma aa_evProb_union {α : Type*} [Fintype α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (n : ℕ)
    (D : ℕ → α → Bool) :
    evProb p (fun a => decide (∃ i < n, D i a = true)) ≤ ∑ i ∈ range n, evProb p (D i) := by
  unfold evProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  by_cases h : ∃ i < n, D i a = true
  · obtain ⟨j, hj, hDj⟩ := h
    have h1 : decide (∃ i < n, D i a = true) = true := decide_eq_true ⟨j, hj, hDj⟩
    rw [if_pos h1]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => if D i a = true then p a else 0)
      (fun i _ => by split_ifs <;> simp [hp a]) (Finset.mem_range.2 hj))
    simp [hDj]
  · have h1 : ¬ (decide (∃ i < n, D i a = true) = true) := by simpa using h
    rw [if_neg h1]
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> simp [hp a]

/-- Null stay (ADT Thm 4.2, first claim): with probability at least `1 - ∑ rate` no comparison of `π₀` deviates. -/
theorem alarm_null_stay (P0 : (ι → Bool) → ℝ) (hP0 : IsProb P0) (T : CmpTree ι) (des : ℕ → Bool)
    (rate : ℕ → ℝ)
    (hnull : ∀ i < T.dCount des 0, evProb P0 (fun x => T.devAt des i (fun k => sgn (x k))) ≤ rate i) :
    1 - ∑ i ∈ range (T.dCount des 0), rate i ≤
      evProb P0 (fun x => decide (∀ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = false)) := by
  have hsplit : evProb P0 (fun x => decide (∀ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = false))
      + evProb P0 (fun x => decide (∃ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = true))
      = ∑ x, P0 x := by
    simp only [evProb]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : ∃ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = true
    · obtain ⟨j, hj, hd⟩ := h
      have h1 : decide (∀ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = false) = false := by
        rw [decide_eq_false_iff_not]
        intro hall
        have := hall j hj
        simp [hd] at this
      have h2 : decide (∃ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = true) = true :=
        decide_eq_true ⟨j, hj, hd⟩
      simp [h1, h2]
    · have h1 : decide (∀ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = false) = true := by
        apply decide_eq_true
        intro i hi
        simpa using (fun hd => h ⟨i, hi, hd⟩)
      have h2 : decide (∃ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = true) = false :=
        decide_eq_false h
      simp [h1, h2]
  have hunion := aa_evProb_union P0 hP0.1 (T.dCount des 0) (fun i x => T.devAt des i (fun k => sgn (x k)))
  have hsum : ∑ i ∈ range (T.dCount des 0), evProb P0 (fun x => T.devAt des i (fun k => sgn (x k)))
      ≤ ∑ i ∈ range (T.dCount des 0), rate i :=
    Finset.sum_le_sum (fun i hi => hnull i (Finset.mem_range.1 hi))
  linarith [hsplit, hP0.2, hunion, hsum]

/-- Gap bound for one comparison tree (ADT Thm 4.2 with the coin `r` fixed):
`E_θ P_θ(acc) - P0(acc) ≤ α + |⋃ E i| / |Θ|`. Case split on the designated outcome `b₀` of `π₀`. -/
private lemma aa_tree_gap [Nonempty Θ] (P0 : (ι → Bool) → ℝ) (P : Θ → (ι → Bool) → ℝ) (hP0 : IsProb P0)
    (hP : ∀ θ, IsProb (P θ)) (T : CmpTree ι) (des : ℕ → Bool) (rate : ℕ → ℝ) (E : ℕ → Finset Θ) {α : ℝ}
    (hnull : ∀ i < T.dCount des 0, evProb P0 (fun x => T.devAt des i (fun k => sgn (x k))) ≤ rate i)
    (hplant : ∀ i < T.dCount des 0, ∀ θ ∉ E i,
      evProb (P θ) (fun x => T.devAt des i (fun k => sgn (x k))) ≤ rate i)
    (hα : ∑ i ∈ range (T.dCount des 0), rate i ≤ α) :
    eθ (fun θ => evProb (P θ) (fun x => T.run (fun k => sgn (x k)) []))
      - evProb P0 (fun x => T.run (fun k => sgn (x k)) []) ≤
      α + ((((range (T.dCount des 0)).biUnion E).card : ℝ) / Fintype.card Θ) := by
  have hcard : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hrate : ∀ i < T.dCount des 0, 0 ≤ rate i := fun i hi =>
    le_trans (aa_evProb_nonneg P0 hP0.1 _) (hnull i hi)
  have hS : 0 ≤ ∑ i ∈ range (T.dCount des 0), rate i :=
    Finset.sum_nonneg (fun i hi => hrate i (Finset.mem_range.1 hi))
  have hα0 : 0 ≤ α := le_trans hS hα
  have hU : 0 ≤ ((((range (T.dCount des 0)).biUnion E).card : ℝ) / Fintype.card Θ) :=
    div_nonneg (Nat.cast_nonneg _) hcard.le
  have hacc0 := aa_evProb_nonneg P0 hP0.1 (fun x => T.run (fun k => sgn (x k)) [])
  have hnull_stay := alarm_null_stay P0 hP0 T des rate hnull
  cases hb : T.dLeaf des 0
  · -- designated outcome `false`: the alarm-free runs reject, so only alarms can accept
    have hbound : ∀ θ, evProb (P θ) (fun x => T.run (fun k => sgn (x k)) []) ≤
        α + (if θ ∈ (range (T.dCount des 0)).biUnion E then 1 else 0) := by
      intro θ
      have hdev : evProb (P θ) (fun x => T.run (fun k => sgn (x k)) []) ≤
          evProb (P θ) (fun x => decide (∃ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = true)) := by
        apply aa_evProb_mono (P θ) (hP θ).1
        intro x hx
        rw [decide_eq_true_eq]
        by_contra hc
        have hall : ∀ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = false := by
          intro i hi
          by_contra hne
          exact hc ⟨i, hi, by simpa using hne⟩
        rw [run_eq_dLeaf des T (fun k => sgn (x k)) hall, hb] at hx
        simp at hx
      have hunion := aa_evProb_union (P θ) (hP θ).1 (T.dCount des 0)
        (fun i x => T.devAt des i (fun k => sgn (x k)))
      split_ifs with hθ
      · have := aa_evProb_le_one _ (hP θ) (fun x => T.run (fun k => sgn (x k)) [])
        linarith
      · have hθ' : ∀ i ∈ range (T.dCount des 0), θ ∉ E i := fun i hi hmem =>
          hθ (Finset.mem_biUnion.2 ⟨i, hi, hmem⟩)
        have hsum : ∑ i ∈ range (T.dCount des 0), evProb (P θ) (fun x => T.devAt des i (fun k => sgn (x k)))
            ≤ ∑ i ∈ range (T.dCount des 0), rate i :=
          Finset.sum_le_sum (fun i hi => hplant i (Finset.mem_range.1 hi) θ (hθ' i hi))
        linarith
    have hsumθ : ∑ θ, evProb (P θ) (fun x => T.run (fun k => sgn (x k)) []) ≤
        ∑ θ : Θ, (α + (if θ ∈ (range (T.dCount des 0)).biUnion E then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum (fun θ _ => hbound θ)
    have hexp : ∑ θ : Θ, (α + (if θ ∈ (range (T.dCount des 0)).biUnion E then (1 : ℝ) else 0))
        = Fintype.card Θ * α + ((((range (T.dCount des 0)).biUnion E).card : ℝ)) := by
      have hfilt : (univ.filter (fun θ : Θ => θ ∈ (range (T.dCount des 0)).biUnion E)) =
          (range (T.dCount des 0)).biUnion E := by
        ext θ
        simp
      rw [Finset.sum_add_distrib, Finset.sum_boole, hfilt]
      simp
    have hdiv : (∑ θ, evProb (P θ) (fun x => T.run (fun k => sgn (x k)) [])) / Fintype.card Θ ≤
        (Fintype.card Θ * α + ((((range (T.dCount des 0)).biUnion E).card : ℝ))) / Fintype.card Θ := by
      rw [← hexp]
      exact div_le_div_of_nonneg_right hsumθ hcard.le
    have hfin : (Fintype.card Θ * α + ((((range (T.dCount des 0)).biUnion E).card : ℝ))) / Fintype.card Θ
        = α + ((((range (T.dCount des 0)).biUnion E).card : ℝ) / Fintype.card Θ) := by
      field_simp
    have heθ : eθ (fun θ => evProb (P θ) (fun x => T.run (fun k => sgn (x k)) [])) ≤
        α + ((((range (T.dCount des 0)).biUnion E).card : ℝ) / Fintype.card Θ) := by
      show (∑ θ, evProb (P θ) (fun x => T.run (fun k => sgn (x k)) [])) / Fintype.card Θ ≤ _
      linarith
    linarith
  · -- designated outcome `true`: the alarm-free runs accept, so the acceptance gap is at most `∑ rate`
    have hmono : evProb P0 (fun x => decide (∀ i < T.dCount des 0, T.devAt des i (fun k => sgn (x k)) = false))
        ≤ evProb P0 (fun x => T.run (fun k => sgn (x k)) []) := by
      apply aa_evProb_mono P0 hP0.1
      intro x hx
      rw [decide_eq_true_eq] at hx
      rw [run_eq_dLeaf des T (fun k => sgn (x k)) hx, hb]
    have hone : ∀ θ, evProb (P θ) (fun x => T.run (fun k => sgn (x k)) []) ≤ 1 :=
      fun θ => aa_evProb_le_one _ (hP θ) _
    have heθ : eθ (fun θ => evProb (P θ) (fun x => T.run (fun k => sgn (x k)) [])) ≤ 1 := by
      show (∑ θ, evProb (P θ) (fun x => T.run (fun k => sgn (x k)) [])) / Fintype.card Θ ≤ 1
      rw [div_le_one hcard]
      calc ∑ θ, evProb (P θ) (fun x => T.run (fun k => sgn (x k)) [])
          ≤ ∑ _θ : Θ, (1 : ℝ) := Finset.sum_le_sum (fun θ _ => hone θ)
        _ = Fintype.card Θ := by simp
    linarith

/-- **ADT Thm 4.2 (alarm theorem).** -/
theorem alarm_theorem [Nonempty Θ] (P0 : (ι → Bool) → ℝ) (P : Θ → (ι → Bool) → ℝ) (hP0 : IsProb P0)
    (hP : ∀ θ, IsProb (P θ)) (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (T : R → CmpTree ι) (des : R → ℕ → Bool) (rate : R → ℕ → ℝ) (E : R → ℕ → Finset Θ) {α Δ : ℝ}
    (hnull : ∀ r, ∀ i < (T r).dCount (des r) 0,
      evProb P0 (fun x => (T r).devAt (des r) i (fun k => sgn (x k))) ≤ rate r i)
    (hplant : ∀ r, ∀ i < (T r).dCount (des r) 0, ∀ θ ∉ E r i,
      evProb (P θ) (fun x => (T r).devAt (des r) i (fun k => sgn (x k))) ≤ rate r i)
    (hα : ∀ r, ∑ i ∈ range ((T r).dCount (des r) 0), rate r i ≤ α)
    (hΔ : Δ ≤ eθ (fun θ => ∑ r, ρ r * evProb (P θ) (fun x => (T r).run (fun k => sgn (x k)) [])) -
      ∑ r, ρ r * evProb P0 (fun x => (T r).run (fun k => sgn (x k)) [])) :
    Δ - α ≤ ∑ r, ρ r * ((((range ((T r).dCount (des r) 0)).biUnion (E r)).card : ℝ) / Fintype.card Θ) := by
  -- `eθ` is linear in the coin weights
  have hlin : eθ (fun θ => ∑ r, ρ r * evProb (P θ) (fun x => (T r).run (fun k => sgn (x k)) []))
      = ∑ r, ρ r * eθ (fun θ => evProb (P θ) (fun x => (T r).run (fun k => sgn (x k)) [])) := by
    simp only [eθ]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.mul_sum, mul_div_assoc]
  have hgap : ∀ r, ρ r * (eθ (fun θ => evProb (P θ) (fun x => (T r).run (fun k => sgn (x k)) []))
      - evProb P0 (fun x => (T r).run (fun k => sgn (x k)) [])) ≤
      ρ r * (α + ((((range ((T r).dCount (des r) 0)).biUnion (E r)).card : ℝ) / Fintype.card Θ)) :=
    fun r => mul_le_mul_of_nonneg_left
      (aa_tree_gap P0 P hP0 hP (T r) (des r) (rate r) (E r) (hnull r) (hplant r) (hα r)) (hρ0 r)
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ (univ : Finset R)) => hgap r)
  have hR : ∑ r, ρ r * (α + ((((range ((T r).dCount (des r) 0)).biUnion (E r)).card : ℝ) / Fintype.card Θ))
      = α + ∑ r, ρ r * ((((range ((T r).dCount (des r) 0)).biUnion (E r)).card : ℝ) / Fintype.card Θ) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hρ1, one_mul]
  have hLHS : eθ (fun θ => ∑ r, ρ r * evProb (P θ) (fun x => (T r).run (fun k => sgn (x k)) []))
      - ∑ r, ρ r * evProb P0 (fun x => (T r).run (fun k => sgn (x k)) [])
      = ∑ r, ρ r * (eθ (fun θ => evProb (P θ) (fun x => (T r).run (fun k => sgn (x k)) []))
          - evProb P0 (fun x => (T r).run (fun k => sgn (x k)) [])) := by
    rw [hlin]
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith [hΔ, hLHS, hsum, hR]

end GwExponent.Algebra
