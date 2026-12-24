-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgDefs

/-!
# The trace space of a randomised schedule: closed forms (package `QgTrace`)

Statements (any schedule `M` with `M s ≥ 1`, any success probabilities `p j`):
* the trace weights sum to one;
* `probNotFound M p S = ∏_{s<S} (1 - stageP M p s)`;
* `expCost M p S = ∑_{s<S} (∏_{r<s} (1 - stageP M p r)) · (M s + 1)/2` (law of total expectation: stage `s` is reached
  iff all earlier stages failed, and its own choice `j_s` is independent of them, with mean cost `(M s + 1)/2`);
* every trace costs at most `∑_{s<S} M s` (worst case);
* weights are nonnegative if `0 ≤ p ≤ 1`.

Source: Boyer, Brassard, Høyer, Tapp (1998), proof of Theorem 3 (expected number of iterations over the stages).

Proof plan.
1. Induction on `S` with the equivalence `Trace M (S+1) ≃ (Fin (M 0) × Bool) × Trace (fun r => M (r+1)) S`
   (`Fin.consEquiv`-type: `Equiv.piFinSucc` / `Fin.consEquiv` for dependent functions), generalising over `M`
   (shifted schedule `fun r => M (r + 1)`).  `traceWeight` splits as a product (`Fin.prod_univ_succ`),
   `Fintype.sum_prod_type`, `Finset.sum_mul_sum`.
2. Single stage: `∑_{j<M} ∑_b M⁻¹ (if b then p j else 1 - p j) = 1`; `∑_j M⁻¹ (1 - p j) = 1 - stageP`;
   `∑_j M⁻¹ (j + 1) = (M+1)/2` (`Finset.sum_range_id_mul_two`, `Fin.sum_univ_eq_sum_range`).
3. `traceCost` of a cons-trace: `(j_0 + 1) + (if b_0 then 0 else traceCost tail)` (the indicator
   "no success before s" for `s ≥ 1` contains `b_0 = false`; `Fin.sum_univ_succ`, `Fin.succ_pos`, `Fin.lt_succ`-style
   lemmas).  Then the expectation recursion `E_{S+1}(M) = (M 0 + 1)/2 + (1 - stageP M p 0) E_S(shift M)`, which unrolls
   to the closed form (`Finset.sum_range_succ'`, `Finset.prod_range_succ'`).
4. Not-found: the indicator of `∀ s, b_s = false` factorises; same induction.
5. Worst case: each summand of `traceCost` is `≤ j_s + 1 ≤ M s` (`Fin.is_lt`), `Finset.sum_le_sum`,
   `Fin.sum_univ_eq_sum_range`.
-/

namespace GwPaper.Qg

/-- Splitting off the first stage. -/
private theorem qgtrace_sum_cons (M : ℕ → ℕ) {S : ℕ} (F : Trace M (S + 1) → ℝ) :
    ∑ ω : Trace M (S + 1), F ω =
      ∑ a : Fin (M 0) × Bool, ∑ ω' : Trace (fun r => M (r + 1)) S, F (Fin.cons a ω') := by
  rw [← (Fin.consEquiv (fun i : Fin (S + 1) => Fin (M i) × Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem qgtrace_weight_cons (M : ℕ → ℕ) (p : ℕ → ℝ) {S : ℕ} (a : Fin (M 0) × Bool)
    (ω' : Trace (fun r => M (r + 1)) S) :
    traceWeight M p (Fin.cons a ω' : Trace M (S + 1)) =
      ((M 0 : ℝ)⁻¹ * (if a.2 then p a.1 else 1 - p a.1)) * traceWeight (fun r => M (r + 1)) p ω' := by
  unfold traceWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

private theorem qgtrace_cons_zero (M : ℕ → ℕ) {S : ℕ} (a : Fin (M 0) × Bool)
    (ω' : Trace (fun r => M (r + 1)) S) : (Fin.cons a ω' : Trace M (S + 1)) 0 = a := rfl

private theorem qgtrace_cons_succ (M : ℕ → ℕ) {S : ℕ} (a : Fin (M 0) × Bool)
    (ω' : Trace (fun r => M (r + 1)) S) (r : Fin S) :
    (Fin.cons a ω' : Trace M (S + 1)) r.succ = ω' r := rfl

private theorem qgtrace_cond_cons (M : ℕ → ℕ) {S : ℕ} (a : Fin (M 0) × Bool)
    (ω' : Trace (fun r => M (r + 1)) S) (s : Fin S) :
    (∀ r : Fin (S + 1), r < Fin.succ s → ((Fin.cons a ω' : Trace M (S + 1)) r).2 = false) ↔
      (a.2 = false ∧ ∀ r : Fin S, r < s → (ω' r).2 = false) := by
  constructor
  · intro h
    refine ⟨?_, fun r hr => ?_⟩
    · exact h 0 (Fin.succ_pos s)
    · exact h r.succ (Fin.succ_lt_succ_iff.2 hr)
  · rintro ⟨ha, h⟩ r hr
    induction r using Fin.cases with
    | zero => exact ha
    | succ r => exact h r (Fin.succ_lt_succ_iff.1 hr)

private theorem qgtrace_cost_cons (M : ℕ → ℕ) {S : ℕ} (a : Fin (M 0) × Bool)
    (ω' : Trace (fun r => M (r + 1)) S) :
    traceCost M (Fin.cons a ω' : Trace M (S + 1)) =
      ((a.1 : ℕ) + 1) + (if a.2 = false then traceCost (fun r => M (r + 1)) ω' else 0) := by
  unfold traceCost
  rw [Fin.sum_univ_succ]
  have h0 : (∀ r : Fin (S + 1), r < 0 → ((Fin.cons a ω' : Trace M (S + 1)) r).2 = false) := by
    intro r hr; exact absurd hr (Fin.not_lt_zero _)
  rw [if_pos h0]
  congr 1
  by_cases ha : a.2 = false
  · rw [if_pos ha]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have := qgtrace_cond_cons M a ω' s
    simp only [ha, true_and] at this
    by_cases hc : ∀ r : Fin S, r < s → (ω' r).2 = false
    · rw [if_pos (this.2 hc), if_pos hc]; rfl
    · rw [if_neg (fun h => hc (this.1 h)), if_neg hc]
  · rw [if_neg ha]
    refine Finset.sum_eq_zero (fun s _ => ?_)
    have := qgtrace_cond_cons M a ω' s
    rw [if_neg (fun h => ha (this.1 h).1)]


private theorem qgtrace_stage_sum (m : ℕ) (hm : 0 < m) (p : ℕ → ℝ) (g : Fin m → ℝ) :
    ∑ a : Fin m × Bool, (g a.1) * ((m : ℝ)⁻¹ * (if a.2 then p a.1 else 1 - p a.1)) =
      (m : ℝ)⁻¹ * ∑ j : Fin m, g j := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

private theorem qgtrace_stage_false (m : ℕ) (hm : 0 < m) (p : ℕ → ℝ) (g : Fin m → ℝ) :
    ∑ a : Fin m × Bool, (if a.2 = false then g a.1 else 0) * ((m : ℝ)⁻¹ * (if a.2 then p a.1 else 1 - p a.1)) =
      (m : ℝ)⁻¹ * ∑ j : Fin m, g j * (1 - p j) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_false, if_true]
  simp
  ring

private theorem qgtrace_sum_range (m : ℕ) (g : ℕ → ℝ) :
    ∑ j : Fin m, g j = ∑ j ∈ Finset.range m, g j := Fin.sum_univ_eq_sum_range g m

theorem sum_traceWeight (M : ℕ → ℕ) (p : ℕ → ℝ) (hM : ∀ s, 0 < M s) (S : ℕ) :
    ∑ ω : Trace M S, traceWeight M p ω = 1 := by
  induction S generalizing M with
  | zero => simp [traceWeight]
  | succ S ih =>
    rw [qgtrace_sum_cons]
    simp only [qgtrace_weight_cons]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun a _ => by rw [ih (fun r => M (r + 1)) (fun r => hM (r + 1)), mul_one])]
    have := qgtrace_stage_sum (M 0) (hM 0) p (fun _ => 1)
    simp only [one_mul] at this
    rw [this]
    simp [Finset.sum_const, hM 0 |>.ne']

theorem traceWeight_nonneg (M : ℕ → ℕ) (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {S : ℕ} (ω : Trace M S) :
    0 ≤ traceWeight M p ω := by
  unfold traceWeight
  refine Finset.prod_nonneg (fun s _ => mul_nonneg (by positivity) ?_)
  split_ifs
  · exact (hp _).1
  · linarith [(hp (ω s).1).2]

theorem probNotFound_eq (M : ℕ → ℕ) (p : ℕ → ℝ) (hM : ∀ s, 0 < M s) (S : ℕ) :
    probNotFound M p S = ∏ s ∈ Finset.range S, (1 - stageP M p s) := by
  induction S generalizing M with
  | zero => simp [probNotFound, traceWeight]
  | succ S ih =>
    have ih' := ih (fun r => M (r + 1)) (fun r => hM (r + 1))
    unfold probNotFound at ih' ⊢
    rw [qgtrace_sum_cons, Finset.prod_range_succ']
    have key : ∀ a : Fin (M 0) × Bool, ∑ ω' : Trace (fun r => M (r + 1)) S,
        (if (∀ s, ((Fin.cons a ω' : Trace M (S + 1)) s).2 = false) then
          traceWeight M p (Fin.cons a ω' : Trace M (S + 1)) else 0) =
        (if a.2 = false then 1 else 0) * ((M 0 : ℝ)⁻¹ * (if a.2 then p a.1 else 1 - p a.1)) *
          ∑ ω' : Trace (fun r => M (r + 1)) S,
            (if (∀ s, (ω' s).2 = false) then traceWeight (fun r => M (r + 1)) p ω' else 0) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ω' _ => ?_)
      rw [qgtrace_weight_cons]
      have hc : (∀ s, ((Fin.cons a ω' : Trace M (S + 1)) s).2 = false) ↔
          (a.2 = false ∧ ∀ s, (ω' s).2 = false) := by
        rw [Fin.forall_fin_succ]; exact Iff.rfl
      by_cases h1 : a.2 = false <;> by_cases h2 : ∀ s, (ω' s).2 = false <;> simp [hc, h1, h2]
    rw [Finset.sum_congr rfl (fun a _ => key a), ← Finset.sum_mul, ih']
    have h3 := qgtrace_stage_false (M 0) (hM 0) p (fun _ => 1)
    simp only [one_mul] at h3
    have h4 : (M 0 : ℝ)⁻¹ * ∑ j : Fin (M 0), (1 - p j) = 1 - stageP M p 0 := by
      unfold stageP
      rw [qgtrace_sum_range (M 0) (fun j => 1 - p j), Finset.sum_sub_distrib]
      simp [Finset.sum_const, mul_sub, (hM 0).ne']
    rw [h3, h4, mul_comm]
    rfl

theorem expCost_eq (M : ℕ → ℕ) (p : ℕ → ℝ) (hM : ∀ s, 0 < M s) (S : ℕ) :
    expCost M p S = ∑ s ∈ Finset.range S,
      (∏ r ∈ Finset.range s, (1 - stageP M p r)) * (((M s : ℝ) + 1) / 2) := by
  induction S generalizing M with
  | zero => simp [expCost, traceCost]
  | succ S ih =>
    have ih' := ih (fun r => M (r + 1)) (fun r => hM (r + 1))
    have hsum := sum_traceWeight (fun r => M (r + 1)) p (fun r => hM (r + 1)) S
    have hpn := probNotFound_eq (fun r => M (r + 1)) p (fun r => hM (r + 1)) S
    unfold expCost at ih' ⊢
    rw [qgtrace_sum_cons, Finset.sum_range_succ']
    -- expand each stage
    have key : ∀ a : Fin (M 0) × Bool, ∑ ω' : Trace (fun r => M (r + 1)) S,
        traceWeight M p (Fin.cons a ω' : Trace M (S + 1)) * (traceCost M (Fin.cons a ω' : Trace M (S + 1)) : ℕ) =
        ((a.1 : ℝ) + 1) * ((M 0 : ℝ)⁻¹ * (if a.2 then p a.1 else 1 - p a.1)) +
        (if a.2 = false then 1 else 0) * ((M 0 : ℝ)⁻¹ * (if a.2 then p a.1 else 1 - p a.1)) *
          ∑ ω' : Trace (fun r => M (r + 1)) S,
            traceWeight (fun r => M (r + 1)) p ω' * (traceCost (fun r => M (r + 1)) ω' : ℕ) := by
      intro a
      have : ∀ ω' : Trace (fun r => M (r + 1)) S,
          traceWeight M p (Fin.cons a ω' : Trace M (S + 1)) * (traceCost M (Fin.cons a ω' : Trace M (S + 1)) : ℕ) =
          (((a.1 : ℝ) + 1) * ((M 0 : ℝ)⁻¹ * (if a.2 then p a.1 else 1 - p a.1))) *
            traceWeight (fun r => M (r + 1)) p ω' +
          ((if a.2 = false then 1 else 0) * ((M 0 : ℝ)⁻¹ * (if a.2 then p a.1 else 1 - p a.1))) *
            (traceWeight (fun r => M (r + 1)) p ω' * (traceCost (fun r => M (r + 1)) ω' : ℕ)) := by
        intro ω'
        rw [qgtrace_weight_cons, qgtrace_cost_cons]
        by_cases h : a.2 = false <;> simp [h] <;> ring
      rw [Finset.sum_congr rfl (fun ω' _ => this ω'), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hsum, mul_one, mul_assoc]
    rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_add_distrib, ← Finset.sum_mul]
    have h3 := qgtrace_stage_false (M 0) (hM 0) p (fun _ => 1)
    simp only [one_mul] at h3
    have h4 : (M 0 : ℝ)⁻¹ * ∑ j : Fin (M 0), (1 - p j) = 1 - stageP M p 0 := by
      unfold stageP
      rw [qgtrace_sum_range (M 0) (fun j => 1 - p j), Finset.sum_sub_distrib]
      simp [Finset.sum_const, mul_sub, (hM 0).ne']
    have h5 := qgtrace_stage_sum (M 0) (hM 0) p (fun j => ((j : ℕ) : ℝ) + 1)
    have h6 : ∀ m : ℕ, ∑ j ∈ Finset.range m, (((j : ℕ) : ℝ) + 1) = (m : ℝ) * (m + 1) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring
    rw [qgtrace_sum_range (M 0) (fun j => ((j : ℕ) : ℝ) + 1), h6] at h5
    rw [h5, h3, h4, ih']
    simp only [Finset.prod_range_succ' (fun r => 1 - stageP M p r), Finset.prod_range_zero, one_mul]
    rw [Finset.mul_sum]
    have hm : (M 0 : ℝ) ≠ 0 := by exact_mod_cast (hM 0).ne'
    have : ((M 0 : ℝ)⁻¹ * ((M 0 : ℝ) * (M 0 + 1) / 2)) = ((M 0 : ℝ) + 1) / 2 := by
      field_simp
    rw [this, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [mul_comm, mul_right_comm]
    rfl

theorem traceCost_le (M : ℕ → ℕ) {S : ℕ} (ω : Trace M S) :
    traceCost M ω ≤ ∑ s ∈ Finset.range S, M s := by
  unfold traceCost
  rw [← Fin.sum_univ_eq_sum_range (fun s => M s) S]
  refine Finset.sum_le_sum (fun s _ => ?_)
  split_ifs
  · exact (ω s).1.is_lt
  · exact Nat.zero_le _

end GwPaper.Qg
