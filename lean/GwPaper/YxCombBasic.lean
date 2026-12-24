-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxDefs

/-!
# Yx: independent decisions and their combiner (package)

`combAcc F p = ∑_β [F β] ∏_k w_k(β_k)`, `w_k(true) = p_k`, `w_k(false) = 1 - p_k`, is the acceptance probability of
the combiner `F` on `K` independent decisions with acceptance probabilities `p`. Facts: the weights sum to `1` (for
every real `p`); `combAcc ∈ [0,1]` for `p ∈ [0,1]^K`; deterministic decisions give `[F β]`; and the key product
formula: averaging `combAcc F (φ_k(w_k))` over independent `w_k ~ Q_k` gives `combAcc F (E_{Q_k} φ_k)`.

Proof plan.
* `yx_bern_prod_sum`: `Fintype.prod_sum` (`∏_k ∑_b f k b = ∑_β ∏_k f k (β k)`) read backwards, with
  `∑_b w_k(b) = p_k + (1 - p_k) = 1` (`Fintype.sum_bool`); `Finset.prod_const_one`.
* `yx_combAcc_nonneg`: `Finset.sum_nonneg`, `mul_nonneg`, `Finset.prod_nonneg` (each weight `≥ 0` by `split_ifs`).
* `yx_combAcc_le_one`: `[F β] ≤ 1` and the weights are `≥ 0`: `combAcc ≤ ∑_β ∏ w = 1` (`Finset.sum_le_sum`).
* `yx_combAcc_ind`: for `p_k = [β k]` the weight `∏_k w_k(β'_k)` is `1` if `β' = β` and `0` otherwise
  (`Finset.prod_eq_zero` at a coordinate where they differ; `funext`); `Finset.sum_ite_eq'`.
* `yx_combAcc_expect`: unfold `combAcc`; `Finset.mul_sum`, `Finset.sum_comm` to put `∑_β` outside; for fixed `β`
  `∑_w ∏_k Q_k(w_k) w_k^β(φ_k(w_k)) = ∏_k ∑_x Q_k(x) w^β(φ_k x)` (`Finset.prod_mul_distrib`, `Fintype.prod_sum`
  backwards); then `∑_x Q_k x (1 - φ_k x) = 1 - ∑_x Q_k x φ_k x` by `hQ` (`Finset.sum_sub_distrib`, `Finset.mul_sum`),
  `split_ifs` per coordinate.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

theorem yx_bern_prod_sum {K : ℕ} (p : Fin K → ℝ) :
    ∑ β : Fin K → Bool, ∏ k, (if β k then p k else 1 - p k) = 1 := by
  have h : ∏ k : Fin K, ∑ b : Bool, (if b then p k else 1 - p k) =
      ∑ β : Fin K → Bool, ∏ k, (if β k then p k else 1 - p k) :=
    Fintype.prod_sum (fun k (b : Bool) => if b then p k else 1 - p k)
  rw [← h]
  simp [Fintype.sum_bool]

theorem yx_weight_nonneg {K : ℕ} (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (β : Fin K → Bool) :
    0 ≤ ∏ k, (if β k then p k else 1 - p k) := by
  apply Finset.prod_nonneg
  intro k _
  split_ifs
  · exact (hp k).1
  · linarith [(hp k).2]

theorem yx_combAcc_nonneg {K : ℕ} (F : (Fin K → Bool) → Bool) (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    0 ≤ combAcc F p := by
  unfold combAcc
  apply Finset.sum_nonneg
  intro β _
  apply mul_nonneg
  · split_ifs <;> norm_num
  · exact yx_weight_nonneg p hp β

theorem yx_combAcc_le_one {K : ℕ} (F : (Fin K → Bool) → Bool) (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    combAcc F p ≤ 1 := by
  unfold combAcc
  calc ∑ β : Fin K → Bool, (if F β then (1 : ℝ) else 0) * ∏ k, (if β k then p k else 1 - p k)
      ≤ ∑ β : Fin K → Bool, ∏ k, (if β k then p k else 1 - p k) := by
        apply Finset.sum_le_sum
        intro β _
        have h1 : (if F β then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        exact mul_le_of_le_one_left (yx_weight_nonneg p hp β) h1
    _ = 1 := yx_bern_prod_sum p

theorem yx_combAcc_ind {K : ℕ} (F : (Fin K → Bool) → Bool) (β : Fin K → Bool) :
    combAcc F (fun k => if β k then (1 : ℝ) else 0) = if F β then 1 else 0 := by
  have key : ∀ β' : Fin K → Bool,
      (∏ k, (if β' k then (if β k then (1 : ℝ) else 0) else 1 - (if β k then (1 : ℝ) else 0))) =
        if β' = β then 1 else 0 := by
    intro β'
    by_cases h : β' = β
    · subst h
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro k _
      cases β' k <;> simp
    · rw [if_neg h]
      obtain ⟨k, hk⟩ : ∃ k, β' k ≠ β k := by
        by_contra hc
        push_neg at hc
        exact h (funext hc)
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      cases hb : β k <;> cases hb' : β' k <;> simp_all
  unfold combAcc
  simp only [key]
  simp [mul_ite, Finset.sum_ite_eq']

theorem yx_combAcc_expect {K : ℕ} {X : Type*} [Fintype X] (F : (Fin K → Bool) → Bool) (Q : Fin K → X → ℝ)
    (hQ : ∀ k, ∑ x, Q k x = 1) (φ : Fin K → X → ℝ) :
    ∑ w : Fin K → X, (∏ k, Q k (w k)) * combAcc F (fun k => φ k (w k)) =
      combAcc F (fun k => ∑ x, Q k x * φ k x) := by
  have hk : ∀ (k : Fin K) (b : Bool), ∑ x, Q k x * (if b then φ k x else 1 - φ k x) =
      (if b then ∑ x, Q k x * φ k x else 1 - ∑ x, Q k x * φ k x) := by
    intro k b
    cases b
    · simp only [Bool.false_eq_true, if_false, mul_sub, mul_one, Finset.sum_sub_distrib, hQ k]
    · simp
  simp only [combAcc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  have h1 : ∀ w : Fin K → X, (∏ k, Q k (w k)) * ((if F β then (1 : ℝ) else 0) *
      ∏ k, (if β k then φ k (w k) else 1 - φ k (w k))) =
      (if F β then (1 : ℝ) else 0) * ∏ k, (Q k (w k) * (if β k then φ k (w k) else 1 - φ k (w k))) := by
    intro w
    rw [Finset.prod_mul_distrib]
    ring
  simp only [h1]
  have hp : ∏ k, (∑ x, Q k x * (if β k then φ k x else 1 - φ k x)) =
      ∑ w : Fin K → X, ∏ k, (Q k (w k) * (if β k then φ k (w k) else 1 - φ k (w k))) :=
    Fintype.prod_sum (fun k x => Q k x * (if β k then φ k x else 1 - φ k x))
  rw [← Finset.mul_sum, ← hp]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  exact hk k (β k)

end GwPaper.Yw
