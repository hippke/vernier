-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxCombBasic

/-!
# Yx: second moment of a count of independent decisions, Chebyshev tails (package)

Under the product weights `∏_k w_k(β_k)` (`w_k(true) = p_k`, `w_k(false) = 1 - p_k`) the number `N_s(β)` of accepting
decisions in a set `s` of coordinates has mean `∑_{k∈s} p_k` and variance `∑_{k∈s} p_k (1 - p_k)` (exact identity, every
real `p`). Chebyshev: for `p ∈ [0,1]^K` the upper tail `P(N_s ≥ c)` (`c >` mean) and the lower tail `P(N_s < c)`
(`c <` mean) are at most `variance / (c - mean)²`.

Proof plan.
* Product expectation (`Fintype.prod_sum` backwards): `∑_β ∏_k w_k(β_k) f_k(β_k) = ∏_k (p_k f_k(true) + (1-p_k) f_k(false))`.
  With `X_k(β) = [β k]` (as a real): `E[1] = 1` (`yx_bern_prod_sum`), `E[X_k] = p_k`, `E[X_k X_l] = p_k p_l` (`k ≠ l`),
  `E[X_k²] = E[X_k] = p_k` (choose `f_k`, `f_l` as the indicator and all other `f = 1`).
* `yx_bern_mom2`: `N_s = ∑_{k∈s} X_k` (`Finset.card_filter`, `Finset.natCast_card_filter` / `Finset.sum_boole`);
  `(N_s - μ)² = ∑_{k∈s} ∑_{l∈s} (X_k - p_k)(X_l - p_l)` (`Finset.sum_mul_sum`, `Finset.sum_sub_distrib`); exchange the sums
  with `∑_β` (`Finset.sum_comm`, `Finset.mul_sum`); the `(k,l)` term is `0` for `k ≠ l` and `p_k (1 - p_k)` for
  `k = l` (from the moments above; `Finset.sum_ite_eq`).
* `yx_bern_upper`: termwise `[c ≤ N] ≤ (N - μ)²/(c - μ)²` (if `c ≤ N` then `0 < c - μ ≤ N - μ`, `div_le_one`,
  `pow_le_pow_left`; else `0 ≤`); weights `≥ 0`; `Finset.sum_le_sum`, `Finset.sum_div`, `yx_bern_mom2`.
* `yx_bern_lower`: same with `[N < c] ≤ (N - μ)²/(μ - c)²` (`N < c < μ`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private lemma yxcheb_expect {K : ℕ} (p : Fin K → ℝ) (f : Fin K → Bool → ℝ) :
    ∑ β : Fin K → Bool, (∏ k, (if β k then p k else 1 - p k)) * ∏ k, f k (β k) =
      ∏ k, (p k * f k true + (1 - p k) * f k false) := by
  have h : ∏ k : Fin K, ∑ b : Bool, (if b then p k else 1 - p k) * f k b =
      ∑ β : Fin K → Bool, ∏ k, ((if β k then p k else 1 - p k) * f k (β k)) :=
    Fintype.prod_sum (fun k (b : Bool) => (if b then p k else 1 - p k) * f k b)
  simp only [Finset.prod_mul_distrib] at h
  rw [← h]
  simp [Fintype.sum_bool]

private lemma yxcheb_w_nonneg {K : ℕ} (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (β : Fin K → Bool) :
    0 ≤ ∏ k, (if β k then p k else 1 - p k) := by
  apply Finset.prod_nonneg
  intro k _
  split_ifs
  · exact (hp k).1
  · linarith [(hp k).2]

private def yxcheb_c {K : ℕ} (p : Fin K → ℝ) (k : Fin K) (b : Bool) : ℝ := (if b then 1 else 0) - p k

private lemma yxcheb_cc {K : ℕ} (p : Fin K → ℝ) (k l : Fin K) :
    ∑ β : Fin K → Bool, (∏ j, (if β j then p j else 1 - p j)) * (yxcheb_c p k (β k) * yxcheb_c p l (β l)) =
      if k = l then p k * (1 - p k) else 0 := by
  by_cases hkl : k = l
  · subst hkl
    have := yxcheb_expect p (fun j b => if j = k then (yxcheb_c p k b) ^ 2 else 1)
    have e : ∀ β : Fin K → Bool, ∏ j, (if j = k then (yxcheb_c p k (β j)) ^ 2 else 1) =
        yxcheb_c p k (β k) * yxcheb_c p k (β k) := by
      intro β; simp [Finset.prod_ite_eq', sq]
    simp only [e] at this
    rw [this, if_pos rfl, Finset.prod_eq_single k]
    · simp [yxcheb_c]; ring
    · intro j _ hj; simp [hj]
    · simp
  · have := yxcheb_expect p (fun j b => (if j = k then yxcheb_c p k b else 1) * (if j = l then yxcheb_c p l b else 1))
    have e : ∀ β : Fin K → Bool, ∏ j, ((if j = k then yxcheb_c p k (β j) else 1) *
        (if j = l then yxcheb_c p l (β j) else 1)) = yxcheb_c p k (β k) * yxcheb_c p l (β l) := by
      intro β; rw [Finset.prod_mul_distrib]; simp [Finset.prod_ite_eq']
    simp only [e] at this
    rw [this, if_neg hkl, Finset.prod_eq_zero (Finset.mem_univ k)]
    simp [hkl, yxcheb_c]; ring

private lemma yxcheb_count {K : ℕ} (p : Fin K → ℝ) (s : Finset (Fin K)) (β : Fin K → Bool) :
    ((s.filter (fun k => β k = true)).card : ℝ) - ∑ k ∈ s, p k = ∑ k ∈ s, yxcheb_c p k (β k) := by
  have : ((s.filter (fun k => β k = true)).card : ℝ) = ∑ k ∈ s, (if β k then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]; push_cast; simp
  rw [this, ← Finset.sum_sub_distrib]; rfl

theorem yx_bern_mom2 {K : ℕ} (p : Fin K → ℝ) (s : Finset (Fin K)) :
    ∑ β : Fin K → Bool, (∏ k, (if β k then p k else 1 - p k)) *
        (((s.filter (fun k => β k = true)).card : ℝ) - ∑ k ∈ s, p k) ^ 2 =
      ∑ k ∈ s, p k * (1 - p k) := by
  have h1 : ∀ β : Fin K → Bool, (((s.filter (fun k => β k = true)).card : ℝ) - ∑ k ∈ s, p k) ^ 2 =
      ∑ k ∈ s, ∑ l ∈ s, yxcheb_c p k (β k) * yxcheb_c p l (β l) := by
    intro β; rw [yxcheb_count, sq, Finset.sum_mul_sum]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ k, ∑ β : Fin K → Bool, ∑ l ∈ s, (∏ j, (if β j then p j else 1 - p j)) *
      (yxcheb_c p k (β k) * yxcheb_c p l (β l)) = ∑ l ∈ s, (if k = l then p k * (1 - p k) else 0) := by
    intro k
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => yxcheb_cc p k l)
  rw [Finset.sum_congr rfl (fun k _ => this k)]
  simp

theorem yx_bern_upper {K : ℕ} (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (s : Finset (Fin K)) {c : ℝ}
    (hc : ∑ k ∈ s, p k < c) :
    ∑ β : Fin K → Bool, (∏ k, (if β k then p k else 1 - p k)) *
        (if c ≤ ((s.filter (fun k => β k = true)).card : ℝ) then (1 : ℝ) else 0) ≤
      (∑ k ∈ s, p k * (1 - p k)) / (c - ∑ k ∈ s, p k) ^ 2 := by
  have hd : 0 < (c - ∑ k ∈ s, p k) ^ 2 := by positivity
  rw [← yx_bern_mom2 p s, Finset.sum_div]
  apply Finset.sum_le_sum
  intro β _
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (yxcheb_w_nonneg p hp β)
  split_ifs with h
  · rw [le_div_iff₀ hd]
    have h1 : c - ∑ k ∈ s, p k ≤ ((s.filter (fun k => β k = true)).card : ℝ) - ∑ k ∈ s, p k := by linarith
    nlinarith
  · positivity

theorem yx_bern_lower {K : ℕ} (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (s : Finset (Fin K)) {c : ℝ}
    (hc : c < ∑ k ∈ s, p k) :
    ∑ β : Fin K → Bool, (∏ k, (if β k then p k else 1 - p k)) *
        (if ((s.filter (fun k => β k = true)).card : ℝ) < c then (1 : ℝ) else 0) ≤
      (∑ k ∈ s, p k * (1 - p k)) / (∑ k ∈ s, p k - c) ^ 2 := by
  have hd : 0 < (∑ k ∈ s, p k - c) ^ 2 := by
    have : 0 < ∑ k ∈ s, p k - c := by linarith
    positivity
  rw [← yx_bern_mom2 p s, Finset.sum_div]
  apply Finset.sum_le_sum
  intro β _
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (yxcheb_w_nonneg p hp β)
  split_ifs with h
  · rw [le_div_iff₀ hd]
    have h1 : 0 < ∑ k ∈ s, p k - c := by linarith
    have h2 : ∑ k ∈ s, p k - c ≤ ∑ k ∈ s, p k - ((s.filter (fun k => β k = true)).card : ℝ) := by linarith
    nlinarith
  · positivity

end GwPaper.Yw
