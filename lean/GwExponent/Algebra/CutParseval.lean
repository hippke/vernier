-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Reproducing formula and Parseval for orthonormal-or-zero families (package `CutParseval`)

For `e : Fin R → α → ℝ` pairwise orthogonal with each `e k` a unit vector or `0`:
(1) every `x` in the span satisfies `x a = ∑ₖ e k a · ⟪e k, x⟫`;
(2) if every column `M · b` lies in the span, then with `w k b := ⟪e k, M · b⟫`,
    `M a b = ∑ₖ e k a · w k b` and `∑ₖ ∑_b (w k b)² = ∑_{a,b} (M a b)²`.
Source: the step "Σ s_ρ ≤ √R ‖T‖" of LOWER.md Lemma 3.1 in projection form.

Proof plan.
1. `orth_inner`: `⟪e l, ∑ₖ cf k • e k⟫ = cf l · ⟪e l, e l⟫` (`Finset.mul_sum`, `Finset.sum_comm`,
   orthogonality kills `k ≠ l`: `Finset.sum_eq_single`).
2. `reproduce`: `∑_l e l a · cf l ⟪e l, e l⟫ = ∑_l cf l e l a`, because for each `l` either `⟪e l, e l⟫ = 1` or
   `e l = 0` (then both sides of the `l`-term are `0`).
3. `parseval_cols`: the first identity is `reproduce` applied to the column `fun a => M a b`. For the norm,
   expand `∑_a (∑_k e k a w k b)² = ∑_k ∑_l w k b w l b ⟪e k, e l⟫` (`Finset.sum_mul_sum`, `Finset.sum_comm`),
   orthogonality leaves `∑_k (w k b)² ⟪e k, e k⟫`, and `(w k b)² ⟪e k,e k⟫ = (w k b)²` since `e k = 0`
   forces `w k b = 0`. Sum over `b`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The inner product of `e k` with a combination `x = ∑ cf l • e l` is `cf k` times `‖e k‖²`. -/
private theorem inner_orth {α : Type*} [Fintype α] {R : ℕ} (e : Fin R → α → ℝ)
    (horth : ∀ k l, k ≠ l → ∑ a, e k a * e l a = 0)
    (x : α → ℝ) (cf : Fin R → ℝ) (hx : ∀ a, x a = ∑ k, cf k * e k a) (k : Fin R) :
    ∑ a', e k a' * x a' = cf k * ∑ a', e k a' ^ 2 := by
  have h1 : ∀ a', e k a' * x a' = ∑ l, cf l * (e k a' * e l a') := by
    intro a'
    rw [hx a', Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h0 : ∀ l ∈ (univ : Finset (Fin R)), l ≠ k →
      ∑ a', cf l * (e k a' * e l a') = 0 := by
    intro l _ hl
    rw [← Finset.mul_sum, horth k l (Ne.symm hl), mul_zero]
  have h1' : k ∉ (univ : Finset (Fin R)) → ∑ a', cf k * (e k a' * e k a') = 0 := by
    intro h
    exact absurd (Finset.mem_univ k) h
  rw [Finset.sum_eq_single k h0 h1']
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by ring)

/-- Reproducing formula: a vector in the span of an orthonormal-or-zero family equals its
expansion in the family, with coefficients given by inner products. -/
theorem reproduce {α : Type*} [Fintype α] {R : ℕ} (e : Fin R → α → ℝ)
    (horth : ∀ k l, k ≠ l → ∑ a, e k a * e l a = 0) (hnorm : ∀ k, ∑ a, e k a ^ 2 = 1 ∨ e k = 0)
    (x : α → ℝ) (cf : Fin R → ℝ) (hx : ∀ a, x a = ∑ k, cf k * e k a) :
    ∀ a, x a = ∑ k, e k a * ∑ a', e k a' * x a' := by
  intro a
  have key := inner_orth e horth x cf hx
  rw [hx a]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [key k]
  rcases hnorm k with h | h
  · rw [h]
    ring
  · simp [h]

/-- Each `s k = ∑ₐ (e k a)²` is `0` or `1`. -/
private theorem norm_zero_or_one {α : Type*} [Fintype α] {R : ℕ} (e : Fin R → α → ℝ)
    (hnorm : ∀ k, ∑ a, e k a ^ 2 = 1 ∨ e k = 0) (k : Fin R) :
    ∑ a, e k a ^ 2 = 0 ∨ ∑ a, e k a ^ 2 = 1 := by
  rcases hnorm k with h | h
  · exact Or.inr h
  · exact Or.inl (by simp [h])

/-- Squared norm of a combination of the family, computed by orthogonality. -/
private theorem sq_sum_cols {α : Type*} [Fintype α] {R : ℕ} (e : Fin R → α → ℝ)
    (horth : ∀ k l, k ≠ l → ∑ a, e k a * e l a = 0)
    (x : α → ℝ) (cf : Fin R → ℝ) (hx : ∀ a, x a = ∑ k, cf k * e k a) :
    ∑ a, x a ^ 2 = ∑ k, cf k * (cf k * ∑ a, e k a ^ 2) := by
  have key := inner_orth e horth x cf hx
  calc ∑ a, x a ^ 2 = ∑ a, ∑ k, cf k * (e k a * x a) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        calc x a ^ 2 = x a * x a := sq (x a)
          _ = (∑ k, cf k * e k a) * x a := by rw [← hx a]
          _ = ∑ k, cf k * (e k a * x a) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = ∑ k, ∑ a, cf k * (e k a * x a) := Finset.sum_comm
    _ = ∑ k, cf k * (cf k * ∑ a, e k a ^ 2) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.mul_sum, key k]

theorem parseval_cols {α β : Type*} [Fintype α] [Fintype β] {R : ℕ} (e : Fin R → α → ℝ)
    (horth : ∀ k l, k ≠ l → ∑ a, e k a * e l a = 0) (hnorm : ∀ k, ∑ a, e k a ^ 2 = 1 ∨ e k = 0)
    (M : α → β → ℝ) (hM : ∀ b, ∃ cf : Fin R → ℝ, ∀ a, M a b = ∑ k, cf k * e k a) :
    (∀ a b, M a b = ∑ k, e k a * ∑ a', e k a' * M a' b) ∧
      ∑ k, ∑ b, (∑ a', e k a' * M a' b) ^ 2 = ∑ a, ∑ b, M a b ^ 2 := by
  choose cf hcf using hM
  constructor
  · intro a b
    exact reproduce e horth hnorm (fun a => M a b) (cf b) (hcf b) a
  · have hcol : ∀ b, ∑ k, (∑ a', e k a' * M a' b) ^ 2 = ∑ a, M a b ^ 2 := by
      intro b
      have hf : ∀ k, ∑ a', e k a' * M a' b = cf b k * ∑ a', e k a' ^ 2 :=
        fun k => inner_orth e horth (fun a => M a b) (cf b) (hcf b) k
      rw [sq_sum_cols e horth (fun a => M a b) (cf b) (hcf b)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hf k]
      rcases norm_zero_or_one e hnorm k with h | h <;> rw [h] <;> ring
    calc ∑ k, ∑ b, (∑ a', e k a' * M a' b) ^ 2
        = ∑ b, ∑ k, (∑ a', e k a' * M a' b) ^ 2 := Finset.sum_comm
      _ = ∑ b, ∑ a, M a b ^ 2 := Finset.sum_congr rfl (fun b _ => hcol b)
      _ = ∑ a, ∑ b, M a b ^ 2 := Finset.sum_comm

end GwExponent.Algebra
