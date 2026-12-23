-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs

/-!
# Moments of words under independent ±1 coordinates (package `SpXMoment`)

Source: SPINE2.md Lemma 2.2, proof, first step: `E_μ ∏_a X_{i_a} = ∏_l E X_l^{n_l} = ∏_l μ_l^{[n_l odd]}`.
Statement for every `μ : ι → ℝ` (the product "law" `prodLaw μ` is a signed weight for `|μ_l| > 1`; the identity is
polynomial and needs no range condition).

Proof plan.
1. `∏_a sgn (x (w a)) = ∏_l sgn (x l) ^ #(w⁻¹ l)` (`Finset.prod_fiberwise` / `Finset.prod_comp`), and
   `sgn b ^ n = if n % 2 = 1 then sgn b else 1` (`sgn b ^ 2 = 1`, `pow_mul`, `Nat.mod_two_eq_one_iff_odd`).
2. Expectation of a product of single-coordinate factors under `prodLaw μ`: `expect (prodLaw μ) (∏_l φ_l (x l)) =
   ∏_l ∑_{b : Bool} (1 + μ_l sgn b)/2 · φ_l b` (`Fintype.prod_sum` / `Finset.prod_univ_sum` over `ι → Bool`,
   `expect`, `prodLaw`, `Finset.prod_mul_distrib`).
3. One coordinate: `∑_b (1 + μ sgn b)/2 · sgn b = μ`, `∑_b (1 + μ sgn b)/2 = 1` (`Fintype.sum_bool`, `sgn`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- `sgn b ^ n` is `sgn b` for odd `n` and `1` for even `n`. -/
private lemma sgn_pow_eq (b : Bool) (n : ℕ) : sgn b ^ n = if n % 2 = 1 then sgn b else 1 := by
  rcases Nat.even_or_odd n with h | h
  · rw [if_neg (by rw [Nat.even_iff] at h; omega)]
    cases b
    · simp [sgn, h.neg_one_pow]
    · simp [sgn]
  · rw [if_pos (by rw [Nat.odd_iff] at h; exact h)]
    cases b
    · simp [sgn, h.neg_one_pow]
    · simp [sgn]

/-- One coordinate: `∑_b (1 + μ sgn b)/2 · sgn b ^ n` is `μ` for odd `n` and `1` for even `n`. -/
private lemma sum_bool_weight (μ : ℝ) (n : ℕ) :
    ∑ b : Bool, (1 + μ * sgn b) / 2 * sgn b ^ n = if n % 2 = 1 then μ else 1 := by
  rw [Fintype.sum_bool, sgn_pow_eq, sgn_pow_eq]
  by_cases h : n % 2 = 1 <;> simp [h, sgn] <;> ring

/-- Sign of a word letter product: `∏_a sgn (x (w a)) = ∏_l sgn (x l) ^ #(w⁻¹ l)`. -/
private lemma prod_sgn_word (x : ι → Bool) (w : Fin D → ι) :
    ∏ a, sgn (x (w a)) = ∏ l, sgn (x l) ^ (univ.filter (fun a => w a = l)).card := by
  calc ∏ a, sgn (x (w a)) = ∏ l, ∏ a ∈ univ with w a = l, sgn (x (w a)) :=
        (Finset.prod_fiberwise univ w (fun a => sgn (x (w a)))).symm
    _ = ∏ l, ∏ a ∈ univ with w a = l, sgn (x l) :=
        prod_congr rfl (fun l _ => prod_congr rfl (fun a ha => by rw [(mem_filter.1 ha).2]))
    _ = ∏ l, sgn (x l) ^ (univ.filter (fun a => w a = l)).card := by
        simp [prod_const]

theorem expect_prodLaw_word (μ : ι → ℝ) (w : Fin D → ι) :
    expect (prodLaw μ) (fun x => ∏ a, sgn (x (w a))) = momW μ univ w := by
  unfold GwExponent.Streaming.expect prodLaw momW
  simp_rw [prod_sgn_word, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (l : ι) (b : Bool) =>
    (1 + μ l * sgn b) / 2 * sgn b ^ (univ.filter (fun a => w a = l)).card)]
  exact prod_congr rfl (fun l _ => sum_bool_weight (μ l) _)

end GwExponent.Algebra
