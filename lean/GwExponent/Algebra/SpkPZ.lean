-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Paley-Zygmund at one half (package `SpkPZ`)

For a finite probability law `P` on sign vectors and `Y ≥ 0` with `E Y² ≤ 3 (E Y)²`:
  `P(Y ≥ E Y / 2) ≥ 1/12`.

Source: SPIKE.md Lemma 0 (b) proof ("Paley-Zygmund: P(Y ≥ E Y/2) ≥ (1/4)(E Y)²/E Y² ≥ 1/12").

Proof plan. Let `a = E Y = expect P Y`, `B = {x : a/2 ≤ Y x}`, `p = expect P 1_B`.
1. `a ≥ 0` (`Finset.sum_nonneg`, `mul_nonneg`). If `a = 0`: every `x` is in `B` (`0 ≤ Y x`), so `p = ∑ P = 1 ≥ 1/12`.
2. If `a > 0`: `Y ≤ a/2 + Y 1_B` pointwise (`split_ifs`, `linarith`), so `a ≤ a/2 + E[Y 1_B]` (`hP1`, monotonicity).
3. Cauchy-Schwarz for the weights `P`: `E[Y 1_B]² ≤ E[Y²] E[1_B]` (`Finset.sum_mul_sq_le_sq_mul_sq` with
   `√P x · Y x 1_B` and `√P x · 1_B`, `Real.sq_sqrt`, `Real.mul_self_sqrt`, `1_B² = 1_B`).
4. `(a/2)² ≤ E[Y 1_B]² ≤ E[Y²] p ≤ 3 a² p`, hence `p ≥ 1/12` (`a² > 0`, `nlinarith` or `le_div_iff₀`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem paley_zygmund_half {κ : Type*} [Fintype κ] [DecidableEq κ] (P : (κ → Bool) → ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (Y : (κ → Bool) → ℝ) (hY : ∀ x, 0 ≤ Y x)
    (h3 : expect P (fun x => Y x ^ 2) ≤ 3 * expect P Y ^ 2) :
    1 / 12 ≤ expect P (fun x => if expect P Y / 2 ≤ Y x then (1 : ℝ) else 0) := by
  -- `a = E Y` and the indicator `I` of `{a/2 ≤ Y}`, written out once for the proof
  obtain ⟨a, ha⟩ : ∃ a, a = GwExponent.Streaming.expect P Y := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : (κ → Bool) → ℝ, I = fun x => if a / 2 ≤ Y x then (1 : ℝ) else 0 :=
    ⟨_, rfl⟩
  rw [← ha]
  have hI' : GwExponent.Streaming.expect P (fun x => if a / 2 ≤ Y x then (1 : ℝ) else 0) = GwExponent.Streaming.expect P I := by rw [hI]
  rw [hI']
  have ha0 : 0 ≤ a := by
    rw [ha]; exact Finset.sum_nonneg (fun x _ => mul_nonneg (hP0 x) (hY x))
  have hI01 : ∀ x, I x * I x = I x := by
    intro x; rw [hI]; dsimp only; split_ifs <;> norm_num
  have hI0 : ∀ x, 0 ≤ I x := by
    intro x; rw [hI]; dsimp only; split_ifs <;> norm_num
  have hpI : 0 ≤ GwExponent.Streaming.expect P I := Finset.sum_nonneg (fun x _ => mul_nonneg (hP0 x) (hI0 x))
  rcases ha0.eq_or_lt with h0 | hpos
  · -- degenerate case `a = 0`: every point is in the set, so `E 1_B = E 1 = 1`
    have hall : ∀ x, I x = 1 := by
      intro x
      rw [hI]; dsimp only
      have hle : a / 2 ≤ Y x := by rw [← h0]; linarith [hY x]
      simp [hle]
    have : GwExponent.Streaming.expect P I = 1 := by
      unfold GwExponent.Streaming.expect; simp only [hall, mul_one, hP1]
    rw [this]; norm_num
  · -- case `a > 0`
    -- pointwise: `Y ≤ a/2 + Y 1_B`
    have hpt : ∀ x, Y x ≤ a / 2 + Y x * I x := by
      intro x
      rw [hI]; dsimp only
      split_ifs with h
      · linarith
      · have := not_le.mp h; linarith
    -- `a/2 ≤ E[Y 1_B]`
    have hsum : a / 2 ≤ GwExponent.Streaming.expect P (fun x => Y x * I x) := by
      have h2 : ∑ x, P x * Y x ≤ ∑ x, P x * (a / 2 + Y x * I x) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hP0 x))
      have h3' : ∑ x, P x * (a / 2 + Y x * I x)
          = a / 2 * ∑ x, P x + GwExponent.Streaming.expect P (fun x => Y x * I x) := by
        unfold GwExponent.Streaming.expect
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [h3', hP1, mul_one] at h2
      have h1 : a = ∑ x, P x * Y x := by rw [ha]; rfl
      rw [← h1] at h2
      linarith
    -- Cauchy-Schwarz with weights `P`
    have hs : ∀ x, Real.sqrt (P x) * Real.sqrt (P x) = P x := fun x => Real.mul_self_sqrt (hP0 x)
    have hCS : (GwExponent.Streaming.expect P (fun x => Y x * I x)) ^ 2
        ≤ GwExponent.Streaming.expect P (fun x => Y x ^ 2) * GwExponent.Streaming.expect P I := by
      have key := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (κ → Bool))
        (fun x => Real.sqrt (P x) * Y x) (fun x => Real.sqrt (P x) * I x)
      have e1 : ∑ x, (Real.sqrt (P x) * Y x) * (Real.sqrt (P x) * I x)
          = GwExponent.Streaming.expect P (fun x => Y x * I x) := by
        unfold GwExponent.Streaming.expect
        exact Finset.sum_congr rfl (fun x _ => by linear_combination (Y x * I x) * hs x)
      have e2 : ∑ x, (Real.sqrt (P x) * Y x) ^ 2 = GwExponent.Streaming.expect P (fun x => Y x ^ 2) := by
        unfold GwExponent.Streaming.expect
        exact Finset.sum_congr rfl (fun x _ => by linear_combination (Y x ^ 2) * hs x)
      have e3 : ∑ x, (Real.sqrt (P x) * I x) ^ 2 = GwExponent.Streaming.expect P I := by
        unfold GwExponent.Streaming.expect
        exact Finset.sum_congr rfl (fun x _ =>
          by linear_combination (I x ^ 2) * hs x + P x * hI01 x)
      rw [e1, e2, e3] at key
      exact key
    -- `(a/2)² ≤ E[Y²] p ≤ 3 a² p`
    have hsq : (a / 2) ^ 2 ≤ (GwExponent.Streaming.expect P (fun x => Y x * I x)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsum 2
    have h4 : GwExponent.Streaming.expect P (fun x => Y x ^ 2) * GwExponent.Streaming.expect P I ≤ 3 * a ^ 2 * GwExponent.Streaming.expect P I :=
      mul_le_mul_of_nonneg_right (by rw [ha]; exact h3) hpI
    have ha2 : 0 < a ^ 2 := pow_pos hpos 2
    nlinarith [ha2, hsq, h4, hCS]

end GwExponent.Algebra
