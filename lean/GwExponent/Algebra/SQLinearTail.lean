-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs
import GwExponent.Algebra.ValTensorPow
import GwExponent.Algebra.ValLowDeg

/-!
# Tail of a linear form under the frame bound at length 8 (package `SQLinearTail`)

Source: SQ.md sect. 0 item 2 ("the response of one query is a linear form <a, μ_θ>/n, and its 16th moment over labels
is the word-length-8 frame sum with c = a^(x8)") and the last step of the proof of Corollary 2.1.

Statement (`linear_tail_count`): if `FrameBound μ 8 K`, `K ≥ 0`, `s > 0`, then for every `a : ι → ℝ`
`#{θ : s ‖a‖ < |<a, μ_θ>|} ≤ |Θ| K / s^16`.

Proof plan.
* Words of length 1: `c w = a (w 0)` on `Fin 1 → ι`; `∑_w c w ∏_t μ(w t) = ∑_i a i μ i` and `∑_w c w² = ∑_i a i²`
  (`(Equiv.funUnique (Fin 1) ι).sum_comp`, `Fin.prod_univ_one`).
* `frame_pow μ (q := 8) (j := 1)` needs `FrameBound μ (8 * 1) K` (`by simpa using hK`, `Nat.mul_one`); it gives
  `eθ (<a,μ>^16) ≤ K (‖a‖²)^8`.
* If `‖a‖² = 0` then all `a i = 0` (`Finset.sum_eq_zero_iff_of_nonneg`), `<a, μ> = 0`, the filter is empty.
* Else `markov_count` (ValLowDeg) with threshold `s √(‖a‖²) > 0` and exponent `8`: `count · s^16 (‖a‖²)^8 ≤ |Θ| K (‖a‖²)^8`
  (`(s √A)^16 = s^16 A^8`: `mul_pow`, `pow_mul`, `Real.sq_sqrt`); divide (`le_div_iff₀`). The strict filter is a
  subset of the non-strict one.
-/

open Finset
open GwExponent.Streaming

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] {Θ : Type*} [Fintype Θ]

/-- Sum over the words of length one: `∑_{w : Fin 1 → ι} f (w 0) = ∑_i f i`. -/
private lemma sum_fin_one_word (f : ι → ℝ) :
    ∑ w : Fin 1 → ι, f (w 0) = ∑ i, f i :=
  (Equiv.funUnique (Fin 1) ι).sum_comp f

omit [Fintype Θ] in
/-- The linear form `∑_i a i μ_i` is the word series of length one with coefficients `c w = a (w 0)`. -/
private lemma linear_eq_word (μ : Θ → ι → ℝ) (a : ι → ℝ) (θ : Θ) :
    ∑ i, a i * μ θ i = ∑ w : Fin 1 → ι, a (w 0) * ∏ t, μ θ (w t) := by
  rw [← sum_fin_one_word (fun i => a i * μ θ i)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fin.prod_univ_one]

/-- Frame bound at length 8 for the linear form: `E_θ ⟨a, μ_θ⟩^16 ≤ K (‖a‖²)^8`. -/
private lemma linear_moment (μ : Θ → ι → ℝ) {K : ℝ} (hK : FrameBound μ 8 K) (a : ι → ℝ) :
    eθ (fun θ => (∑ i, a i * μ θ i) ^ (2 * 8)) ≤ K * (∑ i, a i ^ 2) ^ 8 := by
  classical
  have h : eθ (fun θ => (∑ w : Fin 1 → ι, a (w 0) * ∏ t, μ θ (w t)) ^ (2 * 8)) ≤
      K * (∑ w : Fin 1 → ι, (a (w 0)) ^ 2) ^ 8 :=
    frame_pow μ (q := 8) (j := 1) (by rw [Nat.mul_one]; exact hK) (fun w => a (w 0))
  rw [sum_fin_one_word (fun i => a i ^ 2)] at h
  have hL : eθ (fun θ => (∑ i, a i * μ θ i) ^ (2 * 8)) =
      eθ (fun θ => (∑ w : Fin 1 → ι, a (w 0) * ∏ t, μ θ (w t)) ^ (2 * 8)) := by
    unfold eθ
    congr 1
    refine Finset.sum_congr rfl fun θ _ => ?_
    dsimp only
    rw [linear_eq_word μ a θ]
  rw [hL]
  exact h

/-- Tail count of a linear form under the frame bound at length 8 (Corollary 2.1 step). -/
theorem linear_tail_count (μ : Θ → ι → ℝ) {K : ℝ} (hK : FrameBound μ 8 K) (hK0 : 0 ≤ K)
    (a : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    ((univ.filter (fun θ => s * Real.sqrt (∑ i, a i ^ 2) < |∑ i, a i * μ θ i|)).card : ℝ) ≤
      Fintype.card Θ * (K / s ^ 16) := by
  set A : ℝ := ∑ i, a i ^ 2 with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcardΘ : (0 : ℝ) ≤ Fintype.card Θ := Nat.cast_nonneg _
  have hE : eθ (fun θ => (∑ i, a i * μ θ i) ^ (2 * 8)) ≤ K * A ^ 8 := linear_moment μ hK a
  rcases eq_or_lt_of_le hA0 with hA | hA
  · -- degenerate case: `‖a‖² = 0`, so every `a i = 0`, the linear form vanishes and the filter is empty
    have hA' : ∑ i, a i ^ 2 = 0 := by rw [← hAdef]; exact hA.symm
    have ha0 : ∀ i, a i = 0 := by
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1 hA' i
        (Finset.mem_univ _)
      exact (pow_eq_zero_iff two_ne_zero).1 h
    have hempty : univ.filter (fun θ => s * Real.sqrt A < |∑ i, a i * μ θ i|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro θ _
      have h0 : ∑ i, a i * μ θ i = 0 := by simp [ha0]
      rw [h0, ← hA]
      simp
    rw [hempty, Finset.card_empty]
    simp only [Nat.cast_zero]
    exact mul_nonneg hcardΘ (div_nonneg hK0 (pow_nonneg hs.le 16))
  · -- main case: Markov's inequality at threshold `s √A`
    have ht : 0 < s * Real.sqrt A := mul_pos hs (Real.sqrt_pos.2 hA)
    have hM := markov_count (fun θ => ∑ i, a i * μ θ i) ht 8
    have hpow : (s * Real.sqrt A) ^ (2 * 8) = s ^ 16 * A ^ 8 := by
      have h2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0
      calc (s * Real.sqrt A) ^ (2 * 8) = s ^ 16 * (Real.sqrt A ^ 2) ^ 8 := by ring
        _ = s ^ 16 * A ^ 8 := by rw [h2]
    rw [hpow] at hM
    -- the strict filter is contained in the non-strict one
    have hsub_nat : (univ.filter (fun θ => s * Real.sqrt A < |∑ i, a i * μ θ i|)).card ≤
        (univ.filter (fun θ => s * Real.sqrt A ≤ |∑ i, a i * μ θ i|)).card :=
      Finset.card_le_card fun θ hθ =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hθ).1, (Finset.mem_filter.1 hθ).2.le⟩
    have hsub : ((univ.filter (fun θ => s * Real.sqrt A < |∑ i, a i * μ θ i|)).card : ℝ) ≤
        ((univ.filter (fun θ => s * Real.sqrt A ≤ |∑ i, a i * μ θ i|)).card : ℝ) := by
      exact_mod_cast hsub_nat
    have hA8 : 0 < A ^ 8 := pow_pos hA 8
    have hs16 : 0 < s ^ 16 := pow_pos hs 16
    have h1 : ((univ.filter (fun θ => s * Real.sqrt A < |∑ i, a i * μ θ i|)).card : ℝ) *
        (s ^ 16 * A ^ 8) ≤ Fintype.card Θ * (K * A ^ 8) := by
      have h3 : ((univ.filter (fun θ => s * Real.sqrt A < |∑ i, a i * μ θ i|)).card : ℝ) *
          (s ^ 16 * A ^ 8) ≤ ((univ.filter (fun θ => s * Real.sqrt A ≤ |∑ i, a i * μ θ i|)).card : ℝ) *
          (s ^ 16 * A ^ 8) :=
        mul_le_mul_of_nonneg_right hsub (by positivity)
      exact le_trans h3 (le_trans hM (mul_le_mul_of_nonneg_left hE hcardΘ))
    have h2 : ((univ.filter (fun θ => s * Real.sqrt A < |∑ i, a i * μ θ i|)).card : ℝ) * s ^ 16 * A ^ 8 ≤
        Fintype.card Θ * K * A ^ 8 := by
      calc _ = _ * (s ^ 16 * A ^ 8) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have key := le_of_mul_le_mul_right h2 hA8
    rw [← mul_div_assoc, le_div_iff₀ hs16]
    exact key

end GwExponent.Algebra
