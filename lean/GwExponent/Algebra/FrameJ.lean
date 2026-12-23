-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TrigTensor
import GwExponent.Algebra.BoxSieve
import GwExponent.Algebra.BoxLift

/-!
# Lemma 1.4 (generic): frame estimate at every word length `j ≥ 8` (package `FrameJ`)

For a three-frequency phase ensemble with an 8-tuple box count `B`, every `j ≥ 8` and all real coefficients `c`
on words of length `j` over `L × Fin 2`:
  `E_θ (∑_w c_w μ_{θ,w})² ≤ 729 · B · |L|^{j-8} · β^{2j} · ‖c‖²`.
The constant `729` is absolute (no `C^j`): the `2^j` of Cauchy-Schwarz over sign patterns cancels against the
`2^{-j}` of the tensor Parseval identity.

Source: LOWER.md sect. 1.4, Lemma 1.4 and its proof.

Proof plan.
1. `trig_expand`: the real sum equals `β^j ∑_e A_e(θ)` (as a complex number), so its square is
   `|β|^{2j} |∑_e A_e|² ≤ β^{2j} 2^j ∑_e |A_e|²` (Cauchy-Schwarz over `2^j` terms:
   `norm_sum_le` + `inner_mul_le_norm_mul_norm`, or `sq_sum_le_card_mul_sum_sq`).
2. For each `e`: `box_sieve` with `S = Fin j → L`, `y = tupleVec v e`, `c = ctil c e`,
   and the box count from `boxCount_lift` (`B_j = |L|^{j-8} B`).
3. `∑_e ‖ctil c e‖² = 2^{-j} ‖c‖²` (`tensor_parseval`); `Fintype.card (PLabel M) = ∏ M_d`
   (`Fintype.card_pi`, `Fintype.card_fin`); unfold `eθ`.
-/

open Finset

namespace GwExponent.Algebra

/-- The square of a real number is the square of the norm of its complex cast. -/
private lemma sq_eq_norm_sq_ofReal (x : ℝ) : x ^ 2 = ‖((x : ℝ) : ℂ)‖ ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Cauchy-Schwarz over the `Fintype.card ι` sign patterns: `‖∑ F‖² ≤ card · ∑ ‖F‖²`. -/
private lemma norm_sum_sq_le_card {ι : Type*} [Fintype ι] (F : ι → ℂ) :
    ‖∑ e, F e‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ e, ‖F e‖ ^ 2 := by
  have h1 : ‖∑ e, F e‖ ≤ ∑ e, ‖F e‖ := norm_sum_le _ _
  have h2 : ‖∑ e, F e‖ ^ 2 ≤ (∑ e, ‖F e‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (∑ e, ‖F e‖) ^ 2 ≤ ((univ : Finset ι).card : ℝ) * ∑ e, ‖F e‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_univ] at h3
  exact h2.trans h3

theorem frame_of_boxCount {L : Type*} [Fintype L] [DecidableEq L] (M : Fin 3 → ℕ) (hM : ∀ d, 1 ≤ M d)
    (v : L → Fin 3 → ℝ) (β : ℝ) {B : ℝ} (hB : BoxCount v M 8 B) (j : ℕ) (hj : 8 ≤ j) :
    FrameBound (fun θ : PLabel M => phaseMean β v θ) j
      (729 * B * (Fintype.card L : ℝ) ^ (j - 8) * β ^ (2 * j)) := by
  intro c
  set Bj : ℝ := (Fintype.card L : ℝ) ^ (j - 8) * B with hBj
  have hbox : BoxCount v M j Bj := boxCount_lift v M hB j hj
  set F : (Fin j → Bool) → PLabel M → ℂ :=
    fun e θ => ∑ l : Fin j → L, ctil c e l * cexp (pdot θ (tupleVec v e l)) with hF
  have hpt : ∀ θ : PLabel M,
      (∑ w : Fin j → L × Fin 2, c w * ∏ t, phaseMean β v θ (w t)) ^ 2
        = β ^ (2 * j) * ‖∑ e, F e θ‖ ^ 2 := by
    intro θ
    have h1 := trig_expand β v j c θ
    rw [sq_eq_norm_sq_ofReal, h1, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, ← pow_mul, mul_comm j 2, pow_mul, sq_abs, ← pow_mul]
  have hsieve : ∀ e : Fin j → Bool,
      ∑ θ : PLabel M, ‖F e θ‖ ^ 2 ≤
        729 * Bj * (∏ d, (M d : ℝ)) * ∑ l, ‖ctil c e l‖ ^ 2 :=
    fun e => box_sieve M hM (tupleVec v e) Bj (fun z => hbox e z) (ctil c e)
  have hpars := tensor_parseval (L := L) j c
  have hcard : (Fintype.card (Fin j → Bool) : ℝ) = 2 ^ j := by simp
  have hP : (Fintype.card (PLabel M) : ℝ) = ∏ d, (M d : ℝ) := by
    simp [PLabel, Fintype.card_pi, Nat.cast_prod]
  have hPpos : (0 : ℝ) < Fintype.card (PLabel M) := by
    rw [hP]
    exact Finset.prod_pos fun d _ => by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hM d) |> Nat.pos_of_ne_zero)
  have h2 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  -- Cauchy-Schwarz over the sign patterns, then summed over the labels
  have hcs : ∑ θ : PLabel M, ‖∑ e, F e θ‖ ^ 2 ≤ 2 ^ j * ∑ e, ∑ θ : PLabel M, ‖F e θ‖ ^ 2 := by
    calc ∑ θ : PLabel M, ‖∑ e, F e θ‖ ^ 2
        ≤ ∑ θ : PLabel M, (Fintype.card (Fin j → Bool) : ℝ) * ∑ e, ‖F e θ‖ ^ 2 :=
          Finset.sum_le_sum fun θ _ => norm_sum_sq_le_card _
      _ = 2 ^ j * ∑ e, ∑ θ : PLabel M, ‖F e θ‖ ^ 2 := by
          rw [← hcard, ← Finset.mul_sum, Finset.sum_comm]
  -- the sieve bound summed over the patterns, then Parseval
  have hsv : ∑ e : Fin j → Bool, ∑ θ : PLabel M, ‖F e θ‖ ^ 2 ≤
      ∑ e : Fin j → Bool, 729 * Bj * (∏ d, (M d : ℝ)) * ∑ l, ‖ctil c e l‖ ^ 2 :=
    Finset.sum_le_sum fun e _ => hsieve e
  have hpars' : ∑ e : Fin j → Bool, 729 * Bj * (∏ d, (M d : ℝ)) * ∑ l, ‖ctil c e l‖ ^ 2
      = 729 * Bj * (∏ d, (M d : ℝ)) * ((1 / 2 : ℝ) ^ j * ∑ w, c w ^ 2) := by
    rw [← Finset.mul_sum, hpars]
  have hX : ∑ θ : PLabel M, (∑ w : Fin j → L × Fin 2, c w * ∏ t, phaseMean β v θ (w t)) ^ 2
      = β ^ (2 * j) * ∑ θ : PLabel M, ‖∑ e, F e θ‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => hpt θ
  have hmain : ∑ θ : PLabel M, (∑ w : Fin j → L × Fin 2, c w * ∏ t, phaseMean β v θ (w t)) ^ 2
      ≤ β ^ (2 * j) * (2 ^ j * (729 * Bj * (∏ d, (M d : ℝ)) * ((1 / 2 : ℝ) ^ j * ∑ w, c w ^ 2))) := by
    rw [hX]
    refine mul_le_mul_of_nonneg_left ?_ (by rw [pow_mul]; positivity)
    exact hcs.trans (mul_le_mul_of_nonneg_left (hsv.trans hpars'.le) (by positivity))
  unfold eθ
  rw [div_le_iff₀ hPpos, hP]
  refine hmain.trans (le_of_eq ?_)
  linear_combination (β ^ (2 * j) * 729 * (∏ d, (M d : ℝ)) * (∑ w, c w ^ 2) * Bj) * h2
    + (β ^ (2 * j) * 729 * (∏ d, (M d : ℝ)) * (∑ w, c w ^ 2)) * hBj

end GwExponent.Algebra
