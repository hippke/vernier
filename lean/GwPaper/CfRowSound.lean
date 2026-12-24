-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfDefs

/-!
# CfRowSound: soundness of the Poisson row `cfRow`

`cfRow a B n j x = [x_j, …, x_{j+n-1}]`, `x_{k+1} = ⌊x_k a / (B (k+1))⌋`. If `x/2^512 ≤ poisW(a/B, j)` then every
entry `k < n` satisfies `x_{j+k}/2^512 ≤ poisW(a/B, j+k)` (pattern: GwQ5/Sound.lean `loop_sound`, `poisW_succ`).

## Plan
* `cfRow_length`: induction on `n` generalizing `j x` (`cfRow` unfolds by `rfl`: `cfRow a B (n+1) j x =
  x :: cfRow a B n (j+1) (x * a / (B * (j+1)))`).
* `cfRow_sound`: induction on `n` generalizing `j x k`; `k = 0`: head; `k = k'+1`: apply IH at `j+1` with the new
  `x`, using `poisW_succ` (copy from GwQ5.Sound: `poisW μ (j+1) = poisW μ j * μ / (j+1)`) and
  `Nat.cast_div_le`; `j + 1 + k' = j + (k'+1)` by `ring`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private lemma cfrs_succ (a B n j x : ℕ) :
    cfRow a B (n + 1) j x = x :: cfRow a B n (j + 1) (x * a / (B * (j + 1))) := rfl

private lemma cfrs_zero (a B j x : ℕ) : cfRow a B 0 j x = [] := rfl

theorem cfRow_length (a B n j x : ℕ) : (cfRow a B n j x).length = n := by
  induction n generalizing j x with
  | zero => rw [cfrs_zero]; rfl
  | succ n ih => rw [cfrs_succ, List.length_cons, ih]

private lemma cfrs_poisW_succ (μ : ℝ) (j : ℕ) :
    GwQ1.poisW μ (j + 1) = GwQ1.poisW μ j * μ / ((j + 1 : ℕ) : ℝ) := by
  unfold GwQ1.poisW
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

theorem cfRow_sound {a B : ℕ} (hB : 0 < B) : ∀ (n j x k : ℕ), k < n →
    (x : ℝ) / cfsW ≤ GwQ1.poisW ((a : ℝ) / B) j →
    (((cfRow a B n j x).getD k 0 : ℕ) : ℝ) / cfsW ≤ GwQ1.poisW ((a : ℝ) / B) (j + k) := by
  have hs : (0 : ℝ) < (cfsW : ℝ) := by
    have : 0 < cfsW := by unfold cfsW; exact Nat.two_pow_pos 512
    exact_mod_cast this
  have hμ0 : (0 : ℝ) ≤ (a : ℝ) / B := by positivity
  generalize cfsW = S at hs ⊢
  intro n
  induction n with
  | zero => intro j x k hk; omega
  | succ n ih =>
    intro j x k hk hx
    rw [cfrs_succ]
    cases k with
    | zero => simpa using hx
    | succ k' =>
      rw [List.getD_cons_succ, show j + (k' + 1) = (j + 1) + k' by ring]
      refine ih (j + 1) _ k' (by omega) ?_
      have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [cfrs_poisW_succ]
      have hBj : (0 : ℝ) < ((B * (j + 1) : ℕ) : ℝ) := by positivity
      calc (((x * a / (B * (j + 1)) : ℕ) : ℝ)) / S
          ≤ (((x * a : ℕ) : ℝ) / ((B * (j + 1) : ℕ) : ℝ)) / S :=
            div_le_div_of_nonneg_right (Nat.cast_div_le) hs.le
        _ = (x : ℝ) / S * ((a : ℝ) / B) / ((j + 1 : ℕ) : ℝ) := by
            push_cast; field_simp
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hj.le
            exact mul_le_mul_of_nonneg_right hx hμ0

end GwPaper.Cr
