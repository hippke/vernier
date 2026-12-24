-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvRound

/-!
# Nv: Taylor bounds of `exp` on `[0, 1]` with directed rounding

For `q > 0` and `t = x/q ≥ 0`:
* `tayLoV q x n / q ≤ exp t` (every `x`, every `n`);
* `exp t ≤ tayHiV q x n / q` for `x ≤ q` (`t ≤ 1`) and `n ≥ 1`.

Proof plan (pattern: GwQ5/Sound.lean `loop_sound`).
* `tayLo_succ`, `tayHi_succ`: unfolding equations, `rfl` (as `loop_succ` in GwQ5).
* `tayLo_inv` (frozen below): induction on `n` generalizing `m u acc`. Step: the new term
  `(u*x/(q*(m+1)) : ℕ)/q ≤ (u/q)·t/(m+1) ≤ t^m/m! · t/(m+1) = t^(m+1)/(m+1)!`
  (`natDiv_le`, `field_simp`, `pow_succ`, `Nat.factorial_succ`, `mul_le_mul_of_nonneg_right`);
  the new accumulator by `Finset.sum_range_succ` and `add_div`.
* `tayLoV_le`: `tayLo_inv` at `m = 0, u = q, acc = 0` gives `≤ Σ_{i<n} t^i/i!`; finish with
  `Real.sum_le_exp_of_nonneg` (`t ≥ 0`).
* `tayHi_inv`: the same with `≥` and `le_natDiv_succ` (rounding up: `+1`).
* `le_tayHiV`: `Real.exp_bound'` (`0 ≤ t ≤ 1`, `0 < n`):
  `exp t ≤ Σ_{m<n} t^m/m! + t^n (n+1)/(n!·n)`; bound `t^n ≤ 1` (`pow_le_one₀`) and `(n+1)/n ≤ 2`, so the
  remainder is `≤ 2/n!`; `(2q/n! + 1 : ℕ)/q ≥ 2/n!` by `le_natDiv_succ` (divide by `q`). Combine with
  `tayHi_inv` at `m = 0, u = q, acc = 0` and `Nat.cast_add`, `add_div`.
-/

open Real Finset

namespace GwPaper.Nv

theorem tayLo_inv {q x : ℕ} (hq : 0 < q) :
    ∀ n m u acc : ℕ, (u : ℝ) / q ≤ ((x : ℝ) / q) ^ m / (m.factorial : ℝ) →
      (acc : ℝ) / q ≤ ∑ i ∈ range m, ((x : ℝ) / q) ^ i / (i.factorial : ℝ) →
      (tayLo q x n m u acc : ℝ) / q ≤ ∑ i ∈ range (m + n), ((x : ℝ) / q) ^ i / (i.factorial : ℝ) := by
  intro n
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : (0 : ℝ) ≤ (x : ℝ) / q := by positivity
  induction n with
  | zero => intro m u acc _ h; simpa [tayLo] using h
  | succ n ih =>
    intro m u acc hu hacc
    have hstep : tayLo q x (n + 1) m u acc = tayLo q x n (m + 1) (u * x / (q * (m + 1))) (acc + u) := rfl
    rw [hstep, show m + (n + 1) = (m + 1) + n by ring]
    refine ih (m + 1) _ _ ?_ ?_
    · have hj : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hqm : (0 : ℝ) < (q : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
      calc (((u * x / (q * (m + 1)) : ℕ)) : ℝ) / q
          ≤ ((u * x : ℕ) : ℝ) / ((q * (m + 1) : ℕ) : ℝ) / q :=
            div_le_div_of_nonneg_right (natDiv_le _ _) hq'.le
        _ = (u : ℝ) / q * ((x : ℝ) / q) / ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp
        _ ≤ ((x : ℝ) / q) ^ m / (m.factorial : ℝ) * ((x : ℝ) / q) / ((m + 1 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ hj.le
            exact mul_le_mul_of_nonneg_right hu ht
        _ = ((x : ℝ) / q) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, pow_succ]; push_cast
            have : (m.factorial : ℝ) ≠ 0 := by positivity
            field_simp
    · rw [sum_range_succ]; push_cast; rw [add_div]; linarith


theorem tayHi_inv {q x : ℕ} (hq : 0 < q) :
    ∀ n m u acc : ℕ, ((x : ℝ) / q) ^ m / (m.factorial : ℝ) ≤ (u : ℝ) / q →
      ∑ i ∈ range m, ((x : ℝ) / q) ^ i / (i.factorial : ℝ) ≤ (acc : ℝ) / q →
      ∑ i ∈ range (m + n), ((x : ℝ) / q) ^ i / (i.factorial : ℝ) ≤ (tayHi q x n m u acc : ℝ) / q := by
  intro n
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : (0 : ℝ) ≤ (x : ℝ) / q := by positivity
  induction n with
  | zero => intro m u acc _ h; simpa [tayHi] using h
  | succ n ih =>
    intro m u acc hu hacc
    have hstep : tayHi q x (n + 1) m u acc = tayHi q x n (m + 1) (u * x / (q * (m + 1)) + 1) (acc + u) := rfl
    rw [hstep, show m + (n + 1) = (m + 1) + n by ring]
    refine ih (m + 1) _ _ ?_ ?_
    · have hj : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hqm : (0 : ℝ) < (q : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
      calc ((x : ℝ) / q) ^ (m + 1) / ((m + 1).factorial : ℝ)
          = ((x : ℝ) / q) ^ m / (m.factorial : ℝ) * ((x : ℝ) / q) / ((m + 1 : ℕ) : ℝ) := by
            rw [Nat.factorial_succ, pow_succ]; push_cast
            have : (m.factorial : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ (u : ℝ) / q * ((x : ℝ) / q) / ((m + 1 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ hj.le
            exact mul_le_mul_of_nonneg_right hu ht
        _ = ((u * x : ℕ) : ℝ) / ((q * (m + 1) : ℕ) : ℝ) / q := by
            push_cast; field_simp
        _ ≤ (((u * x / (q * (m + 1)) + 1 : ℕ)) : ℝ) / q := by
            apply div_le_div_of_nonneg_right _ hq'.le
            exact le_natDiv_succ _ (by positivity)
    · rw [sum_range_succ]; push_cast; rw [add_div]; linarith

theorem tayLoV_le (q x n : ℕ) (hq : 0 < q) : (tayLoV q x n : ℝ) / q ≤ Real.exp ((x : ℝ) / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : (0 : ℝ) ≤ (x : ℝ) / q := by positivity
  have h := tayLo_inv (x := x) hq n 0 q 0 (by simp [div_self hq'.ne']) (by simp)
  unfold tayLoV
  refine h.trans ?_
  simpa using Real.sum_le_exp_of_nonneg ht n

theorem le_tayHiV (q x n : ℕ) (hq : 0 < q) (hx : x ≤ q) (hn : 0 < n) :
    Real.exp ((x : ℝ) / q) ≤ (tayHiV q x n : ℝ) / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : (0 : ℝ) ≤ (x : ℝ) / q := by positivity
  have ht1 : (x : ℝ) / q ≤ 1 := by rw [div_le_one hq']; exact_mod_cast hx
  have h := tayHi_inv (x := x) hq n 0 q 0 (by simp [div_self hq'.ne']) (by simp)
  have hb := Real.exp_bound' ht ht1 hn
  have hnf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrem : ((x : ℝ) / q) ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n) ≤ 2 / (n.factorial : ℝ) := by
    have hp : ((x : ℝ) / q) ^ n ≤ 1 := pow_le_one₀ ht ht1
    rw [div_le_div_iff₀ (by positivity) hnf]
    have : ((x : ℝ) / q) ^ n * ((n : ℝ) + 1) ≤ 2 * n := by nlinarith [pow_nonneg ht n]
    nlinarith [this]
  have hr2 : 2 / (n.factorial : ℝ) ≤ ((2 * q / n.factorial + 1 : ℕ) : ℝ) / q := by
    have := le_natDiv_succ (2 * q) (d := n.factorial) (Nat.factorial_pos n)
    calc 2 / (n.factorial : ℝ) = ((2 * q : ℕ) : ℝ) / (n.factorial : ℝ) / q := by
          push_cast; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right this hq'.le
  unfold tayHiV
  push_cast at hr2 ⊢
  rw [add_div]
  simp only [zero_add] at h
  linarith

end GwPaper.Nv
