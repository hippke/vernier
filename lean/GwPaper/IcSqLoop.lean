-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcCSq

/-!
# Ic: soundness of the second-moment loop `icSqLoop`

Package `IcSqLoop`. Notation `λ = 2(a/B)`, `τ = tn/td`, `T_n = icT λ n`, scale `s > 0`.
Invariant before step `j`:
`e^{-λ} T_{j+1} ≤ x/s`, `e^{-λ} Σ_{l≤j} T_l ≤ C/s`, `τ^{j+2}/(j+2)! ≤ v/s`, `icWsq λ τ j ≤ acc/s²`.
`ic_sqLoop_sound`: the invariant holds after `n` steps (at `j + n`), for the three returned components
`(acc, C, v)`.

## Proof plan
Induction on `n` generalizing `j x C v acc` (pattern: `GwQ5.loop_sound`, `GwQ9.loopU_sound`).
* `n = 0`: `icSqLoop a B tn td 0 j x C v acc = (acc, C, v)` by `rfl`; `add_zero`.
* step (`icSqLoop … (n+1) j x C v acc = icSqLoop … n (j+1) x' C' v' acc'` by `rfl`, state as a lemma):
  - `x'`: `T_{j+2} = T_{j+1} · λ(2(j+1)+3)/((j+2)(j+4))` (`ic_T_succ λ (j+1)`, cast `((j+1 : ℕ) : ℝ) = j + 1`),
    `λ (2j+5) = 2a(2j+5)/B`; so `e^{-λ}T_{j+2} ≤ (x/s) · 2a(2j+5)/(B(j+2)(j+4)) ≤ (⌊…⌋+1)/s`
    (`mul_le_mul_of_nonneg_right`, `GwQ5.le_div_succ`; denominators positive by `positivity`).
  - `C' = C + x`: `Finset.sum_range_succ`, `mul_add`, `add_div`, `linarith`.
  - `v'`: `τ^{j+3}/(j+3)! = τ^{j+2}/(j+2)! · τ/(j+3)` (`GwQ5.tau_succ`-type lemma: `pow_succ`,
    `Nat.factorial_succ`, `field_simp`), then `GwQ5.le_div_succ`.
  - `acc' = acc + v C`: `icWsq λ τ (j+1) = icWsq λ τ j + τ^{j+2}/(j+2)! · (e^{-λ} Σ_{l≤j} T_l)`
    (`Finset.sum_range_succ`), and `τ^{j+2}/(j+2)! · E ≤ (v/s)(C/s) = (v C)/(s s)` by `mul_le_mul`
    (nonnegativity: `ic_T_nonneg` with `λ ≥ 0`, `Real.exp_pos`, `Finset.sum_nonneg`, `positivity`).
  - apply the induction hypothesis at `j+1`; `j + 1 + n = j + (n+1)` by `ring`/`omega`.
-/

open Real Finset

namespace GwPaper.Ik

lemma icSqLoop_succ (a B tn td n j x C v acc : ℕ) :
    icSqLoop a B tn td (n + 1) j x C v acc =
      icSqLoop a B tn td n (j + 1) (x * (2 * a * (2 * j + 5)) / (B * ((j + 2) * (j + 4))) + 1)
        (C + x) (v * tn / (td * (j + 3)) + 1) (acc + v * C) := rfl

lemma icSqLoop_zero (a B tn td j x C v acc : ℕ) :
    icSqLoop a B tn td 0 j x C v acc = (acc, C, v) := rfl

theorem ic_sqLoop_sound {s a B tn td : ℕ} (hs : 0 < s) (hB : 0 < B) (htd : 0 < td) :
    ∀ n j x C v acc : ℕ,
      Real.exp (-(2 * ((a : ℝ) / B))) * icT (2 * ((a : ℝ) / B)) (j + 1) ≤ (x : ℝ) / s →
      Real.exp (-(2 * ((a : ℝ) / B))) * ∑ l ∈ range (j + 1), icT (2 * ((a : ℝ) / B)) l ≤ (C : ℝ) / s →
      ((tn : ℝ) / td) ^ (j + 2) / ((j + 2).factorial : ℝ) ≤ (v : ℝ) / s →
      icWsq (2 * ((a : ℝ) / B)) ((tn : ℝ) / td) j ≤ (acc : ℝ) / ((s : ℝ) * s) →
      icWsq (2 * ((a : ℝ) / B)) ((tn : ℝ) / td) (j + n) ≤
          ((icSqLoop a B tn td n j x C v acc).1 : ℝ) / ((s : ℝ) * s) ∧
        Real.exp (-(2 * ((a : ℝ) / B))) * ∑ l ∈ range (j + n + 1), icT (2 * ((a : ℝ) / B)) l ≤
          ((icSqLoop a B tn td n j x C v acc).2.1 : ℝ) / s ∧
        ((tn : ℝ) / td) ^ (j + n + 2) / ((j + n + 2).factorial : ℝ) ≤
          ((icSqLoop a B tn td n j x C v acc).2.2 : ℝ) / s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have htd' : (0 : ℝ) < td := by exact_mod_cast htd
  set lam : ℝ := 2 * ((a : ℝ) / B) with hlam
  set τ : ℝ := (tn : ℝ) / td with hτ
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  intro n
  induction n with
  | zero =>
    intro j x C v acc _ hC hv hacc
    rw [icSqLoop_zero]
    simpa using ⟨hacc, hC, hv⟩
  | succ n ih =>
    intro j x C v acc hx hC hv hacc
    rw [icSqLoop_succ, show j + (n + 1) = (j + 1) + n by ring]
    have hE0 : 0 < Real.exp (-lam) := Real.exp_pos _
    have hsum0 : 0 ≤ ∑ l ∈ range (j + 1), icT lam l :=
      Finset.sum_nonneg (fun l _ => ic_T_nonneg hlam0 l)
    have hC' : Real.exp (-lam) * ∑ l ∈ range (j + 1 + 1), icT lam l ≤ ((C + x : ℕ) : ℝ) / s := by
      rw [Finset.sum_range_succ, mul_add]; push_cast; rw [add_div]; linarith
    have hx' : Real.exp (-lam) * icT lam (j + 1 + 1) ≤
        ((x * (2 * a * (2 * j + 5)) / (B * ((j + 2) * (j + 4))) + 1 : ℕ) : ℝ) / s := by
      have hd : 0 < B * ((j + 2) * (j + 4)) := by positivity
      rw [ic_T_succ lam (j + 1)]
      have hxs : (0 : ℝ) ≤ (x : ℝ) / s := le_trans (mul_nonneg hE0.le (ic_T_nonneg hlam0 _)) hx
      have hden : (0 : ℝ) < (((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 3) := by positivity
      have hfac : 0 ≤ lam * (2 * ((j + 1 : ℕ) : ℝ) + 3) / ((((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 3)) := by
        positivity
      calc Real.exp (-lam) * (icT lam (j + 1) * (lam * (2 * ((j + 1 : ℕ) : ℝ) + 3)) /
              ((((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 3)))
          = (Real.exp (-lam) * icT lam (j + 1)) *
              (lam * (2 * ((j + 1 : ℕ) : ℝ) + 3) / ((((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 3))) := by
            ring
        _ ≤ (x : ℝ) / s *
              (lam * (2 * ((j + 1 : ℕ) : ℝ) + 3) / ((((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 3))) :=
            mul_le_mul_of_nonneg_right hx hfac
        _ = ((x * (2 * a * (2 * j + 5)) : ℕ) : ℝ) / ((B * ((j + 2) * (j + 4)) : ℕ) : ℝ) / s := by
            rw [hlam]; push_cast; field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_right (GwQ5.le_div_succ _ _ hd) hs'.le
    have hv' : τ ^ (j + 1 + 2) / ((j + 1 + 2).factorial : ℝ) ≤
        ((v * tn / (td * (j + 3)) + 1 : ℕ) : ℝ) / s := by
      have hd : 0 < td * (j + 3) := by positivity
      have hj : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by positivity
      have hjf : (0 : ℝ) < ((j + 2).factorial : ℝ) := by positivity
      have e : τ ^ (j + 1 + 2) / ((j + 1 + 2).factorial : ℝ) =
          τ ^ (j + 2) / ((j + 2).factorial : ℝ) * τ / ((j + 3 : ℕ) : ℝ) := by
        rw [show j + 1 + 2 = (j + 2) + 1 by ring, pow_succ, Nat.factorial_succ]
        push_cast
        field_simp
      rw [e]
      calc τ ^ (j + 2) / ((j + 2).factorial : ℝ) * τ / ((j + 3 : ℕ) : ℝ)
          ≤ (v : ℝ) / s * τ / ((j + 3 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ hj.le
            exact mul_le_mul_of_nonneg_right hv hτ0
        _ = ((v * tn : ℕ) : ℝ) / ((td * (j + 3) : ℕ) : ℝ) / s := by
            rw [hτ]; push_cast; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (GwQ5.le_div_succ _ _ hd) hs'.le
    have hacc' : icWsq lam τ (j + 1) ≤ ((acc + v * C : ℕ) : ℝ) / ((s : ℝ) * s) := by
      unfold icWsq at hacc ⊢
      rw [Finset.sum_range_succ]
      have hm : τ ^ (j + 2) / ((j + 2).factorial : ℝ) *
          (Real.exp (-lam) * ∑ l ∈ range (j + 1), icT lam l) ≤ ((v : ℝ) / s) * ((C : ℝ) / s) :=
        mul_le_mul hv hC (by positivity) (le_trans (by positivity) hv)
      have : ((v : ℝ) / s) * ((C : ℝ) / s) = ((v * C : ℕ) : ℝ) / ((s : ℝ) * s) := by
        push_cast; field_simp
      push_cast at this ⊢
      rw [add_div]
      linarith
    exact ih (j + 1) _ _ _ _ hx' hC' hv' hacc'

end GwPaper.Ik
