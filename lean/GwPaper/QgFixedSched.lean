-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgTrace
import GwPaper.QgLemma2
import GwPaper.QgNumerics

/-!
# The fixed schedule of the quantum-search notes, sect. 2 (package `QgFixedSched`)

Statements. With `P` padded labels, `1 ≤ t ≤ P/2` marked, every stage drawing `j < fixedM P = max 1 ⌈√P⌉`:
* each stage succeeds with probability `≥ 1/2 - 1/(4√2) > 0.32`;
* `R` stages all fail with probability `≤ 0.68^R`;
* every trace of `R` stages costs at most `R · fixedM P 0` oracle evaluations (worst case).

Source: the quantum-search notes, sect. 2, step 3 ("Repeat up to 26 times ... failure probability below .68^26").

Proof plan.
1. `fixedM P s ≥ √P` (`Nat.le_ceil`, `le_max_right`), `fixed_avg`, `fixed_trial_const`.
2. `probNotFound_eq`, each factor `1 - stageP ≤ 0.68` and `≥ 0` (`stageP ≤ 1` since `sin² ≤ 1`),
   `Finset.prod_le_pow_card`-style (`Finset.prod_le_prod` with `Finset.prod_const`, `Finset.card_range`).
3. `traceCost_le` and `fixedM` constant in `s` (`Finset.sum_const`, `Finset.card_range`, `smul_eq_mul`).
-/

namespace GwPaper.Qg

private theorem qgfs_fixedM_pos (P s : ℕ) : 0 < fixedM P s := by
  have : 1 ≤ fixedM P s := le_max_left _ _
  omega

private theorem qgfs_stageP_le_one (M : ℕ → ℕ) (p : ℕ → ℝ) (hM : ∀ s, 0 < M s) (hp : ∀ j, p j ≤ 1) (s : ℕ) :
    stageP M p s ≤ 1 := by
  unfold stageP
  have hMs : (0:ℝ) < M s := by exact_mod_cast hM s
  have hsum : ∑ j ∈ Finset.range (M s), p j ≤ ∑ j ∈ Finset.range (M s), (1:ℝ) :=
    Finset.sum_le_sum (fun j _ => hp j)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  calc (M s : ℝ)⁻¹ * ∑ j ∈ Finset.range (M s), p j ≤ (M s : ℝ)⁻¹ * (M s : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMs.le)
    _ = 1 := inv_mul_cancel₀ hMs.ne'

theorem fixed_stage (t P : ℕ) (ht : 1 ≤ t) (htP : 2 * t ≤ P) (s : ℕ) :
    (0.32 : ℝ) ≤ stageP (fixedM P) (fun j => Real.sin ((2 * j + 1) * groverAngle t P) ^ 2) s := by
  have hM : Real.sqrt (P:ℝ) ≤ (fixedM P s : ℝ) := by
    unfold fixedM
    have h1 : Real.sqrt (P:ℝ) ≤ (⌈Real.sqrt P⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.sqrt P⌉₊ : ℝ) ≤ ((max 1 ⌈Real.sqrt P⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    linarith
  have h := fixed_avg t P (fixedM P s) ht htP hM
  have hc := fixed_trial_const
  simp only [stageP]
  linarith

theorem fixed_notFound (t P : ℕ) (ht : 1 ≤ t) (htP : 2 * t ≤ P) (R : ℕ) :
    probNotFound (fixedM P) (fun j => Real.sin ((2 * j + 1) * groverAngle t P) ^ 2) R ≤ (0.68 : ℝ) ^ R := by
  rw [probNotFound_eq (fixedM P) _ (fun s => qgfs_fixedM_pos P s) R]
  calc ∏ s ∈ Finset.range R, (1 - stageP (fixedM P) (fun j => Real.sin ((2 * j + 1) * groverAngle t P) ^ 2) s)
      ≤ ∏ _s ∈ Finset.range R, (0.68 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun s _ => ?_) (fun s _ => ?_)
        · have := qgfs_stageP_le_one (fixedM P) (fun j : ℕ => Real.sin ((2 * j + 1) * groverAngle t P) ^ 2)
            (fun s => qgfs_fixedM_pos P s) (fun j => Real.sin_sq_le_one _) s
          linarith
        · have := fixed_stage t P ht htP s
          linarith
    _ = (0.68 : ℝ) ^ R := by rw [Finset.prod_const, Finset.card_range]

theorem fixed_cost_le (P R : ℕ) (ω : Trace (fixedM P) R) : traceCost (fixedM P) ω ≤ R * fixedM P 0 := by
  have h := traceCost_le (fixedM P) ω
  have hsum : ∑ s ∈ Finset.range R, fixedM P s = R * fixedM P 0 := by
    simp [fixedM, Finset.sum_const, Finset.card_range]
  rw [hsum] at h
  exact h

end GwPaper.Qg
