-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinDefs

/-!
# Size form of Thm 3.2 (k = 2) with a separate size constant per factor (package `WinSumSize`)

Difficulty: easy.

Statement: if `c ≤ K N ∑_r γa_r γb_r` (`K, N ≥ 0`, all `γ ≥ 0`, `s ≥ 0`) and every factor satisfies
`γa_r ≤ ba_r √(sa_r + 1)`, `γb_r ≤ bb_r √(sb_r + 1)` with its own constant, then
  `2 c ≤ K N ∑_r (ba_r² (sa_r + 1) + bb_r² (sb_r + 1))`.
(`sumprod_size`, ProdSize, is the case of one common constant `b`.) Needed because window factors on intervals of
different lengths have different constants `advB(N_A)`.

Proof plan.
1. Termwise: `x = ba_r √(sa_r+1) ≥ γa_r ≥ 0`, `y = bb_r √(sb_r+1) ≥ γb_r ≥ 0`, so `γa γb ≤ x y`
   (`mul_le_mul` with `hγb`, `hγa.trans hba`), and `2 x y ≤ x² + y²` (`two_mul_le_add_sq`);
   `x² = ba² (sa+1)` (`mul_pow`, `Real.sq_sqrt`, `sa + 1 ≥ 0`), same for `y`.
2. Sum (`Finset.mul_sum`, `Finset.sum_le_sum`) and multiply by `K N ≥ 0` (`mul_le_mul_of_nonneg_left`); `linarith`.
-/

open Finset

namespace GwExponent.Algebra

theorem sumprod_size_var {R : ℕ} (γa γb ba bb sa sb : Fin R → ℝ) (hγa : ∀ r, 0 ≤ γa r) (hγb : ∀ r, 0 ≤ γb r)
    (hsa : ∀ r, 0 ≤ sa r) (hsb : ∀ r, 0 ≤ sb r) {c K N : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hba : ∀ r, γa r ≤ ba r * Real.sqrt (sa r + 1)) (hbb : ∀ r, γb r ≤ bb r * Real.sqrt (sb r + 1))
    (hc : c ≤ K * N * ∑ r, γa r * γb r) :
    2 * c ≤ K * N * ∑ r, (ba r ^ 2 * (sa r + 1) + bb r ^ 2 * (sb r + 1)) := by
  -- Termwise bound: 2 γa γb ≤ ba² (sa+1) + bb² (sb+1).
  have hterm : ∀ r, 2 * (γa r * γb r) ≤ ba r ^ 2 * (sa r + 1) + bb r ^ 2 * (sb r + 1) := by
    intro r
    have hx0 : 0 ≤ ba r * Real.sqrt (sa r + 1) := (hγa r).trans (hba r)
    have hy0 : 0 ≤ bb r * Real.sqrt (sb r + 1) := (hγb r).trans (hbb r)
    have h1 : γa r * γb r ≤ (ba r * Real.sqrt (sa r + 1)) * (bb r * Real.sqrt (sb r + 1)) :=
      mul_le_mul (hba r) (hbb r) (hγb r) hx0
    have hx2 : (ba r * Real.sqrt (sa r + 1)) ^ 2 = ba r ^ 2 * (sa r + 1) := by
      rw [mul_pow, Real.sq_sqrt (by linarith [hsa r])]
    have hy2 : (bb r * Real.sqrt (sb r + 1)) ^ 2 = bb r ^ 2 * (sb r + 1) := by
      rw [mul_pow, Real.sq_sqrt (by linarith [hsb r])]
    have h2 := two_mul_le_add_sq (ba r * Real.sqrt (sa r + 1)) (bb r * Real.sqrt (sb r + 1))
    linarith [h1, h2, hx2, hy2]
  -- Sum the termwise bound over r.
  have hsum : 2 * ∑ r, γa r * γb r ≤ ∑ r, (ba r ^ 2 * (sa r + 1) + bb r ^ 2 * (sb r + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => hterm r)
  have hKN : 0 ≤ K * N := mul_nonneg hK hN
  calc 2 * c ≤ 2 * (K * N * ∑ r, γa r * γb r) := by linarith
    _ = K * N * (2 * ∑ r, γa r * γb r) := by ring
    _ ≤ K * N * ∑ r, (ba r ^ 2 * (sa r + 1) + bb r ^ 2 * (sb r + 1)) :=
      mul_le_mul_of_nonneg_left hsum hKN

end GwExponent.Algebra
