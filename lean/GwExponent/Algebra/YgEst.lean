-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDefs
import GwExponent.Algebra.YfMain

/-!
# Yg package: bookkeeping for the sampled estimates (monotonicity, uniform constants, transfer, odd orders)

Statements:
* `yg_disc_mono`: `ygDiscEst k ε L C a` with `0 ≤ C ≤ C'`, `a ≤ a'` gives `ygDiscEst k ε L C' a'` (`1 + log T ≥ 1`).
* `yg_disc_unif`: finitely many patterns: constants for each pattern satisfying `P` give one constant for all of them.
* `yg_transfer_est`: `ygContEst k ε L C a` ⇒ `ygDiscEst k ε L C' a` (`yf_transfer` with `C' = Cf (C + 1)`).
* `yg_net_odd`: for odd `k` the net sign is never `0`.
Source:, plan item 3. Difficulty: easy.

Proof plan.
* `yg_disc_mono`: `intro n t T B hreg A; refine (h n t T B hreg A).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)`.
  From `hreg.2.1 : 2 ≤ T`: `0 ≤ Real.log T` (`Real.log_nonneg`), so `x := 1 + log T ≥ 1`, `x ^ a ≤ x ^ a'`
  (`pow_le_pow_right₀`); `B ^ 6 ≥ 0` (`even_two_mul`/`positivity`); `mul_le_mul` twice with `hC0`.
* `yg_disc_unif`: `classical`; `choose` is not directly applicable (only under `P ε`), so put
  `Cε := if h : P ε then Classical.choose (h' ε h) else 0` and `C := ∑ ε, Cε` (nonnegative terms,
  `Finset.sum_nonneg`); `Cε ≤ C` by `Finset.single_le_sum`; conclude with `yg_disc_mono` (`a' = a`).
* `yg_transfer_est`: `obtain ⟨Cf, hCf, hf⟩ := yf_transfer k hk1 hk5 ε L hL a`; `refine ⟨Cf * (C + 1), by positivity, ?_⟩`;
  `intro n t T B hreg A; refine (hf C hC h n t T B hreg A).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)`
  (`h : ygContEst …` is definitionally the hypothesis of `yf_transfer`); with `x = (1 + log T) ^ a ≥ 1`:
  `Cf (C x + 1) B⁶ ≤ Cf (C + 1) x B⁶` since `C x + 1 ≤ (C + 1) x` (`nlinarith`).
* `yg_net_odd`: `yeNet ε = 2 · #{i | ε i} - k` (`Finset.sum_ite`, `Finset.filter_card_add_filter_neg_card_eq_card`,
  `Finset.card_univ`, `Fintype.card_fin`, `push_cast; ring`); if it were `0` then `k = 2 · #…` is even
  (`Nat.not_even_iff_odd`, `omega` after `Int.ofNat` casts).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Monotonicity of the sampled estimate in the constant and in the log power. -/
theorem yg_disc_mono {k : ℕ} {ε : Fin k → Bool} {L C C' : ℝ} {a a' : ℕ} (h : ygDiscEst k ε L C a)
    (hC0 : 0 ≤ C) (hC : C ≤ C') (ha : a ≤ a') : ygDiscEst k ε L C' a' := by
  intro n t T B hreg A
  refine (h n t T B hreg A).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hT : (1 : ℝ) ≤ T := by linarith [hreg.2.1]
  have hx : (1 : ℝ) ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT]
  have hx0 : (0 : ℝ) ≤ 1 + Real.log T := by linarith
  have hpow : (1 + Real.log T) ^ a ≤ (1 + Real.log T) ^ a' := pow_le_pow_right₀ hx ha
  have hB : (0 : ℝ) ≤ B ^ 6 := by positivity
  have hC'0 : (0 : ℝ) ≤ C' := hC0.trans hC
  exact mul_le_mul (mul_le_mul hC hpow (pow_nonneg hx0 a) hC'0) le_rfl hB
    (mul_nonneg hC'0 (pow_nonneg hx0 a'))

/-- One constant for all patterns of a given order satisfying `P` (finitely many). -/
theorem yg_disc_unif {k : ℕ} {L : ℝ} {a : ℕ} (P : (Fin k → Bool) → Prop)
    (h : ∀ ε, P ε → ∃ C : ℝ, 0 ≤ C ∧ ygDiscEst k ε L C a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, P ε → ygDiscEst k ε L C a := by
  classical
  -- a witness for every pattern (the value `0` when `P ε` fails; it is never used then)
  have hex : ∀ ε : Fin k → Bool, ∃ C : ℝ, 0 ≤ C ∧ (P ε → ygDiscEst k ε L C a) := by
    intro ε
    by_cases hp : P ε
    · obtain ⟨C, hC0, hC⟩ := h ε hp
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun hp' => absurd hp' hp⟩
  choose Cε hCε0 hCε using hex
  refine ⟨∑ ε, Cε ε, Finset.sum_nonneg (fun ε _ => hCε0 ε), fun ε hp => ?_⟩
  exact yg_disc_mono (hCε ε hp) (hCε0 ε)
    (Finset.single_le_sum (f := Cε) (fun ε' _ => hCε0 ε') (Finset.mem_univ ε)) le_rfl

/-- The transfer `yf_transfer` in the notation of this part. -/
theorem yg_transfer_est (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (ε : Fin k → Bool) (L : ℝ) (hL : 1 ≤ L) (a : ℕ)
    (C : ℝ) (hC : 0 ≤ C) (h : ygContEst k ε L C a) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ygDiscEst k ε L C' a := by
  obtain ⟨Cf, hCf, hf⟩ := yf_transfer k hk1 hk5 ε L hL a
  refine ⟨Cf * (C + 1), mul_nonneg hCf (by linarith), ?_⟩
  intro n t T B hreg A
  refine (hf C hC h n t T B hreg A).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hT : (1 : ℝ) ≤ T := by linarith [hreg.2.1]
  have hx : (1 : ℝ) ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT]
  have hy : (1 : ℝ) ≤ (1 + Real.log T) ^ a := one_le_pow₀ hx
  have hB : (0 : ℝ) ≤ B ^ 6 := by positivity
  have hsub : (0 : ℝ) ≤ Cf * ((1 + Real.log T) ^ a - 1) := mul_nonneg hCf (by linarith)
  have key : Cf * (C * (1 + Real.log T) ^ a + 1) ≤ Cf * (C + 1) * (1 + Real.log T) ^ a := by
    nlinarith [hsub]
  exact mul_le_mul_of_nonneg_right key hB

/-- For an odd order the net sign of a pattern is nonzero. -/
theorem yg_net_odd {k : ℕ} (hk : Odd k) (ε : Fin k → Bool) : yeNet ε ≠ 0 := by
  intro h0
  -- each term `if εᵢ then 1 else -1` equals `2 * (if εᵢ then 1 else 0) - 1`
  have hterm : ∀ i, (if ε i then (1 : ℤ) else -1) = 2 * (if ε i then (1 : ℤ) else 0) - 1 := by
    intro i
    cases ε i <;> simp
  have hsum : yeNet ε = 2 * (∑ i, if ε i then (1 : ℤ) else 0) - (k : ℤ) := by
    unfold yeNet
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum] at h0
  obtain ⟨m, hm⟩ := hk
  generalize (∑ i, if ε i then (1 : ℤ) else 0) = s at h0
  subst hm
  push_cast at h0
  omega

end GwExponent.Algebra
