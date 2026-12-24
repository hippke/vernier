-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgExp7L

/-!
# The `Õ(D^7)` gate count at fixed sample rate (package `QgExp7D`)

Statements.
* For all constants `a, c > 0` there is `K` such that for every depth `D ≥ 1`, span `1 ≤ L ≤ a D² log(2 + D)`, word
  width `1 ≤ p ≤ c log(2+D)` and polynomial degree `d ≤ c log(2+D)`:
  `fixedRateGates L p d ≤ K · D^7 · log(2 + D)^7`.
* The operating rule of the quantum-search notes, sect. 3, `L = 86400 ⌈365 (D/135)²⌉`, satisfies `L ≤ a D² log(2+D)` with
  `a = 86400 (365/135² + 1)`.

Source: paper Appendix C ("needs Õ(D^7) logical gates at fixed sample rate"); the quantum-search notes, sect. 2-3
(`L ∝ D²` up to logarithms is the statistical requirement; it is a hypothesis of this count, see the report).

Proof plan.
1. `fixedRateGates_le`, then `L³ √L ≤ (a D² ℓ)^{7/2}` with `ℓ = log(2+D) ≥ log 3 > 1` (`Real.log_lt_log`,
   `Real.add_pow_le_pow_mul_pow_of_sq_le_sq`-free: `L^3 √L = √(L^7)`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`),
   giving `a^{7/2} D^7 ℓ^{7/2}`; `ℓ^{7/2} ≤ ℓ^4` since `ℓ ≥ 1`.
2. `p² ≤ c² ℓ²`; `d + log₂ L + 1 ≤ c ℓ + (log a + 2 log D + log ℓ)/log 2 + 1 ≤ K' ℓ` (`Real.log_le_sub_one_of_pos`,
   `log D ≤ ℓ`, `log ℓ ≤ ℓ`, `Real.logb` = `log / log 2`).
3. Collect: `K = 10¹² c² K' a^{7/2}`-type explicit expression (`max` with 1 to keep it positive); `ℓ^{2+1+4} = ℓ^7`.
4. README rule: `⌈x⌉₊ ≤ x + 1` (`Nat.ceil_lt_add_one`), `365 (D/135)² + 1 ≤ (365/135² + 1) D²` for `D ≥ 1`,
   and `1 ≤ log(2+D)` (`Real.add_one_le_exp`, `exp 1 < 3`: `Real.exp_one_lt_d9`).
-/

namespace GwPaper.Qg

private lemma qgexp7d_log_ge_one (D : ℝ) (hD : 1 ≤ D) : 1 ≤ Real.log (2 + D) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem fixedRate_D7 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ D : ℝ, 1 ≤ D → ∀ L p d : ℕ, 1 ≤ L → 1 ≤ p →
      (L : ℝ) ≤ a * D ^ 2 * Real.log (2 + D) → (p : ℝ) ≤ c * Real.log (2 + D) →
      (d : ℝ) ≤ c * Real.log (2 + D) →
      (fixedRateGates L p d : ℝ) ≤ K * D ^ 7 * Real.log (2 + D) ^ 7 := by
  refine ⟨1e12 * c ^ 2 * (c + 2 * a + 7) * a ^ 3 * Real.sqrt a, by positivity, ?_⟩
  intro D hD L p d hL hp hLD hpl hdl
  set ℓ := Real.log (2 + D) with hℓdef
  have hℓ1 : 1 ≤ ℓ := qgexp7d_log_ge_one D hD
  have hD0 : 0 < D := by linarith
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hpr : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 := fixedRateGates_le L p d hL hp
  -- p^2
  have hp2 : (p : ℝ) ^ 2 ≤ c ^ 2 * ℓ ^ 2 := by
    have := pow_le_pow_left₀ hpr hpl 2
    nlinarith
  -- log bound
  have hlogD : Real.log D ≤ ℓ := by
    rw [hℓdef]; exact Real.log_le_log hD0 (by linarith)
  have hlogℓ : Real.log ℓ ≤ ℓ := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < ℓ); linarith
  have hloga : Real.log a ≤ a := by
    have := Real.log_le_sub_one_of_pos ha; linarith
  have hMpos : 0 < a * D ^ 2 * ℓ := by positivity
  have hlogL : Real.log L ≤ a + 3 * ℓ := by
    calc Real.log L ≤ Real.log (a * D ^ 2 * ℓ) := Real.log_le_log hL0 hLD
      _ = Real.log a + 2 * Real.log D + Real.log ℓ := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_mul ha.ne' (by positivity),
            Real.log_pow]
          push_cast; ring
      _ ≤ a + 3 * ℓ := by linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogbL : Real.logb 2 L ≤ 2 * (a + 3 * ℓ) := by
    rw [Real.logb]
    have hL1 : 0 ≤ Real.log L := Real.log_nonneg hLr
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hL1 (le_of_lt (sub_pos.2 hlog2)), hlogL]
  have hsum : (d : ℝ) + Real.logb 2 L + 1 ≤ (c + 2 * a + 7) * ℓ := by
    nlinarith [mul_le_mul_of_nonneg_left hℓ1 ha.le]
  have hsum0 : 0 ≤ (d : ℝ) + Real.logb 2 L + 1 := by
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hLr
    linarith
  -- L^3 sqrt L
  have hM : (L : ℝ) ^ 3 * Real.sqrt L ≤ (a * D ^ 2 * ℓ) ^ 3 * Real.sqrt (a * D ^ 2 * ℓ) := by
    apply mul_le_mul (pow_le_pow_left₀ hL0.le hLD 3) (Real.sqrt_le_sqrt hLD) (Real.sqrt_nonneg _)
    positivity
  have hsq : Real.sqrt (a * D ^ 2 * ℓ) ≤ Real.sqrt a * D * ℓ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul ha.le, Real.sqrt_sq hD0.le]
    have : Real.sqrt ℓ ≤ ℓ := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hM2 : (L : ℝ) ^ 3 * Real.sqrt L ≤ (a * D ^ 2 * ℓ) ^ 3 * (Real.sqrt a * D * ℓ) :=
    hM.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hfin : (fixedRateGates L p d : ℝ) ≤
      1e12 * (c ^ 2 * ℓ ^ 2) * ((c + 2 * a + 7) * ℓ) * ((a * D ^ 2 * ℓ) ^ 3 * (Real.sqrt a * D * ℓ)) := by
    refine h1.trans ?_
    have e : (1e12 : ℝ) * p ^ 2 * (d + Real.logb 2 L + 1) * L ^ 3 * Real.sqrt L
        = 1e12 * (p ^ 2 * (d + Real.logb 2 L + 1)) * (L ^ 3 * Real.sqrt L) := by ring
    rw [e]
    have e2 : (1e12 : ℝ) * (c ^ 2 * ℓ ^ 2) * ((c + 2 * a + 7) * ℓ) * ((a * D ^ 2 * ℓ) ^ 3 * (Real.sqrt a * D * ℓ))
        = 1e12 * ((c ^ 2 * ℓ ^ 2) * ((c + 2 * a + 7) * ℓ)) * ((a * D ^ 2 * ℓ) ^ 3 * (Real.sqrt a * D * ℓ)) := by ring
    rw [e2]
    gcongr
  refine hfin.trans (le_of_eq ?_)
  have : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  ring

theorem readme_rule_le (D : ℝ) (hD : 1 ≤ D) :
    ((86400 * ⌈365 * (D / 135) ^ 2⌉₊ : ℕ) : ℝ) ≤ 86400 * (365 / 135 ^ 2 + 1) * D ^ 2 * Real.log (2 + D) := by
  have hℓ1 := qgexp7d_log_ge_one D hD
  have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 365 * (D / 135) ^ 2)
  push_cast
  have hD2 : (1 : ℝ) ≤ D ^ 2 := by nlinarith
  have h2 : (86400 : ℝ) * (⌈365 * (D / 135) ^ 2⌉₊ : ℝ) ≤ 86400 * (365 / 135 ^ 2 + 1) * D ^ 2 := by
    nlinarith
  have h3 : (0 : ℝ) ≤ 86400 * (365 / 135 ^ 2 + 1) * D ^ 2 := by positivity
  nlinarith

end GwPaper.Qg
