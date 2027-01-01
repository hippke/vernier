-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: the scalar Bernstein inequality for exp

Sub-part Tg (group Ct), package `TgExpBern`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S6 (one-sided Bernstein inequality); standard proof (Boucheron-Lugosi-Massart, Thm 2.10).

## Statement
`e^y ≤ 1 + y + y²/(2(1 - c/3))` for `y ≤ c`, `0 ≤ c < 3`.

## Proof plan
Case `y ≤ 0`: `e^y ≤ 1 + y + y²/2` (`Real.exp_le_..`: prove `f(y) = 1 + y + y²/2 - e^y ≥ 0` on `(-∞, 0]` by
`f(0) = 0`, `f' = 1 + y - e^y ≤ 0` (`Real.add_one_le_exp`), monotonicity `antitoneOn_of_deriv_nonpos`), and
`y²/2 ≤ y²/(2(1-c/3))` (`div_le_div_of_nonneg_left`, `1 - c/3 ≤ 1`).
Case `0 ≤ y ≤ c`: `Real.exp_eq_tsum`-route: `e^y = Σ y^k/k!`, `y^k/k! ≤ (y²/2)(y/3)^{k-2}` for `k ≥ 2`
(`k! ≥ 2·3^{k-2}`: `Nat.factorial` induction), geometric sum `Σ (y/3)^j = 1/(1 - y/3)` (`tsum_geometric_of_lt_one`),
`1/(1 - y/3) ≤ 1/(1 - c/3)`; `Real.exp_bound`-free. Alternative: `Real.exp_bound'`/`Real.sum_le_exp_of_nonneg`-type
comparison of partial sums with `HasSum`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_exp_bern (y c : ℝ) (hy : y ≤ c) (hc0 : 0 ≤ c) (hc3 : c < 3) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - c / 3)) := by
  have hden : 0 < 1 - c / 3 := by linarith
  have hden1 : 1 - c / 3 ≤ 1 := by linarith
  have hq : y ^ 2 / 2 ≤ y ^ 2 / (2 * (1 - c / 3)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
    nlinarith
  rcases le_or_gt y 0 with hy0 | hy0
  · have h : Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
      have hanti : AntitoneOn (fun x : ℝ => 1 + x + x ^ 2 / 2 - Real.exp x) (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact (by fun_prop : Continuous (fun x : ℝ => 1 + x + x ^ 2 / 2 - Real.exp x)).continuousOn
        · exact (by fun_prop : Differentiable ℝ (fun x : ℝ => 1 + x + x ^ 2 / 2 - Real.exp x)).differentiableOn
        · intro x _
          have hd : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2 - Real.exp x)
              (1 + x - Real.exp x) x := by
            have h1 := (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).add
              ((hasDerivAt_pow 2 x).div_const 2)).sub (Real.hasDerivAt_exp x)
            convert h1 using 1
            · ext z; simp
            · simp
          rw [hd.deriv]
          have := Real.add_one_le_exp x
          linarith
      have := hanti hy0 (Set.mem_Iic.mpr le_rfl) hy0
      simp at this
      linarith
    linarith
  · have hy3 : y < 3 := lt_of_le_of_lt hy hc3
    have hf : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
      have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y
      rwa [← Real.exp_eq_exp_ℝ] at this
    have hf2 := (hasSum_nat_add_iff' 2).mpr hf
    have hr : |y / 3| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hg : HasSum (fun n : ℕ => y ^ 2 / 2 * (y / 3) ^ n) (y ^ 2 / 2 * (1 - y / 3)⁻¹) :=
      (hasSum_geometric_of_abs_lt_one hr).mul_left _
    have hfac : ∀ n : ℕ, 2 * 3 ^ n ≤ (n + 2).factorial := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ (k + 2), pow_succ]
        nlinarith
    have hle : ∀ n : ℕ, y ^ (n + 2) / ((n + 2).factorial : ℝ) ≤ y ^ 2 / 2 * (y / 3) ^ n := by
      intro n
      have hfn : (2 : ℝ) * 3 ^ n ≤ ((n + 2).factorial : ℝ) := by exact_mod_cast hfac n
      have hpos : (0 : ℝ) < 2 * 3 ^ n := by positivity
      rw [div_le_iff₀ (lt_of_lt_of_le hpos hfn)]
      have : y ^ 2 / 2 * (y / 3) ^ n * (2 * 3 ^ n) = y ^ (n + 2) := by
        rw [div_pow, pow_add]; field_simp
      calc y ^ (n + 2) = y ^ 2 / 2 * (y / 3) ^ n * (2 * 3 ^ n) := this.symm
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left hfn
          positivity
    have hcmp := hasSum_le hle (by simpa using hf2) hg
    simp [Finset.sum_range_succ] at hcmp
    have hy3' : 0 < 1 - y / 3 := by linarith
    have h2 : y ^ 2 / 2 * (1 - y / 3)⁻¹ ≤ y ^ 2 / (2 * (1 - c / 3)) := by
      rw [← div_eq_mul_inv, div_div]
      apply div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
      nlinarith
    linarith

end GwPaper.Ct
