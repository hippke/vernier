-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgDefs
import GwPaper.IgExpLeaf

/-!
# Sub-part Ig, package IgKeep: `(1 - s)^(N-1) ≤ 0.99001` at `t = tThr`, `N = 41177·10^18`

`s = chiSf 1 tThr = e^{-τ}(1 + τ) ≥ s_lo := (Lfix/2^128)·(617963/10000)` (`GwQ5.exp_tau`), hence
`(1-s)^(N-1) ≤ e^{-(N-1)s} ≤ e^{-(N-1)s_lo} ≤ 0.99001` (`ig_exp_leaf`). Exact value `0.99000139766`.

## Proof plan (both proofs below were checked in a scratch file)
* `ig_chiSf_lo`: `rw [GwQ1.chiSf_one, GwQ5.tThr_half]`; `have h := GwQ5.exp_tau`; `rw [GwQ5.tThr_half] at h`;
  `unfold GwQ5.Lfix at h`; then `1 + (60 + 7963/10000) = 617963/10000` (`norm_num`) and
  `mul_le_mul_of_nonneg_right h (by norm_num)`.
* `ig_keep_le`: `unfold igKeep igRUp`. Let `s := chiSf 1 tThr`, `n := Ncells - 1`.
  1. `h1 : 1 - s ≤ exp (-s)` from `Real.add_one_le_exp (-s)` (`linarith`); `h0 : 0 ≤ 1 - s` from
     `GwQ1.chiSf_le_one 1 GwQ1.tThr_nonneg`.
  2. `(1 - s)^n ≤ exp (-s)^n := pow_le_pow_left₀ h0 h1 n`; `exp (-s)^n = exp (n * (-s))` by
     `(Real.exp_natCast_mul _ _).symm` (`Real.exp_nat_mul` is deprecated).
  3. `hn : ((GwQ1.Ncells - 1 : ℕ) : ℝ) = 41177 * 10 ^ 18 - 1 := by norm_num [GwQ1.Ncells]`.
  4. `exp (n * (-s)) ≤ exp (-((41177 * 10 ^ 18 - 1) * s_lo))`: `apply Real.exp_le_exp.2; rw [hn]; nlinarith` (with
     `hlo := ig_chiSf_lo` in context).
  5. `ig_exp_leaf`. Write steps 2-5 as one `calc` starting from `(1 - s) ^ (GwQ1.Ncells - 1)` (with `set s := …`).
* `ig_chiSf_lo` checked proof: `rw [GwQ1.chiSf_one]; have h := GwQ5.exp_tau; unfold GwQ5.Lfix at h;
  rw [GwQ5.tThr_half] at h ⊢; rw [show (1 : ℝ) + (60 + 7963 / 10000) = 617963 / 10000 by norm_num];
  exact mul_le_mul_of_nonneg_right h (by norm_num)`.
-/

open Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ig_chiSf_lo : (1343822268468 / 2 ^ 128 * (617963 / 10000) : ℝ) ≤ GwQ1.chiSf 1 GwQ1.tThr := by
  rw [GwQ1.chiSf_one, GwQ5.tThr_half]
  have h := GwQ5.exp_tau
  rw [GwQ5.tThr_half] at h
  have hL : ((GwQ5.Lfix : ℕ) : ℝ) = 1343822268468 := by norm_num [GwQ5.Lfix]
  rw [hL] at h
  have hc : (1 : ℝ) + (60 + 7963 / 10000) = 617963 / 10000 := by norm_num
  rw [hc]
  exact mul_le_mul_of_nonneg_right h (by norm_num)

/-- **`(1 - e^{-t/2}(1+t/2))^(N-1) ≤ 0.99001`** at `t = tThr`, `N = 4.1177·10^22`. -/
theorem ig_keep_le : igKeep GwQ1.Ncells GwQ1.tThr ≤ igRUp := by
  unfold igKeep igRUp
  have hlo := ig_chiSf_lo
  have h0 : 0 ≤ 1 - GwQ1.chiSf 1 GwQ1.tThr := by
    linarith [GwQ1.chiSf_le_one 1 GwQ1.tThr_nonneg]
  have h1 : 1 - GwQ1.chiSf 1 GwQ1.tThr ≤ Real.exp (-GwQ1.chiSf 1 GwQ1.tThr) := by
    linarith [Real.add_one_le_exp (-GwQ1.chiSf 1 GwQ1.tThr)]
  have hn : ((GwQ1.Ncells - 1 : ℕ) : ℝ) = 41177 * 10 ^ 18 - 1 := by
    norm_num [GwQ1.Ncells]
  have hm := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 41177 * 10 ^ 18 - 1)
  calc (1 - GwQ1.chiSf 1 GwQ1.tThr) ^ (GwQ1.Ncells - 1)
      ≤ (Real.exp (-GwQ1.chiSf 1 GwQ1.tThr)) ^ (GwQ1.Ncells - 1) := pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (((GwQ1.Ncells - 1 : ℕ) : ℝ) * (-GwQ1.chiSf 1 GwQ1.tThr)) :=
        (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-((41177 * 10 ^ 18 - 1 : ℝ) * (1343822268468 / 2 ^ 128 * (617963 / 10000)))) := by
        apply Real.exp_le_exp.2
        rw [hn]
        linarith
    _ ≤ 99001 / 100000 := ig_exp_leaf

end GwPaper.Ik
