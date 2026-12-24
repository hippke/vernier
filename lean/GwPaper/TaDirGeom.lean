-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# Ta package `TaDirGeom`: the Dirichlet kernel as a normalised geometric sum

* `ta_dirN_sq`: `dirN n y ² = |(1/n) Σ_{k<n} e^{2πi y k/n}|²` for `n ≥ 1` and every real `y` (also at the zeros of
  `sin(πy/n)`, where `y/n ∈ ℤ`, the sum is `n` and both sides are `1`; there `dirN` is `1` while the true kernel is
  `±1`, the squares agree).

## Proof plan
Let `θ = 2π y / n`, `q = e^{iθ}` (`Complex.exp (θ * I)`), so `e^{2πi y k/n} = q^k` (`← Complex.exp_natCast_mul`,
`push_cast`, `ring_nf`).
* Case `sin(πy/n) = 0`: `πy/n = m π` (`Real.sin_eq_zero_iff`), so `θ = 2π m` and `q = 1`
  (`Complex.exp_eq_one_iff` / `Complex.exp_int_mul_two_pi_mul_I`); the sum is `n`, `normSq (1/n · n) = 1`; and
  `dirN n y = 1` (`if_pos`).
* Case `sin(πy/n) ≠ 0`: then `q ≠ 1` (if `q = 1` then `θ = 2π m`, `πy/n = mπ`, `sin = 0`). Geometric sum
  `Σ_{k<n} q^k = (q^n - 1)/(q - 1)` (`geom_sum_eq`). `normSq (e^{iα} - 1) = 2 - 2 cos α = 4 sin²(α/2)`
  (`Complex.normSq_apply`, `Complex.exp_ofReal_mul_I_re/im`, `Real.cos_sq_half`/`Real.cos_eq_one_sub_two_sin_sq`...;
  simplest: `normSq (e^{iα} - 1) = (cos α - 1)² + sin² α = 2 - 2cos α` and `cos α = 1 - 2 sin²(α/2)`
  (`Real.cos_sq_half`, `Real.cos_two_mul`, `Real.sin_sq`)). With `α = nθ = 2πy` and `α = θ`:
  `normSq(Σ q^k) = sin²(πy)/sin²(πy/n)` (`Complex.normSq_div`), and `normSq (1/n) = 1/n²`
  (`Complex.normSq_mul`, `Complex.normSq_ofReal`/`map_div₀`). Compare with `dirN n y ^ 2 = sin²(πy)/(n² sin²(πy/n))`
  (`if_neg`, `div_pow`, `mul_pow`); `field_simp; ring`.
-/

open Real Finset

namespace GwPaper.Ct

private lemma tadg_nsq (β : ℝ) :
    Complex.normSq (Complex.exp ((β : ℂ) * Complex.I) - 1) = 4 * Real.sin (β / 2) ^ 2 := by
  rw [Complex.normSq_apply]
  have h1 : (Complex.exp ((β : ℂ) * Complex.I) - 1).re = Real.cos β - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have h2 : (Complex.exp ((β : ℂ) * Complex.I) - 1).im = Real.sin β := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [h1, h2]
  have hc : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring]
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (β / 2)]
  have := Real.sin_sq_add_cos_sq β
  rw [hc] at this ⊢
  nlinarith [this]

theorem ta_dirN_sq (n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    dirN n y ^ 2 = Complex.normSq ((1 / (n : ℂ)) *
      ∑ k ∈ range n, Complex.exp (2 * (π : ℂ) * Complex.I * (y : ℂ) * (k : ℂ) / (n : ℂ))) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set α : ℝ := π * y / n with hα
  set q : ℂ := Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) with hq
  have hterm : ∀ k : ℕ, Complex.exp (2 * (π : ℂ) * Complex.I * (y : ℂ) * (k : ℂ) / (n : ℂ)) = q ^ k := by
    intro k
    rw [hq, ← Complex.exp_natCast_mul]
    congr 1
    rw [hα]; push_cast; field_simp
  simp_rw [hterm]
  have hqn : q ^ n = Complex.exp (((2 * π * y : ℝ) : ℂ) * Complex.I) := by
    rw [hq, ← Complex.exp_natCast_mul]
    congr 1
    rw [hα]; push_cast; field_simp
  by_cases hs : Real.sin α = 0
  · have hd : dirN n y = 1 := by
      unfold dirN; rw [if_pos]; rw [← hα]; exact hs
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
    have hq1 : q = 1 := by
      rw [hq, Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩
      have : (2 * α : ℝ) = 2 * m * π := by rw [← hm]; ring
      rw [this]; push_cast; ring
    rw [hd]
    simp [hq1, hnC]
  · have hd : dirN n y = Real.sin (π * y) / (n * Real.sin α) := by
      unfold dirN; rw [if_neg]; rw [← hα]; exact hs
    have hq1 : q ≠ 1 := by
      intro h
      have := tadg_nsq (2 * α)
      rw [← hq, h, show 2 * α / 2 = α by ring] at this
      simp at this
      exact hs this
    have hden : Complex.normSq (q - 1) = 4 * Real.sin α ^ 2 := by
      rw [hq, tadg_nsq]; rw [show 2 * α / 2 = α by ring]
    have hnum : Complex.normSq (q ^ n - 1) = 4 * Real.sin (π * y) ^ 2 := by
      rw [hqn, tadg_nsq]; rw [show 2 * π * y / 2 = π * y by ring]
    have hden0 : Complex.normSq (q - 1) ≠ 0 := by
      rw [hden]; have := pow_pos (abs_pos.mpr hs) 2; rw [sq_abs] at this; positivity
    rw [geom_sum_eq hq1, hd, Complex.normSq_mul, map_div₀ Complex.normSq (q ^ n - 1) (q - 1), hnum, hden]
    have : Complex.normSq (1 / (n : ℂ)) = 1 / (n : ℝ) ^ 2 := by
      rw [one_div, map_inv₀, Complex.normSq_natCast]; ring
    rw [this]
    rw [hden] at hden0
    have hs2 : Real.sin α ^ 2 ≠ 0 := pow_ne_zero 2 hs
    field_simp
