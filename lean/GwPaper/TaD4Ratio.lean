-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# Ta package `TaD4Ratio`: the exact-kernel 4-tap capture is at least the sinc-model capture

The 4-tap matched filter of `coh_segcomb.c` (`eval_one_d4`, l. 469-560) weights the bins `kf - 1 .. kf + 2` of a tone at
`kf + del` with `sincN (del - (m - 1))`, normalised to unit noise gain; the bins carry `dirN n (del - (m - 1))` (exact
mid-referenced `n`-point DFT kernel). The captured power fraction is `(Σ sinc · dir)² / Σ sinc²`.
* `ta_sinc_dir_ge`: `sincN y ² ≤ sincN y · dirN n y` for `|y| ≤ 2`, `n ≥ 4` (termwise: `n sin(πy/n)` has the sign of
  `y` and `|n sin(πy/n)| ≤ π|y|`).
* `ta_d4_sinc_pos`: `0 < Σ_{m<4} sincN (del - (m-1))²` for `0 ≤ del < 1`.
* `ta_d4_ratio`: `Σ sinc² ≤ (Σ sinc · dir)² / Σ sinc²`.

## Proof plan
* `ta_sinc_dir_ge`: case `y = 0`: `sincN 0 = 1` and `dirN n 0 = 1` (`sin 0 = 0`, `if_pos`), `simp`. Case `y ≠ 0`:
  `z := π y / n`; `0 < |z| ≤ π/2` (`|y| ≤ 2`, `n ≥ 4`, `abs_div`, `div_le_iff`), so `sin z ≠ 0`
  (`Real.sin_eq_zero_iff_of_lt_of_lt` with `-π < z < π`, `z ≠ 0`) and `dirN n y = sin(πy)/(n sin z)` (`if_neg`),
  `sincN y = sin(πy)/(πy)` (`if_neg`). Sign: `0 < y * sin z` (for `y > 0`: `Real.sin_pos_of_pos_of_lt_pi`; for
  `y < 0`: `sin z < 0` by `Real.sin_neg_of_neg_of_neg_pi_lt`). Size: `|n sin z| ≤ n |z| = π |y|`
  (`Real.abs_sin_le_abs`). Hence `0 < (π y) (n sin z) ≤ (π y)²` (product of same-sign factors equals
  `|πy| |n sin z|`), and
  `sincN y · dirN n y = sin²(πy) / ((πy)(n sin z)) ≥ sin²(πy)/(πy)² = sincN y ²` (`div_le_div_of_nonneg_left`
  with `sq_nonneg`, after `field_simp`-free rewriting: `rw [div_mul_div_comm, ← sq]`).
* `ta_d4_sinc_pos`: `Finset.sum_range_succ` ×4 (`simp [Finset.sum_range_succ]`); each term `≥ 0`; the term
  `m = 1` is `sincN del ^ 2`, which is `1` if `del = 0` and `sin(π del)²/(π del)² > 0` otherwise
  (`Real.sin_pos_of_pos_of_lt_pi`, `0 < π del < π`).
* `ta_d4_ratio`: `A := Σ sinc²`, `B := Σ sinc · dir`; `A ≤ B` by `Finset.sum_le_sum` with `ta_sinc_dir_ge`
  (`|del - (m - 1)| ≤ 2` for `m < 4`, `0 ≤ del < 1`: `Finset.mem_range`, `interval_cases m`, `abs_le`, `constructor <;>
  linarith`); `0 < A` (`ta_d4_sinc_pos`); then `A = A²/A ≤ B²/A` (`le_div_iff₀`, `pow_le_pow_left₀ hA.le hAB 2`, `nlinarith`).
-/

open Real Finset

namespace GwPaper.Ct

theorem ta_sinc_dir_ge (n : ℕ) (hn : 4 ≤ n) (y : ℝ) (hy : |y| ≤ 2) :
    sincN y ^ 2 ≤ sincN y * dirN n y := by
  by_cases h0 : y = 0
  · subst h0
    simp [sincN, dirN]
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hpi := Real.pi_pos
  set z := π * y / n with hz
  have hzy : z * n = π * y := by rw [hz]; field_simp
  have habsz : |z| = π * |y| / n := by
    rw [hz, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hnpos]
  have hz0 : z ≠ 0 := by
    rw [hz]; exact div_ne_zero (mul_ne_zero hpi.ne' h0) hnpos.ne'
  have habs_pos : 0 < |z| := abs_pos.mpr hz0
  have habs_le : |z| ≤ π / 2 := by
    rw [habsz, div_le_iff₀ hnpos]
    have : |y| * 4 ≤ 2 * n := by nlinarith [abs_nonneg y]
    nlinarith [abs_nonneg y]
  have hpi2 : π / 2 < π := by linarith
  have hzlt : -π < z ∧ z < π := by
    have := abs_le.mp (habs_le.trans hpi2.le)
    constructor <;> [skip; skip] <;> (have := abs_lt.mp (lt_of_le_of_lt habs_le hpi2); linarith [this.1, this.2])
  have hsz : Real.sin z ≠ 0 := by
    intro h
    rcases (Real.sin_eq_zero_iff_of_lt_of_lt hzlt.1 hzlt.2).mp h with h
    exact hz0 h
  have hdir : dirN n y = Real.sin (π * y) / (n * Real.sin z) := by
    unfold dirN; rw [if_neg hsz]
  have hsinc : sincN y = Real.sin (π * y) / (π * y) := by
    unfold sincN; rw [if_neg h0]
  have hay : π * y ≠ 0 := mul_ne_zero hpi.ne' h0
  -- sign: 0 < (π y) * (n sin z)
  have hsign : 0 < (π * y) * (n * Real.sin z) := by
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hzneg : z < 0 := by rw [hz]; exact div_neg_of_neg_of_pos (by nlinarith) hnpos
      have : Real.sin z < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hzneg hzlt.1
      have h1 : π * y < 0 := by nlinarith
      have h2 : (n : ℝ) * Real.sin z < 0 := by nlinarith
      nlinarith
    · have hzp : 0 < z := by rw [hz]; positivity
      have : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hzp hzlt.2
      have h1 : 0 < π * y := by positivity
      have h2 : 0 < (n : ℝ) * Real.sin z := by positivity
      positivity
  have hsize : (π * y) * (n * Real.sin z) ≤ (π * y) ^ 2 := by
    have h1 : |(n : ℝ) * Real.sin z| ≤ π * |y| := by
      rw [abs_mul, abs_of_pos hnpos]
      have := Real.abs_sin_le_abs (x := z)
      have h3 : (n : ℝ) * |z| = π * |y| := by rw [habsz]; field_simp
      nlinarith
    have h2 : |(π * y) * (n * Real.sin z)| ≤ |π * y| * (π * |y|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    rw [abs_of_pos hsign, abs_mul, abs_of_pos hpi] at h2
    calc (π * y) * (n * Real.sin z) ≤ π * |y| * (π * |y|) := h2
      _ = π ^ 2 * |y| ^ 2 := by ring
      _ = (π * y) ^ 2 := by rw [sq_abs]; ring
  rw [hdir, hsinc, sq, div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_self_nonneg _) hsign (by simpa [sq] using hsize)

theorem ta_d4_sinc_pos (del : ℝ) (h0 : 0 ≤ del) (h1 : del < 1) :
    0 < ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) ^ 2 := by
  have hnn : ∀ m ∈ range 4, 0 ≤ sincN (del - ((m : ℝ) - 1)) ^ 2 := fun m _ => sq_nonneg _
  have hmem : (1 : ℕ) ∈ range 4 := by simp
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn hmem)
  have e : del - (((1 : ℕ) : ℝ) - 1) = del := by simp
  rw [e]
  rcases h0.eq_or_lt with h | h
  · subst h; simp [sincN]
  · have hpi := Real.pi_pos
    have hs : 0 < Real.sin (π * del) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    have : 0 < sincN del := by
      unfold sincN; rw [if_neg h.ne']; positivity
    positivity

theorem ta_d4_ratio (n : ℕ) (hn : 4 ≤ n) (del : ℝ) (h0 : 0 ≤ del) (h1 : del < 1) :
    ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) ^ 2 ≤
      (∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) * dirN n (del - ((m : ℝ) - 1))) ^ 2 /
        ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) ^ 2 := by
  have hA := ta_d4_sinc_pos del h0 h1
  have hAB : ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) ^ 2 ≤
      ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) * dirN n (del - ((m : ℝ) - 1)) := by
    apply Finset.sum_le_sum
    intro m hm
    apply ta_sinc_dir_ge n hn
    have hm' := Finset.mem_range.mp hm
    interval_cases m <;> simp <;> rw [abs_le] <;> constructor <;> linarith
  set A := ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) ^ 2
  set B := ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) * dirN n (del - ((m : ℝ) - 1))
  rw [le_div_iff₀ hA]
  nlinarith [pow_le_pow_left₀ hA.le hAB 2]

end GwPaper.Ct
