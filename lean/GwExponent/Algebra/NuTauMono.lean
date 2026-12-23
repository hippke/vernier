-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuDefs
import GwExponent.Algebra.SpineConj
import GwExponent.Algebra.SpineTau

/-!
# Monotonicity of `τ_j` in the norm constant; the number of shapes (package `NuTauMono`)

Source: bookkeeping for NORMN's asymptotic form (sect. 7) on top of `SpineParams` (MLS Cor 4.4).

Statements.
* `nu_tauJ_anti`: `0 < N ≤ N'` implies `tauJ c W N' h j d ≤ tauJ c W N h j d` (for `c, W, h > 0`).
* `nu_card_shapes_le`: `|shapes j d| ≤ (j+1)^d`.
* `nu_two_pow_le`: for `n ≥ 2`, `B ≥ 0`: `2 n^B ≤ n^(B+1)` (real powers).

Proof plan.
* `nu_tauJ_anti`: unfold `tauJ`; `min_le_min_left`; the base `c √(j!)/(8 W N' h^j) ≤ c √(j!)/(8 W N h^j)`
  (`div_le_div_of_nonneg_left`, positivity), both `≥ 0`, exponent `2/d ≥ 0` (`Real.rpow_le_rpow`).
* `nu_card_shapes_le`: `Finset.card_le_card` of `shapes j d ⊆ lists d j` (`shape_mem_lists`, `Finset.image_subset_iff`)
  and `card_lists`.
* `nu_two_pow_le`: `Real.rpow_add_one` (`n ≠ 0`), `n^B ≥ 0`, `2 ≤ n`.
-/

open Finset

namespace GwExponent.Algebra

theorem nu_tauJ_anti {c W N N' h : ℝ} (hc : 0 < c) (hW : 0 < W) (hN : 0 < N) (hNN : N ≤ N') (hh : 0 < h)
    (j d : ℕ) : tauJ c W N' h j d ≤ tauJ c W N h j d := by
  unfold tauJ
  have hbase : c * Real.sqrt (j.factorial : ℝ) / (8 * W * N' * h ^ j)
      ≤ c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j) := by
    apply div_le_div_of_nonneg_left
    · positivity
    · positivity
    · have hm := mul_le_mul_of_nonneg_right hNN (mul_pos hW (pow_pos hh j)).le
      nlinarith [hm]
  have hnonneg : 0 ≤ c * Real.sqrt (j.factorial : ℝ) / (8 * W * N' * h ^ j) := by
    apply div_nonneg
    · positivity
    · have : 0 ≤ N' := le_trans hN.le hNN
      positivity
  have hpow : (c * Real.sqrt (j.factorial : ℝ) / (8 * W * N' * h ^ j)) ^ ((2 : ℝ) / d)
      ≤ (c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j)) ^ ((2 : ℝ) / d) :=
    Real.rpow_le_rpow hnonneg hbase (by positivity)
  exact min_le_min_left 1 hpow

theorem nu_card_shapes_le (j d : ℕ) : (shapes j d).card ≤ (j + 1) ^ d := by
  have hsub : shapes j d ⊆ lists d j := by
    intro σ hσ
    unfold shapes at hσ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hσ
    exact shape_mem_lists hc
  exact (Finset.card_le_card hsub).trans (card_lists d j)

theorem nu_two_pow_le {n B : ℝ} (hn : 2 ≤ n) (hB : 0 ≤ B) : 2 * n ^ B ≤ n ^ (B + 1) := by
  have hn0 : n ≠ 0 := by intro h; rw [h] at hn; norm_num at hn
  have hpos : 0 ≤ n ^ B := Real.rpow_nonneg (by linarith) B
  rw [Real.rpow_add_one hn0]
  nlinarith [hpos]

end GwExponent.Algebra
