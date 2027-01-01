-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfDefs

/-!
# CfPoisUni: unimodality of the Poisson weight in its mean, and of `c ↦ cfF j c`

`poisW s j = e^{-s} s^j / j!` is non-decreasing in `s` on `[0, j]` and non-increasing on `[j, ∞)`. Since `s(c)` is
non-decreasing on `[0, ∞)`, for `0 ≤ a ≤ c ≤ b`: `cfF j c ≥ min (cfF j a) (cfF j b)` (if `s(c) ≤ j` compare with `a`,
else with `b`). Source: the U9 population-mixture notes, Sect. 1.2 (monotone pieces), the design notes of part Cf.

## Plan
* `cf_poisW_le_of_le_j`: if `s = 0`: `j = 0` forces `t = 0` (from `t ≤ j`... if `j = 0` then `t ≤ 0` so `t = s`);
  for `j ≥ 1`, `poisW 0 j = 0 ≤ poisW t j` (`GwQ1.poisW_nonneg`). For `s > 0`: it suffices
  `exp(-s) s^j ≤ exp(-t) t^j`, i.e. `(s/t)^j ≤ exp(s - t)`; take logs (`Real.log_pow`, `Real.exp_log`,
  `Real.add_pow_le_pow_mul_pow_of_sq_le_sq` not needed): `j log(s/t) ≤ j (s/t - 1) = j (s - t)/t ≤ s - t` using
  `Real.log_le_sub_one_of_pos` and `j/t ≥ 1`, `s - t ≤ 0`. Then `Real.exp_le_exp`, `Real.pow_le_pow_left`-free route:
  write `s^j = exp(j log s)` (`Real.exp_log`, `← Real.exp_natCast_mul`... or `Real.rpow_natCast`).
* `cf_poisW_le_of_j_le`: symmetric, `j log(t/s) ≤ j (t/s - 1) = j (t-s)/s ≤ t - s` (`j ≤ s`, `t - s ≥ 0`).
* `cfF_min_le`: `rcases le_total (cfS c) j`; use `cfS_monotone` (prove locally: `GwQ1.gOrient_monotoneOn` and
  positivity of `Rdepth 143`) and `min_le_left` / `min_le_right`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private theorem cfpu_pow_le {x : ℝ} (hx : 0 < x) (j : ℕ) {y : ℝ} (hy : 0 < y) :
    x ^ j ≤ y ^ j * Real.exp (j * (x / y - 1)) := by
  have h1 : x / y ≤ Real.exp (x / y - 1) := by
    have := Real.add_one_le_exp (x / y - 1); linarith
  have h2 : (x / y) ^ j ≤ Real.exp (x / y - 1) ^ j :=
    pow_le_pow_left₀ (div_nonneg hx.le hy.le) h1 j
  rw [← Real.exp_natCast_mul] at h2
  have h3 : x ^ j = y ^ j * (x / y) ^ j := by
    rw [div_pow]; field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem cf_poisW_le_of_le_j {s t : ℝ} {j : ℕ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ j) :
    GwQ1.poisW s j ≤ GwQ1.poisW t j := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have htn : 0 ≤ t := hst
    rcases htn.eq_or_lt with h1 | h1
    · subst h1; exact le_refl _
    · have hj : j ≠ 0 := by
        rintro rfl; simp at ht; linarith
      have : GwQ1.poisW 0 j = 0 := by
        unfold GwQ1.poisW; simp [zero_pow hj]
      rw [this]; exact GwQ1.poisW_nonneg h1.le j
  · have htpos : 0 < t := lt_of_lt_of_le hpos hst
    unfold GwQ1.poisW
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hp := cfpu_pow_le hpos j htpos
    have hexp : (j : ℝ) * (s / t - 1) ≤ s - t := by
      have : (j : ℝ) * (s / t - 1) = (j / t) * (s - t) := by field_simp
      rw [this]
      have hjt : 1 ≤ (j : ℝ) / t := by rw [le_div_iff₀ htpos]; linarith
      nlinarith
    have hp2 : s ^ j ≤ t ^ j * Real.exp (s - t) :=
      hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity))
    calc Real.exp (-s) * s ^ j ≤ Real.exp (-s) * (t ^ j * Real.exp (s - t)) :=
          mul_le_mul_of_nonneg_left hp2 (Real.exp_nonneg _)
      _ = Real.exp (-t) * t ^ j := by
          rw [← mul_assoc, mul_comm (Real.exp (-s)), mul_assoc, ← Real.exp_add]
          rw [mul_comm]; congr 2; ring

theorem cf_poisW_le_of_j_le {s t : ℝ} {j : ℕ} (hj : (j : ℝ) ≤ s) (hst : s ≤ t) :
    GwQ1.poisW t j ≤ GwQ1.poisW s j := by
  rcases (Nat.cast_nonneg j : (0:ℝ) ≤ j).trans hj |>.eq_or_lt with h0 | hpos
  · have hj0 : (j : ℝ) = 0 := le_antisymm (h0 ▸ hj) (Nat.cast_nonneg j)
    have hj0' : j = 0 := by exact_mod_cast hj0
    subst hj0'
    rw [← h0]
    unfold GwQ1.poisW
    simp
    have : (0:ℝ) ≤ t := h0 ▸ hst
    linarith [Real.exp_le_one_iff.2 (by linarith : -t ≤ 0)]
  · have htpos : 0 < t := lt_of_lt_of_le hpos hst
    unfold GwQ1.poisW
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hp := cfpu_pow_le htpos j hpos
    have hexp : (j : ℝ) * (t / s - 1) ≤ t - s := by
      have : (j : ℝ) * (t / s - 1) = (j / s) * (t - s) := by field_simp
      rw [this]
      have hjt : (j : ℝ) / s ≤ 1 := by rw [div_le_iff₀ hpos]; linarith
      nlinarith
    have hp2 : t ^ j ≤ s ^ j * Real.exp (t - s) :=
      hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity))
    calc Real.exp (-t) * t ^ j ≤ Real.exp (-t) * (s ^ j * Real.exp (t - s)) :=
          mul_le_mul_of_nonneg_left hp2 (Real.exp_nonneg _)
      _ = Real.exp (-s) * s ^ j := by
          rw [← mul_assoc, mul_comm (Real.exp (-t)), mul_assoc, ← Real.exp_add]
          rw [mul_comm]; congr 2; ring

private theorem cfpu_cfS_mono {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) : cfS a ≤ cfS c := by
  have h := GwQ1.lamOf_monotoneOn 143 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show c ∈ Set.Ici (0:ℝ) from ha.trans hac) hac
  unfold cfS
  linarith

private theorem cfpu_cfS_nonneg (c : ℝ) : 0 ≤ cfS c := by
  unfold cfS
  have := GwQ1.lamOf_nonneg 143 c
  linarith

theorem cfF_min_le {a b c : ℝ} (j : ℕ) (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) :
    min (cfF j a) (cfF j b) ≤ cfF j c := by
  have hsa := cfpu_cfS_mono ha hac
  have hsb := cfpu_cfS_mono (ha.trans hac) hcb
  rcases le_total (cfS c) j with h | h
  · exact (min_le_left _ _).trans
      (cf_poisW_le_of_le_j (cfpu_cfS_nonneg a) hsa h)
  · exact (min_le_right _ _).trans (cf_poisW_le_of_j_le h hsb)

end GwPaper.Cr
