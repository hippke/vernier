-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# Ta package `TaLawProps`: elementary properties of the retained-power laws

* `ta_retCos2_mem_core`: `0 ≤ retCos2 m ≤ 1`.
* `ta_retCos2_antitone_core`: `retCos2` is antitone on `[0, ∞)`.
* `ta_lin_le_cos2_core`: `retLin m ≤ retCos2 m` for `m ≥ 0` (the linear law is weaker than the cos² law).
Source: `vernier/retained.py`.

## Proof plan
* mem: `unfold retCos2; split_ifs`; `⟨sq_nonneg _, Real.cos_sq_le_one _⟩` resp. `⟨le_rfl, zero_le_one⟩`.
* antitone: `intro a ha b hb hab` (`Set.mem_Ici`). `by_cases hb' : b ≤ (π/2)^2`.
  - If not: `retCos2 b = 0` (`if_neg`) and `0 ≤ retCos2 a` (mem).
  - If yes: `a ≤ (π/2)^2` too, both `if_pos`. `√a ≤ √b` (`Real.sqrt_le_sqrt hab`), `√b ≤ π/2`
    (`Real.sqrt_le_sqrt hb'` and `Real.sqrt_sq (by positivity : 0 ≤ π/2)`). `cos √b ≤ cos √a` by
    `Real.cos_le_cos_of_nonneg_of_le_pi (Real.sqrt_nonneg _) (by linarith [Real.pi_pos]) hsq`;
    `0 ≤ cos √b` by `Real.cos_nonneg_of_neg_pi_div_two_le_of_le` (`-(π/2) ≤ √b`, `√b ≤ π/2`); finish with
    `pow_le_pow_left₀ hcos0 hcos 2`.
* lin ≤ cos2: `unfold retLin retCos2`. `by_cases hm' : m ≤ (π/2)^2`.
  - yes: `rw [if_pos hm']`; `max_le (sq_nonneg _)`; `cos² x = 1 - sin² x` (`Real.cos_sq'`), `sin² x ≤ x²`
    (`Real.sin_sq_le_sq`), `(√m)² = m` (`Real.sq_sqrt hm`); `linarith`.
  - no: `rw [if_neg hm']`; `max_le le_rfl`; need `1 - m ≤ 0`: `(π/2)^2 > 1` from `Real.pi_gt_three`
    (`nlinarith`), so `m > 1`.
-/

open Real

namespace GwPaper.Ct

theorem ta_retCos2_mem_core (m : ℝ) : 0 ≤ retCos2 m ∧ retCos2 m ≤ 1 := by
  unfold retCos2
  split_ifs
  · exact ⟨sq_nonneg _, Real.cos_sq_le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem ta_retCos2_antitone_core : AntitoneOn retCos2 (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0:ℝ) ≤ a := ha
  by_cases hb' : b ≤ (π/2)^2
  · have ha2 : a ≤ (π/2)^2 := le_trans hab hb'
    unfold retCos2
    rw [if_pos hb', if_pos ha2]
    have hsa : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    have hsb : Real.sqrt b ≤ π/2 := by
      have h := Real.sqrt_le_sqrt hb'
      rwa [Real.sqrt_sq (by positivity : (0:ℝ) ≤ π/2)] at h
    have hcos : Real.cos (Real.sqrt b) ≤ Real.cos (Real.sqrt a) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Real.sqrt_nonneg a) (by linarith [Real.pi_pos]) hsa
    have hcos0 : 0 ≤ Real.cos (Real.sqrt b) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.sqrt_nonneg b, Real.pi_pos]) hsb
    exact pow_le_pow_left₀ hcos0 hcos 2
  · have hb2 : retCos2 b = 0 := by
      unfold retCos2
      rw [if_neg hb']
    rw [hb2]
    exact (ta_retCos2_mem_core a).1

theorem ta_lin_le_cos2_core (m : ℝ) (hm : 0 ≤ m) : retLin m ≤ retCos2 m := by
  unfold retLin retCos2
  by_cases hm' : m ≤ (π/2)^2
  · rw [if_pos hm']
    refine max_le (sq_nonneg _) ?_
    have hsin : Real.sin (Real.sqrt m) ^ 2 ≤ (Real.sqrt m) ^ 2 := Real.sin_sq_le_sq
    rw [Real.sq_sqrt hm] at hsin
    rw [Real.cos_sq']
    linarith
  · rw [if_neg hm']
    have hpi : (3:ℝ) < π := Real.pi_gt_three
    have h1 : (1:ℝ) < (π/2)^2 := by nlinarith
    have hlt : (π/2)^2 < m := not_le.mp hm'
    exact max_le le_rfl (by linarith)

end GwPaper.Ct
