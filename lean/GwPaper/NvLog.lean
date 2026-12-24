-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvExpIv

/-!
# Nv: `log` by guess-and-check through `exp`

`ivLog p a = some b` and `x ∈ a` imply `0 < a.1` and `log x ∈ b`. The guess (`logGuess`, a Newton
iteration) plays no role in the proof: only the two checks `exp(l/2^p) ≤ a.1/2^p` and
`a.2/2^p ≤ exp(u/2^p)` are used.

Proof plan.
* `ivLog_pos`: unfold `ivLog`; `split_ifs at h`; the else branch is `none = some b`.
* `mem_ivLog`: unfold `ivLog` at `h`; `split_ifs at h with h0`; set `l`, `u`; `split at h` on the pair of
  `expPt` results; in the `some I, some J` branch `split_ifs at h with hc`, `Option.some.inj` gives
  `b = (l, u)`. `x ≥ a.1/2^p > 0`. Lower: `expPt_sound p l` gives `exp(l/2^p) ≤ I.2/2^p ≤ a.1/2^p ≤ x`
  (`Int.cast_le`, `div_le_div_of_nonneg_right`), hence `l/2^p ≤ log x` (`Real.le_log_iff_exp_le`).
  Upper: `x ≤ a.2/2^p ≤ J.1/2^p ≤ exp(u/2^p)`, hence `log x ≤ u/2^p` (`Real.log_le_iff_le_exp`).
-/

open Real

namespace GwPaper.Nv

theorem ivLog_pos {p : ℕ} {a b : Iv} (h : ivLog p a = some b) : 0 < a.1 := by
  unfold ivLog at h
  split_ifs at h with h0
  exact h0

/-- Core of the check: `exp(l/2^p) ≤ I.2/2^p ≤ a.1/2^p ≤ x ≤ a.2/2^p ≤ J.1/2^p ≤ exp(u/2^p)`. -/
theorem nvLog_core (p : ℕ) (l u : ℤ) (I J a : Iv) (x : ℝ) (ha : Mem p a x) (hx : 0 < x)
    (hI : expPt p l = some I) (hJ : expPt p u = some J) (hc : I.2 ≤ a.1 ∧ a.2 ≤ J.1) :
    Mem p (l, u) (Real.log x) := by
  have hl := expPt_sound p l hI
  have hu := expPt_sound p u hJ
  have hS : (0 : ℝ) < 2 ^ p := by positivity
  have h1 : ((I.2 : ℤ) : ℝ) ≤ ((a.1 : ℤ) : ℝ) := by exact_mod_cast hc.1
  have h2 : ((a.2 : ℤ) : ℝ) ≤ ((J.1 : ℤ) : ℝ) := by exact_mod_cast hc.2
  have hI2 : (I.2 : ℝ) / 2 ^ p ≤ (a.1 : ℝ) / 2 ^ p := div_le_div_of_nonneg_right h1 hS.le
  have hJ1 : (a.2 : ℝ) / 2 ^ p ≤ (J.1 : ℝ) / 2 ^ p := div_le_div_of_nonneg_right h2 hS.le
  unfold Mem at hl hu ha ⊢
  refine ⟨(Real.le_log_iff_exp_le hx).2 ?_, (Real.log_le_iff_le_exp hx).2 ?_⟩
  · exact hl.2.trans (hI2.trans ha.1)
  · exact ha.2.trans (hJ1.trans hu.1)

theorem mem_ivLog {p : ℕ} {a b : Iv} {x : ℝ} (ha : Mem p a x) (h : ivLog p a = some b) :
    Mem p b (Real.log x) := by
  have h0 := ivLog_pos h
  have h0R : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast h0
  have hx : 0 < x := lt_of_lt_of_le (div_pos h0R (by positivity)) ha.1
  unfold ivLog at h
  simp only [h0, ↓reduceIte] at h
  split at h
  · rename_i I J hI hJ
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact nvLog_core p _ _ I J a x ha hx hI hJ hc
  · simp at h

end GwPaper.Nv
