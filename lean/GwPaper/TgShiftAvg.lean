-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgMinAbs

/-!
# Tg: shift averages of even, |x|-antitone functions (R8 Lemmas S5, S7(i))

Sub-part Tg (group Ct), package `TgShiftAvg`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S5 ("psi and e2 are even and nonincreasing in |A| (d/dA int_{A-1/2}^{A+1/2} w = w(A + 1/2) - w(A - 1/2) <= 0 for A >= 0)") and Lemma S7 (i) (level sets).

## Statement
For `w` even and antitone on `[0, ∞)`, interval integrable, and `a > 0`, `A ↦ shiftAvg w a A` is even and
antitone on `[0, ∞)`; hence for `A ∈ [lo, hi]`: `shiftAvg w a (maxAbs lo hi) ≤ shiftAvg w a A ≤ shiftAvg w a (minAbs lo hi)`.
Applied to `w`, `w²` (mean and second moment) and to the level indicators `1{v ≤ w}` (S7 (i)).

## Proof plan
* even: substitution `x ↦ -x` (`intervalIntegral.integral_comp_neg`), `hw`.
* antitone: for `0 ≤ A ≤ A'`, `∫_{A'-a}^{A'+a} - ∫_{A-a}^{A+a} = ∫_{A+a}^{A'+a} w - ∫_{A-a}^{A'-a} w`
  (`intervalIntegral.integral_add_adjacent_intervals`, `integral_interval_sub_interval_comm`) and
  `∫_{A-a}^{A'-a} w(t+2a) dt ≤ ∫_{A-a}^{A'-a} w(t) dt` (`intervalIntegral.integral_comp_add_right`,
  `intervalIntegral.integral_mono_on`): for `t ≥ A - a ≥ -a`, `|t + 2a| ≥ |t|`, so `w(t+2a) = w|t+2a| ≤ w|t| = w t`.
* interval corollary: `|A| ∈ [minAbs, maxAbs]` (`TgMinAbs`), evenness `shiftAvg w a A = shiftAvg w a |A|`
  (`abs_eq` cases), antitone.
* indicator: `tg_level_even_anti` by `unfold`, `split_ifs`, `hg`, monotonicity.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_shiftAvg_even (w : ℝ → ℝ) (hw : ∀ x, w (-x) = w x) (a A : ℝ) : shiftAvg w a (-A) = shiftAvg w a A := by
  unfold shiftAvg
  congr 1
  have h := intervalIntegral.integral_comp_neg (a := A - a) (b := A + a) (fun x => w x)
  have e1 : -(A + a) = -A - a := by ring
  have e2 : -(A - a) = -A + a := by ring
  rw [e1, e2] at h
  rw [← h]
  exact intervalIntegral.integral_congr (fun x _ => hw x)

private lemma tg_shiftAvg_aux (w : ℝ → ℝ) (hw : ∀ x, w (-x) = w x) (hmono : AntitoneOn w (Ici 0))
    (a : ℝ) (ha : 0 < a) (t : ℝ) (ht : -a ≤ t) : w (t + 2 * a) ≤ w t := by
  have h1 : w t = w |t| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hw]
  rw [h1]
  refine hmono (abs_nonneg t) (show (0:ℝ) ≤ t + 2 * a by
    have := neg_abs_le t; linarith [abs_nonneg t]) ?_
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem tg_shiftAvg_anti (w : ℝ → ℝ) (hw : ∀ x, w (-x) = w x) (hmono : AntitoneOn w (Ici 0))
    (hint : ∀ s t, IntervalIntegrable w volume s t) (a : ℝ) (ha : 0 < a) :
    AntitoneOn (shiftAvg w a) (Ici 0) := by
  intro A hA A' hA' hAA'
  have hA0 : (0:ℝ) ≤ A := hA
  unfold shiftAvg
  apply div_le_div_of_nonneg_right _ (by linarith)
  have i1 := intervalIntegral.integral_add_adjacent_intervals (hint (A - a) (A' - a)) (hint (A' - a) (A + a))
  have i2 := intervalIntegral.integral_add_adjacent_intervals (hint (A' - a) (A + a)) (hint (A + a) (A' + a))
  have i3 := intervalIntegral.integral_comp_add_right (a := A - a) (b := A' - a) (fun x => w x) (2 * a)
  have e1 : A - a + 2 * a = A + a := by ring
  have e2 : A' - a + 2 * a = A' + a := by ring
  rw [e1, e2] at i3
  have key : ∫ t in (A - a)..(A' - a), w (t + 2 * a) ≤ ∫ t in (A - a)..(A' - a), w t := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · have h := (hint (A - a + 2 * a) (A' - a + 2 * a)).comp_add_right (2 * a)
      have e3 : A - a + 2 * a - 2 * a = A - a := by ring
      have e4 : A' - a + 2 * a - 2 * a = A' - a := by ring
      rwa [e3, e4] at h
    · exact hint _ _
    · intro t ht
      exact tg_shiftAvg_aux w hw hmono a ha t (by linarith [ht.1])
  linarith

theorem tg_shiftAvg_interval (w : ℝ → ℝ) (hw : ∀ x, w (-x) = w x) (hmono : AntitoneOn w (Ici 0))
    (hint : ∀ s t, IntervalIntegrable w volume s t) (a : ℝ) (ha : 0 < a) (lo hi A : ℝ) (hA : A ∈ Icc lo hi) :
    shiftAvg w a (maxAbs lo hi) ≤ shiftAvg w a A ∧ shiftAvg w a A ≤ shiftAvg w a (minAbs lo hi) := by
  have hanti := tg_shiftAvg_anti w hw hmono hint a ha
  have hev : shiftAvg w a A = shiftAvg w a |A| := by
    rcases le_total 0 A with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, tg_shiftAvg_even w hw]
  rw [hev]
  have h0 : (0:ℝ) ≤ |A| := abs_nonneg A
  have h1 := tg_minAbs_le lo hi A hA
  have h2 := tg_le_maxAbs lo hi A hA
  exact ⟨hanti h0 (le_trans h0 h2) h2, hanti (tg_minAbs_nonneg lo hi) h0 h1⟩

theorem tg_level_even_anti (g : ℝ → ℝ) (hg : ∀ x, g (-x) = g x) (hmono : AntitoneOn g (Ici 0)) (v : ℝ) :
    (∀ x, (if v ≤ g (-x) then (1 : ℝ) else 0) = if v ≤ g x then 1 else 0) ∧
      AntitoneOn (fun x => if v ≤ g x then (1 : ℝ) else 0) (Ici 0) := by
  refine ⟨fun x => by rw [hg], ?_⟩
  intro x hx y hy hxy
  have := hmono hx hy hxy
  simp only
  split_ifs with h1 h2 <;> first | (exfalso; linarith) | norm_num

end GwPaper.Ct
