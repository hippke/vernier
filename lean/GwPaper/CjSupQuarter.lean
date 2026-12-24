-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjShell
import GwPaper.CjCubic
import GwPaper.CjS2
import GwPaper.CjS3
import GwPaper.CjSupSlab00
import GwPaper.CjSupSlab01
import GwPaper.CjSupSlab02
import GwPaper.CjSupSlab03
import GwPaper.CjSupSlab04
import GwPaper.CjSupSlab05
import GwPaper.CjSupSlab06
import GwPaper.CjSupSlab07
import GwPaper.CjSupSlab08
import GwPaper.CjSupSlab09
import GwPaper.CjSupSlab10
import GwPaper.CjSupSlab11
import GwPaper.CjSupSlab12
import GwPaper.CjSupSlab13
import GwPaper.CjSupSlab14
import GwPaper.CjSupSlab15
import GwPaper.CjSupSlab16
import GwPaper.CjSupSlab17

/-!
# CjSupQuarter: the sup bound on the quarter `b, c ≥ 0` (package)

For `0 ≤ b`, `0 ≤ c`, `cdV > cdRc²`: if `cdV ≤ cjVsh`: `cj_sup_shell`. Else if `c ≥ 9`: `cj_sup_cubic`. Else
`k = ⌊2c⌋ ∈ {0, …, 17}` (`Nat.floor`, `Nat.floor_le`, `Nat.lt_floor_add_one`); if `b > 3(k+1)/2 + 3`: `cj_sup_S2`
(`b ≥ 3c + 3`); if `|a| > A_k`: `cj_sup_S3` (`|a| ≥ 2b + 3c + 5/2`); otherwise `y` lies in slab box `k` and
`cj_sup_slab_k` gives `cdV ≤ cjVsh` (contradiction) or the bound. The 18 slab cases by `interval_cases k`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Slab transfer: a box certificate on `[p,q,r] .. [s,t,u]` gives the bound at any point of the box above the shell. -/
theorem cjq_of_box {a b c p q r s t u : ℝ} (hcert : CjBoxSupCert ![p, q, r] ![s, t, u])
    (hv : cjVsh < cdV ![a, b, c]) (h0 : p ≤ a) (h0' : a ≤ s) (h1 : q ≤ b) (h1' : b ≤ t)
    (h2 : r ≤ c) (h2' : c ≤ u) : ‖cdG ![a, b, c]‖ ≤ 43 / 50 := by
  rcases hcert ![a, b, c] (by
      intro i
      fin_cases i
      · exact ⟨h0, h0'⟩
      · exact ⟨h1, h1'⟩
      · exact ⟨h2, h2'⟩) with h | h
  · unfold cjVsh at hv
    exact absurd h (not_le.mpr hv)
  · exact h

theorem cj_sup_quarter (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : cdRc ^ 2 < cdV ![a, b, c]) :
    ‖cdG ![a, b, c]‖ ≤ 43 / 50 := by
  by_cases hV : cdV ![a, b, c] ≤ cjVsh
  · rcases cj_sup_shell _ hV with h | h
    · exact h
    · exact absurd hv (not_lt.mpr h)
  push_neg at hV
  by_cases hc9 : 9 ≤ c
  · exact cj_sup_cubic a b c hc9
  push_neg at hc9
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊2 * c⌋₊ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) ≤ 2 * c := by
    rw [hk]
    exact Nat.floor_le (by linarith)
  have hk2 : 2 * c < (k : ℝ) + 1 := by
    rw [hk]
    exact Nat.lt_floor_add_one _
  have hk18 : k < 18 := by
    have : (k : ℝ) < 18 := by linarith
    exact_mod_cast this
  by_cases hS2 : 3 * ((k : ℝ) + 1) / 2 + 3 < b
  · exact le_trans (cj_sup_S2 a b c hc (by linarith)) (by norm_num)
  push_neg at hS2
  by_cases hS3 : 9 * ((k : ℝ) + 1) / 2 + 17 / 2 < |a|
  · exact le_trans (cj_sup_S3 a b c hb hc (by linarith)) (by norm_num)
  push_neg at hS3
  obtain ⟨ha1, ha2⟩ := abs_le.mp hS3
  clear hk
  interval_cases k
  all_goals push_cast at hk1 hk2 hS2 ha1 ha2
  all_goals first
    | (refine cjq_of_box cj_sup_slab_00 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_01 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_02 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_03 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_04 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_05 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_06 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_07 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_08 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_09 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_10 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_11 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_12 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_13 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_14 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_15 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_16 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)
    | (refine cjq_of_box cj_sup_slab_17 hV ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith)

end GwPaper.Cr
