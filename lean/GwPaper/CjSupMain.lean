-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjSupQuarter
import GwPaper.CjSymm

/-!
# CjSupMain: `sup_{cdOut} ‖cdG‖ ≤ 43/50` (package) — proves Cd's frozen `cd_out_sup`

`cj_norm_G_quarter` moves `y` into the quarter `b, c ≥ 0` with the same `‖cdG‖` and `cdV`; write `y' = ![y' 0, y' 1,
y' 2]` (`funext`, `Fin.cases`) and apply `cj_sup_quarter`; `cdShat = 43/50` by `rfl`/`norm_num [cdShat]`.
Assembly of `GwPaper/CdOutSup.lean` (Cd's file; frozen statement unchanged): add `import GwPaper.CjSupMain` and
prove `cd_out_sup` by `exact cj_sup_main y hy`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_sup_main (y : Θ) (hy : y ∈ cdOut) : ‖cdG y‖ ≤ cdShat := by
  obtain ⟨y', h1, h2, hG, hV⟩ := cj_norm_G_quarter y
  have hy2 : cdRc ^ 2 < cdV y := hy
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, y' = ![a, b, c] :=
    ⟨y' 0, y' 1, y' 2, by funext i; fin_cases i <;> rfl⟩
  have hb : 0 ≤ b := by simpa using h1
  have hc : 0 ≤ c := by simpa using h2
  have hv : cdRc ^ 2 < cdV ![a, b, c] := by rw [hV]; exact hy2
  have key := cj_sup_quarter a b c hb hc hv
  rw [← hG]
  have hS : cdShat = 43 / 50 := rfl
  rw [hS]
  exact key

end GwPaper.Cr
