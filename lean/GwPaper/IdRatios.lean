-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IdDepths

/-!
# IdRatios (sub-part Id, group Ik): the ratio statements of Sect. 2.1 line 112 from the brackets

Same statements as `id_ratio_*` of `IdMain` (proved there by `exact idr_…`).
* `id_ratio_of_brackets`: `alo ≤ a ≤ ahi`, `blo ≤ b ≤ bhi`, `0 < blo`, `0 ≤ alo` give `alo/bhi ≤ a/b ≤ ahi/blo`.
* Instances (bracket ends from `IdDepths`; exact rational ratio ranges, checked):
  `D50/D90 ∈ [22685/100 / (1453/10), 227 / (7263/50)] = [1.56125, 1.56272] ⊆ [1.56, 1.565]`;
  `D95/D90 ∈ [1371/10 / (1453/10), 1372/10 / (7263/50)] = [0.94357, 0.94451] ⊆ [0.94, 0.945]`;
  `D90(10%)/D90(1%) ∈ [14815/100 / (1453/10), 14825/100 / (7263/50)] = [1.01961, 1.02058] ⊆ [1.015, 1.025]`;
  `D90(1%)/D90(0.1%) ∈ [7263/50 / (1426/10), 1453/10 / (1425/10)] = [1.01865, 1.01965] ⊆ [1.015, 1.025]`.

## Proof plan
* generic (tested): `have hb0 : 0 < b := hblo.trans_le hb.1`;
  `exact ⟨div_le_div₀ (halo.trans ha.1) ha.1 hb0 hb.2, div_le_div₀ (halo.trans (ha.1.trans ha.2)) ha.2 hblo hb.1⟩`.
* instance (`idr_ratio_D50`, tested): `obtain ⟨h1, h2⟩ := id_ratio_of_brackets idd_D50 idd_D90 (by norm_num) (by norm_num)`;
  `exact ⟨le_trans (by norm_num) h1, le_trans h2 (by norm_num)⟩`.
-/

open Real

noncomputable section

namespace GwPaper.Ik

/-- Ratio bounds from two brackets. -/
theorem id_ratio_of_brackets {a b alo ahi blo bhi : ℝ} (ha : alo ≤ a ∧ a ≤ ahi) (hb : blo ≤ b ∧ b ≤ bhi)
    (hblo : 0 < blo) (halo : 0 ≤ alo) : alo / bhi ≤ a / b ∧ a / b ≤ ahi / blo := by
  have hb0 : 0 < b := hblo.trans_le hb.1
  exact ⟨div_le_div₀ (halo.trans ha.1) ha.1 hb0 hb.2, div_le_div₀ (halo.trans (ha.1.trans ha.2)) ha.2 hblo hb.1⟩

/-- `1.56 ≤ D50/D90 ≤ 1.565` (size `1%`). -/
theorem idr_ratio_D50 :
    (156 / 100 : ℝ) ≤ maxDepth nCells (1 / 100) (1 / 2) / maxDepth nCells (1 / 100) (9 / 10) ∧
      maxDepth nCells (1 / 100) (1 / 2) / maxDepth nCells (1 / 100) (9 / 10) ≤ 1565 / 1000 := by
  obtain ⟨h1, h2⟩ := id_ratio_of_brackets idd_D50 idd_D90 (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) h1, le_trans h2 (by norm_num)⟩

/-- `0.94 ≤ D95/D90 ≤ 0.945` (size `1%`). -/
theorem idr_ratio_D95 :
    (94 / 100 : ℝ) ≤ maxDepth nCells (1 / 100) (19 / 20) / maxDepth nCells (1 / 100) (9 / 10) ∧
      maxDepth nCells (1 / 100) (19 / 20) / maxDepth nCells (1 / 100) (9 / 10) ≤ 945 / 1000 := by
  obtain ⟨h1, h2⟩ := id_ratio_of_brackets idd_D95 idd_D90 (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) h1, le_trans h2 (by norm_num)⟩

/-- `1.015 ≤ D90(10%)/D90(1%) ≤ 1.025`. -/
theorem idr_ratio_decade_up :
    (1015 / 1000 : ℝ) ≤ maxDepth nCells (1 / 10) (9 / 10) / maxDepth nCells (1 / 100) (9 / 10) ∧
      maxDepth nCells (1 / 10) (9 / 10) / maxDepth nCells (1 / 100) (9 / 10) ≤ 1025 / 1000 := by
  obtain ⟨h1, h2⟩ := id_ratio_of_brackets idd_D90a1 idd_D90 (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) h1, le_trans h2 (by norm_num)⟩

/-- `1.015 ≤ D90(1%)/D90(0.1%) ≤ 1.025`. -/
theorem idr_ratio_decade_down :
    (1015 / 1000 : ℝ) ≤ maxDepth nCells (1 / 100) (9 / 10) / maxDepth nCells (1 / 1000) (9 / 10) ∧
      maxDepth nCells (1 / 100) (9 / 10) / maxDepth nCells (1 / 1000) (9 / 10) ≤ 1025 / 1000 := by
  obtain ⟨h1, h2⟩ := id_ratio_of_brackets idd_D90 idd_D90a3 (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) h1, le_trans h2 (by norm_num)⟩

end GwPaper.Ik
