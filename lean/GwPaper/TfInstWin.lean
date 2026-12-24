-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfInstDet
import GwPaper.TbMain
import GwPaper.TcMain

/-!
# Tf package `TfInstWin` (instance: the child window contains the rule-template differences, `hW`)

Statement: for `a, b` in the rule cell (`⊆ truncOct`), `tfA0 a - tfA1 b ∈ tfWin`, i.e. in stage-1 c-space
`K a - b` lies in the outer Minkowski ellipsoid `tfE` of the parent cell image `K · truncOct ⊆ E((5/4) K Kᵀ)` and the
child cell `truncOct ⊆ E((5/4) I)` (`K = tfA1⁻¹ tfA0`).

Proof plan (~60 lines). `intro a ha b hb c`; `unfold tfWin`; the c-space point is `tfA1⁻¹ *ᵥ (tfA0 *ᵥ a - tfA1 *ᵥ b)`;
`GwPaper.tc_minkowski_window tfA0 tfA1 ((5/4 : ℝ) • (tfK * tfK.transpose)) (tf_det_ne 1) (hAc) tfT (by norm_num [tfT])
a b (hsub ha) (hsub hb) c` (file `GwPaper/TcEllCover.lean`, Tc helper made for this use) with `hAc` from `tf_K_eq`
(`rw [tf_K_eq]`: equality); the right side is `qform tfE c` by `unfold tfE` (`rfl`). If the helper is unavailable:
`(⟨c, K a⟩)² = (⟨Kᵀ c, a⟩)² ≤ |Kᵀc|² |a|²` (Cauchy-Schwarz, `inner_mul_le_norm_mul_norm` on `EuclideanSpace` or
`Finset.inner_mul_le_norm_mul_norm`), `|a|² ≤ 5/4` (`tb_truncOct_sqn`), and `tc_ellipsoid_sum` with `t = tfT`.
-/

open Matrix

namespace GwPaper.Ct

theorem tf_hW (F : Set (Fin 3 → ℝ)) (hsub : F ⊆ truncOct) :
    ∀ a ∈ F, ∀ b ∈ F, tfA0 *ᵥ a - tfA1 *ᵥ b ∈ tfWin := by
  intro a ha b hb c
  have hdet : tfA1.det ≠ 0 := tf_det_ne 1
  have hAc : ∀ a : Fin 3 → ℝ, qform ((5 / 4 : ℝ) • ((tfA1⁻¹ * tfA0) * (tfA1⁻¹ * tfA0).transpose)) a
      ≤ qform ((5 / 4 : ℝ) • (tfK * tfK.transpose)) a := by
    intro x
    rw [tf_K_eq]
  have h := tc_minkowski_window tfA0 tfA1 ((5 / 4 : ℝ) • (tfK * tfK.transpose)) hdet hAc tfT
    (by norm_num [tfT]) a b (hsub ha) (hsub hb) c
  exact h

end GwPaper.Ct
