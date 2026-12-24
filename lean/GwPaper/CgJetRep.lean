-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgJetDeriv2

/-!
# CgJetRep: the Rice integrand at 0 is `cgJRice` of the jet

`cgRiceVal (cgField X ω) J u ε 0 = cgJRice J u ε (jetVec X ω)` for a C² path.

## Proof plan
`unfold cgRiceVal cgJRice`. Rewrite `fderiv ℝ (cgField X ω) 0 (faceTan J i) = cgJGrad (jetVec X ω) J i`
(`congrFun (cg_grad_jet hω J) i`, `cgGrad` unfolds by `rfl`), `cgHess (cgField X ω) J 0 = cgJHess ..` (`cg_hess_jet`),
`cgField X ω 0 = cgJVal ..` (`cg_field_val_jet`). After `simp only [..]` the two `if`s have the same condition; the
`Decidable` instances may differ syntactically: close with `split_ifs <;> rfl` / `by_cases h : _ <;> simp [h]`
(`if_pos`, `if_neg`) or `congr 1` + `Subsingleton.elim`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {X : Θ → Ω → V4}

theorem cg_riceVal_eq_jet {ω : Ω} (hω : ContDiff ℝ 2 (fun θ => X θ ω)) (J : Face) (u ε : ℝ) :
    cgRiceVal (cgField X ω) J u ε 0 = cgJRice J u ε (jetVec X ω) := by
  have hg : ∀ i : FreeIdx J, fderiv ℝ (cgField X ω) 0 (faceTan J i) = cgJGrad (jetVec X ω) J i :=
    fun i => congrFun (cg_grad_jet hω J) i
  classical
  unfold cgRiceVal cgJRice
  rw [cg_field_val_jet ω, cg_hess_jet hω J]
  refine if_congr ?_ rfl rfl
  simp only [hg]

end GwPaper.Cr
