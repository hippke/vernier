-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# TcWindow: the generic window rule (package of sub-part Tc, group Ct)

Statement (`tc_window_aux`, restated as `tc_window` in `TcMain`): for two lattices `L0, L1 : ι →+ G` with fundamental
cells `F0, F1`, the rule templates `σ_j = u_j + L_j (cellIdx (θ - u_j))` of one source `θ` differ by
`σ_1 - σ_0 = cellRep₀ (θ - u0) - cellRep₁ (θ - u1) ∈ F0 - F1`, so every window `W ⊇ F0 - F1` contains `σ_1 - σ_0`,
for every source `θ` and every shift pair `(u0, u1)`.
Source: R8 §5.2 window rule (the R8 segment-law notes), `src/bank/children.c` header
(lineage paragraphs of `minkowski_ellipsoid`, `exact_cell`), the child-set notes.

Proof plan (10-20 lines):
1. `have h0 := GwReach.cellRep_mem hF0 (θ - u0)` and `have h1 := GwReach.cellRep_mem hF1 (θ - u1)`.
2. `have key : (u1 + L1 (cellIdx hF1 (θ - u1))) - (u0 + L0 (cellIdx hF0 (θ - u0)))
      = GwReach.cellRep hF0 (θ - u0) - GwReach.cellRep hF1 (θ - u1) := by unfold GwReach.cellRep; abel`.
3. `rw [key]; exact hW _ h0 _ h1`.
-/

namespace GwPaper.Ct

theorem tc_window_aux {ι G : Type*} [AddCommGroup ι] [AddCommGroup G] (L0 L1 : ι →+ G) (F0 F1 : Set G)
    (hF0 : GwReach.IsFundCell L0 F0) (hF1 : GwReach.IsFundCell L1 F1) (W : Set G)
    (hW : ∀ a ∈ F0, ∀ b ∈ F1, a - b ∈ W) (θ u0 u1 : G) :
    (u1 + L1 (GwReach.cellIdx hF1 (θ - u1))) - (u0 + L0 (GwReach.cellIdx hF0 (θ - u0))) ∈ W := by
  have h0 := GwReach.cellRep_mem hF0 (θ - u0)
  have h1 := GwReach.cellRep_mem hF1 (θ - u1)
  have key : (u1 + L1 (GwReach.cellIdx hF1 (θ - u1))) - (u0 + L0 (GwReach.cellIdx hF0 (θ - u0)))
      = GwReach.cellRep hF0 (θ - u0) - GwReach.cellRep hF1 (θ - u1) := by
    unfold GwReach.cellRep
    abel
  rw [key]
  exact hW _ h0 _ h1

end GwPaper.Ct
