-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SdSumLemmas

/-!
# SpShadow

The shadow Sd certificate carries the same dual data.
Plan: `rfl`/`simp [SpCert.toSd, SpEdge.toSd, SdEdge.toEdgeQ, SpEdge.toEdgePhysQ, List.flatten_map]`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

private theorem sp_flatten_map_toSd (bs : List (List SpEdge)) :
    (bs.map (List.map SpEdge.toSd)).flatten = bs.flatten.map SpEdge.toSd := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons, List.flatten_cons, List.flatten_cons, ih, List.map_append]

theorem sp_toSd_edges (c : SpCert) : c.toSd.edges = c.edges.map SpEdge.toSd := by
  unfold SpCert.toSd SdCert.edges SpCert.edges
  exact sp_flatten_map_toSd c.bins

theorem sp_toSd_u (r : SpEdge) : r.toSd.toEdgeQ.u = r.toEdgePhysQ.u := by
  rfl

theorem sp_toSd_sAct (r : SpEdge) : r.toSd.toEdgeQ.sAct = r.toEdgePhysQ.sAct := by
  rfl

theorem sp_toSd_cF (r : SpEdge) : r.toSd.toEdgeQ.cF = r.toEdgePhysQ.cF := by
  rfl

theorem sp_toSd_fields (r : SpEdge) :
    r.toSd.a = r.a ∧ r.toSd.b = r.b ∧ r.toSd.i = r.i ∧ r.toSd.mbB = r.mbB ∧ r.toSd.wN = r.wN ∧ r.toSd.uN = r.uN ∧
      r.toSd.sZ = r.sZ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sp_toSd_dual (c : SpCert) :
    c.toSd.Dn = c.Dn ∧ c.toSd.Dd = c.Dd ∧ c.toSd.Cn = c.Cn ∧ c.toSd.mbs = c.mbs ∧ c.toSd.M = c.M ∧
      c.toSd.wCap = c.wCap ∧ c.toSd.wDen = c.wDen ∧ c.toSd.nuN = c.nuN ∧ c.toSd.UN = c.UN ∧
      c.toSd.DnegN = c.DnegN ∧ c.toSd.LN = c.LN ∧ c.toSd.LD = c.LD := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end GwPaper.Sp
