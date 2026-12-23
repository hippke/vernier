-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrStrClosed
import GwExponent.Algebra.FrStrRule
import GwExponent.Algebra.SrBasic
import GwExponent.Algebra.StrML
import GwExponent.Algebra.TreeGate
import GwExponent.Algebra.NuWalshT

/-!
# Split rank at most the circuit size for structured circuits (package `FrStrRank`)

Source: BLOCKSYS.md sect. 3, Prop 3 (a): "If p is computed by a split-consistent syntactically multilinear circuit,
then sr(p) ≤ max_k dim V(k) ≤ s." (The recommended follow-up `SrStr` of the design report sect. 6.)

Statements (`C.size` counts all gates).
* `srDim_strRule_le`: `Structured C sp`, `b ≥ 8` ⇒ `srDim (strRule sp b) b jhi (walshT (cubeFn C)) ≤ C.size`.
* `srRank_le_size`: `Structured C sp`, `b ≥ 8` ⇒ `srRank b jhi (cubeFn C) ≤ C.size`.

Proof plan.
* `srDim_strRule_le`: generators: for `j ∈ Icc 8 jhi`, `walshT (cubeFn C) j = polTensor C j`
  (`(nu_polTensor_eq_walshT (out_ML hS) j).symm`, NuWalshT + StrML) and `polTensor_inSpan C (by omega : 2 ≤ j)`
  (TreeGate) gives `InSpanG (gateTen C j) _`, i.e. membership in `gateSpan C j` (`mem_gateSpan_iff`).
  `srClosure_le hQ (strRule_closed hS hb jhi)` gives `srClosure … k ≤ gateSpan C k` for all `k`.
  `unfold srDim; refine Finset.sup_le fun k _ => ?_`; `(Submodule.finrank_mono (hle k)).trans
  (finrank_gateSpan_le C k)`.
* `srRank_le_size`: `(srRank_le (cubeFn C) (strRule_adm hS.1 hb jhi)).trans (srDim_strRule_le hS hb jhi)`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem srDim_strRule_le {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b : ℕ} (hb : 8 ≤ b)
    (jhi : ℕ) : srDim (strRule sp b) b jhi (walshT (cubeFn C)) ≤ C.size := by
  have hML := out_ML hS
  -- the Walsh generators lie in the gate spans
  have hQ : ∀ j ∈ Icc 8 jhi, walshT (cubeFn C) j ∈ gateSpan C j := by
    intro j hj
    have h2 : 2 ≤ j := by have := (Finset.mem_Icc.1 hj).1; omega
    rw [← nu_polTensor_eq_walshT hML j, mem_gateSpan_iff]
    exact polTensor_inSpan C h2
  -- the closure lies in the gate spans, so its dimension is bounded by the gate count
  have hle := srClosure_le hQ (strRule_closed hS hb jhi)
  unfold srDim
  refine Finset.sup_le fun k _ => ?_
  exact (Submodule.finrank_mono (hle k)).trans (finrank_gateSpan_le C k)

theorem srRank_le_size {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b : ℕ} (hb : 8 ≤ b)
    (jhi : ℕ) : srRank b jhi (cubeFn C) ≤ C.size := by
  exact (srRank_le (cubeFn C) (strRule_adm hS.1 hb jhi)).trans (srDim_strRule_le hS hb jhi)

end GwExponent.Algebra
