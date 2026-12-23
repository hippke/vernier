-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdReach
import GwExponent.Algebra.XdBlocksDim
import GwExponent.Algebra.DbarChain
import GwExponent.Algebra.DbarFlow

/-!
# Xd: MSR Theorem D for Sr's actual closure (package `XdThmD`), no named hypothesis

Source: MSR.md sect. 3, Theorem D: for a matching-full `P_j` and EVERY admissible rule `δ`,
`∑_{k ∈ W_κ} dim U^δ([k]) / binom(j, k) ≥ 1`. Here `U^δ = srClosure δ b jhi (walshT f)` (part Sr), the rule is any
`δ` with `IsSrRule b jhi δ`, and `W_κ = dbarWin 8 b κ`. Compared with Dbar's `dbar_thmD`, the named hypotheses
`DbarChainOK` and `DbarClosureOK` are gone: the chain hypothesis is `xd_chainOK`, the transfer is `xd_transfer`, the
generator is `xd_wit_graph`, and the grading is replaced by the witness count `xd_blocks_le_dim` (no closure under
weight parts is needed).

Statement (`xd_thmD`). `1 ≤ b`, `IsSrRule b jhi δ`, `f` matching-full at degree `J` (`XdMatchFull e f`), `J ≤ jhi`,
`kLeaf b ≤ κ < J`. Then `J! ≤ ∑_{k ∈ dbarWin 8 b κ} dim (srClosure δ b jhi (walshT f) k) · k! (J-k)!`.

Proof plan (about 70 lines; copy of `dbar_thmD`).
* `nx := xdNx e b δ`, `hok := xd_chainOK e hb δ`; `cr σ := dbarCross nx κ J (dbarGraph σ)`.
* `hsub σ := dbarCross_sub nx 8 b (kLeaf b) κ hok hκ1 J (dbarGraph σ)`;
  `hW σ := dbarCross_mem_win nx 8 b (kLeaf b) κ hok hκ1 J (dbarGraph σ) (by rw [dbarGraph_card]; exact hκ2)
    (by rw [dbarGraph_card]; omega)`.
* `key := dbar_flow cr hsub (dbarWin 8 b κ) hW`; then `Finset.sum_le_sum` and `Nat.mul_le_mul_right`, and for each
  `k` apply `xd_blocks_le_dim k cr (univ.filter (fun σ => (cr σ).card = k))`: for `σ` in the filter,
  `xd_reach hb hδ hκ1 J (dbarGraph σ) (by rw [dbarGraph_card]; exact hJ)` applied to
  `xd_wit_graph δ b jhi hmf h8 hJ σ` (rewrite `(dbarGraph σ).card = J`, `dbarGraph_card`) gives
  `XdWit … (cr σ).card (cr σ)`; rewrite `(cr σ).card = k`. Here `h8 : 8 ≤ J` from `kLeaf b = 2b + 16 ≤ κ < J`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_thmD {δ : Finset ι → SrDatum ι} {b jhi κ : ℕ} (hb : 1 ≤ b) (hδ : IsSrRule b jhi δ)
    (e : DLet J ↪ ι) (f : (ι → Bool) → ℝ) (hmf : XdMatchFull e f) (hJ : J ≤ jhi)
    (hκ1 : kLeaf b ≤ κ) (hκ2 : κ < J) :
    J.factorial ≤ ∑ k ∈ dbarWin 8 b κ,
      Module.finrank ℝ (srClosure δ b jhi (walshT f) k) * (k.factorial * (J - k).factorial) := by
  -- the window needs `8 ≤ J`, since `kLeaf b = 2b + 16 ≤ κ < J`
  have h8 : 8 ≤ J := by
    unfold kLeaf at hκ1
    omega
  have hok := xd_chainOK e hb δ
  -- the crossing element of each permutation graph
  have hsub : ∀ σ : Equiv.Perm (Fin J),
      dbarCross (xdNx e b δ) κ J (dbarGraph σ) ⊆ dbarGraph σ := fun σ =>
    dbarCross_sub (xdNx e b δ) 8 b (kLeaf b) κ hok hκ1 J (dbarGraph σ)
  have hW : ∀ σ : Equiv.Perm (Fin J),
      (dbarCross (xdNx e b δ) κ J (dbarGraph σ)).card ∈ dbarWin 8 b κ := fun σ =>
    dbarCross_mem_win (xdNx e b δ) 8 b (kLeaf b) κ hok hκ1 J (dbarGraph σ)
      (by rw [dbarGraph_card]; exact hκ2) (by rw [dbarGraph_card]; omega)
  have key := dbar_flow (fun σ => dbarCross (xdNx e b δ) κ J (dbarGraph σ)) hsub
    (dbarWin 8 b κ) hW
  refine key.trans (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ ?_)
  -- the number of weights at size `k` is at most the dimension of the closure at size `k`
  apply xd_blocks_le_dim k (fun σ => dbarCross (xdNx e b δ) κ J (dbarGraph σ))
  intro σ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  -- the witness of the graph, carried to the crossing element at size `J`
  have hw0 : XdWit δ b jhi (walshT f) e (dbarGraph σ).card (dbarGraph σ) := by
    rw [dbarGraph_card]
    exact xd_wit_graph δ b jhi hmf h8 hJ σ
  have hr := xd_reach hb hδ hκ1 J (dbarGraph σ) (by rw [dbarGraph_card]; exact hJ) hw0
  rw [hσ] at hr
  exact hr

end GwExponent.Algebra
