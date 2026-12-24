-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcRuleT
import PruneTree.Random

/-!
# TcLineageBcc: lineage for A3* ladders in parameter space (package of sub-part Tc, group Ct)

Statement `tc_lineage_bcc`: the form of `tc_lineage` used by `TfMain.tf_route` (its `hc` input): stage banks
`θ' = O_k + A_k (bccHom N + s)` with one rule cell `F` of `bccHom`, shifts `sh k : U → ℝ³`; the rule template of `θ`
at stage `k` is `O_k + A_k (bccHom (cellIdx (A_k⁻¹(θ - O_k) - sh_k u)) + sh_k u)` (`TfMain.ruleT`). If the banks
contain the rule templates (`hbank`), every child map of a bank template `p` contains the next-stage bank templates `q`
with `q - p ∈ W k` (`hchild`, executor property) and `W k ⊇ A_k F - A_{k+1} F` (`hW`; for `minkowski_ellipsoid` from
`tc_minkowski_window`), then the rule chain is an `IsRChain` up to `K` in every outcome.

Proof plan (15-30 lines): `intro u n; refine ⟨fun k hk => hbank k hk u n, fun k hk => ?_⟩`; beta-reduce
(`simp only`); apply `hchild k hk u n _ (hbank k hk.le u n) _ (hbank (k+1) hk u n)`; the difference: rewrite both
templates with `tc_ruleT_eq (A _) (hA _) (O _) hF (sh _ u) θ` (`θ - A_{k+1} δ_{k+1} - (θ - A_k δ_k) =
A_k δ_k - A_{k+1} δ_{k+1}` by `abel`/`sub_sub_sub_cancel_left`) and apply
`hW k hk _ (GwReach.cellRep_mem hF _) _ (GwReach.cellRep_mem hF _)`.
-/

open PruneTree Matrix

namespace GwPaper.Ct

theorem tc_lineage_bcc {U N : Type*} (P : RSearch (U × N) (Fin 3 → ℝ)) (K : ℕ)
    (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ k, (A k).det ≠ 0) (O : ℕ → Fin 3 → ℝ)
    {F : Set (Fin 3 → ℝ)} (hF : GwReach.IsFundCell bccHom F) (sh : ℕ → U → Fin 3 → ℝ)
    (W : ℕ → Set (Fin 3 → ℝ))
    (hW : ∀ k < K, ∀ a ∈ F, ∀ b ∈ F, (A k).mulVec a - (A (k + 1)).mulVec b ∈ W k) (θ : Fin 3 → ℝ)
    (hbank : ∀ k ≤ K, ∀ u n,
      O k + A k *ᵥ (bccHom (GwReach.cellIdx hF ((A k)⁻¹ *ᵥ (θ - O k) - sh k u)) + sh k u) ∈ P.bank k (u, n))
    (hchild : ∀ k < K, ∀ u n, ∀ p ∈ P.bank k (u, n), ∀ q ∈ P.bank (k + 1) (u, n), q - p ∈ W k →
      q ∈ P.ch k (u, n) p) :
    ∀ u n, IsRChain P (fun k ω =>
      O k + A k *ᵥ (bccHom (GwReach.cellIdx hF ((A k)⁻¹ *ᵥ (θ - O k) - sh k ω.1)) + sh k ω.1)) K (u, n) := by
  intro u n
  refine ⟨fun k hk => hbank k hk u n, fun k hk => ?_⟩
  refine hchild k hk u n _ (hbank k hk.le u n) _ (hbank (k + 1) hk u n) ?_
  dsimp only
  rw [tc_ruleT_eq (A k) (hA k) (O k) hF (sh k u) θ,
    tc_ruleT_eq (A (k + 1)) (hA (k + 1)) (O (k + 1)) hF (sh (k + 1) u) θ]
  rw [sub_sub_sub_cancel_left]
  exact hW k hk _ (GwReach.cellRep_mem hF _) _ (GwReach.cellRep_mem hF _)

end GwPaper.Ct
