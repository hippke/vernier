-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs
import GwPaper.TcMain

/-!
# Tf package `TfRouteChain` (route, `hc` of `design_guarantee`: lineage)

Statement: if every bank contains the rule template of every source of `Box` and every child map contains the next
stage's bank templates inside the window `W k ⊇ A_k F - A_{k+1} F`, the rule chain `k ↦ ruleT (A k) (O k) hF (sh k u) θ`
is a child chain in every outcome.

Proof plan (~60 lines). Preferred: `GwPaper.TcLineageBcc.tc_lineage_bcc` (Tc helper written for this use; its chain
is `ruleT` by `rfl`/`unfold ruleT`): `exact tc_lineage_bcc P K A hA O hF sh W hW θ (fun k hk u n => hbank θ θ.2 k hk u n)
hchild u n`. If that helper is not available, prove directly: `IsRChain` is `(∀ k ≤ K, σ k ω ∈ bank) ∧ (∀ k < K,
σ (k+1) ω ∈ ch k ω (σ k ω))`; the first part is `hbank`; for the second apply `hchild` with `p = ruleT_k`, `q = ruleT_{k+1}`
and show `q - p ∈ W k`: by `ruleT A O hF s θ = θ - A (ruleOff A O hF s θ)` (`unfold ruleT ruleOff GwReach.cellRep`;
`Matrix.mulVec_sub`, `Matrix.mulVec_mulVec`, `Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hA k))`,
`Matrix.one_mulVec`; abel), `q - p = A_k δ_k - A_{k+1} δ_{k+1}` with `δ ∈ F` (`GwReach.cellRep_mem`), then `hW`.
-/

open MeasureTheory PruneTree Matrix

namespace GwPaper.Ct

theorem tf_hc {U N : Type*} (P : RSearch (U × N) (Fin 3 → ℝ)) (K : ℕ) (Box : Set (Fin 3 → ℝ))
    (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ k, (A k).det ≠ 0) (O : ℕ → Fin 3 → ℝ)
    {F : Set (Fin 3 → ℝ)} (hF : GwReach.IsFundCell bccHom F) (sh : ℕ → U → Fin 3 → ℝ)
    (W : ℕ → Set (Fin 3 → ℝ))
    (hW : ∀ k < K, ∀ a ∈ F, ∀ b ∈ F, (A k).mulVec a - (A (k + 1)).mulVec b ∈ W k)
    (hbank : ∀ θ ∈ Box, ∀ k ≤ K, ∀ u n, ruleT (A k) (O k) hF (sh k u) θ ∈ P.bank k (u, n))
    (hchild : ∀ k < K, ∀ u n, ∀ p ∈ P.bank k (u, n), ∀ q ∈ P.bank (k + 1) (u, n), q - p ∈ W k →
      q ∈ P.ch k (u, n) p) :
    ∀ (θ : Box) u n, IsRChain P (fun k ω => ruleT (A k) (O k) hF (sh k ω.1) θ) K (u, n) := by
  intro θ u n
  exact tc_lineage_bcc P K A hA O hF sh W hW θ (fun k hk u n => hbank θ θ.2 k hk u n)
    hchild u n

end GwPaper.Ct
