-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcWindow
import PruneTree.Random

/-!
# TcLineage: the rule chain is a child chain (package of sub-part Tc, group Ct)

Statement (`tc_lineage_aux`, restated as the headline `tc_lineage` in `TcMain`): stage lattices `L k`, rule cells
`F k`, shifts `sh k : U → G`; the rule template of source `θ` at stage `k` in outcome `ω = (u, n)` is
`σ k ω = sh k u + L k (cellIdx (θ - sh k u))`. If every bank contains the rule templates (`hbank`) and the child map of
every bank template `p` contains every next-stage bank template `q` with `q - p ∈ W k` (`hch`), where
`W k ⊇ F k - F (k+1)` (`hW`), then `σ` is an `IsRChain` up to `K` in every outcome.
Source: paper; `children.c` header; `PruneTree/Random.lean` (`IsRChain`).

Proof plan (15-25 lines):
`intro u n; refine ⟨fun k hk => hbank k hk u n, fun k hk => ?_⟩`; then `simp only` (beta-reduce the chain at
`(u, n)`: the first component is `u`), and
`exact hch k hk u n _ (hbank k hk.le u n) _ (hbank (k+1) hk u n)
   (tc_window_aux (L k) (L (k+1)) (F k) (F (k+1)) (hF k) (hF (k+1)) (W k) (hW k hk) θ (sh k u) (sh (k+1) u))`.
(`Nat.succ_le_of_lt hk` for `k + 1 ≤ K`.)
-/

open PruneTree

namespace GwPaper.Ct

theorem tc_lineage_aux {ι G : Type*} [AddCommGroup ι] [AddCommGroup G] {U N : Type*}
    (P : RSearch (U × N) G) (K : ℕ) (L : ℕ → ι →+ G) (F : ℕ → Set G)
    (hF : ∀ k, GwReach.IsFundCell (L k) (F k)) (sh : ℕ → U → G) (W : ℕ → Set G)
    (hW : ∀ k < K, ∀ a ∈ F k, ∀ b ∈ F (k + 1), a - b ∈ W k) (θ : G)
    (hbank : ∀ k ≤ K, ∀ u n, sh k u + L k (GwReach.cellIdx (hF k) (θ - sh k u)) ∈ P.bank k (u, n))
    (hch : ∀ k < K, ∀ u n, ∀ p ∈ P.bank k (u, n), ∀ q ∈ P.bank (k + 1) (u, n), q - p ∈ W k →
      q ∈ P.ch k (u, n) p) :
    ∀ u n, IsRChain P (fun k ω => sh k ω.1 + L k (GwReach.cellIdx (hF k) (θ - sh k ω.1))) K (u, n) := by
  intro u n
  refine ⟨fun k hk => hbank k hk u n, fun k hk => ?_⟩
  exact hch k hk u n _ (hbank k hk.le u n) _ (hbank (k + 1) (Nat.succ_le_of_lt hk) u n)
    (tc_window_aux (L k) (L (k + 1)) (F k) (F (k + 1)) (hF k) (hF (k + 1)) (W k) (hW k hk) θ
      (sh k u) (sh (k + 1) u))

end GwPaper.Ct
