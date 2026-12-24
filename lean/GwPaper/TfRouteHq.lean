-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs
import GwReach.Design
import GwPaper.TdMain

/-!
# Tf package `TfRouteHq` (route, `hq` of `design_guarantee`)

Statement: under the null model `hnull` (every bank-superset statistic is central chi-square with `2 dk` dof under
`P0`), the H0 tail of every statistic at the executed threshold `P.x k ≥ xt k` is at most `chiSf (dk k - 1) (xt k)`
(second design: two thresholds, the TAIL threshold `xt k = x k (1 - guard)` below the executed one; Td's guard lemma).

Proof plan (~25 lines): `intro k hk u v hv`; the section `fun n => P.S k v (u, n)` is measurable:
`(hSm k v).comp measurable_prodMk_left` (Mathlib `measurable_prodMk_left : Measurable (Prod.mk u)`);
`exact td_tail_le_guard P0 _ hmeas (dk k - 1) (hnull k hk u v hv) (xt k) (P.x k) (hxt k) (hPx k)`
(the set `{n | P.x k ≤ P.S k v (u, n)}` is literally `{ω | x' ≤ S ω}`).
-/

open MeasureTheory PruneTree
open scoped ENNReal

namespace GwPaper.Ct

theorem tf_hq {U N : Type*} [MeasurableSpace U] [MeasurableSpace N]
    (P : RSearch (U × N) (Fin 3 → ℝ)) (K : ℕ) (P0 : Measure N) [IsProbabilityMeasure P0]
    (B : ℕ → U → Finset (Fin 3 → ℝ)) (dk : ℕ → ℕ) (xt : ℕ → ℝ) (hxt : ∀ k, 0 ≤ xt k)
    (hPx : ∀ k, xt k ≤ P.x k)
    (hnull : ∀ k ≤ K, ∀ u, ∀ v ∈ B k u, P0.map (fun n => P.S k v (u, n)) = GwQ1.chi2 (dk k - 1))
    (hSm : ∀ k v, Measurable (P.S k v)) :
    ∀ k ≤ K, ∀ u, ∀ v ∈ B k u,
      P0 {n | P.x k ≤ P.S k v (u, n)} ≤ ENNReal.ofReal (GwQ1.chiSf (dk k - 1) (xt k)) := by
  intro k hk u v hv
  have hmeas : Measurable (fun n => P.S k v (u, n)) := (hSm k v).comp measurable_prodMk_left
  exact td_tail_le_guard P0 _ hmeas (dk k - 1) (hnull k hk u v hv) (xt k) (P.x k) (hxt k) (hPx k)

end GwPaper.Ct
