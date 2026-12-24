-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdBetaMono
import GwPaper.TdRiemann

/-!
# TdLadder: the ladder power from a finite left Riemann sum (the `hπ` hypothesis of `design_guarantee`)

Integrand `ladderInt ... c = 1 - Σ_{k ≤ K} ofReal (β_k(c))`, `β_k(c) = betaLat n (dk k) (x k) (L k) D c (amp k) (μ k) (σ k)`.
* `td_ladderInt_monoOn`: nondecreasing in `c ∈ [0,1]` (each `β_k` decreases, `td_betaLat_antitoneOn`);
* `td_ladderInt_eq`: `ladderInt ... c = ofReal (1 - Σ_k β_k(c))` (all `β_k ≥ 0`);
* `td_ladder_power_le`: the statement of `td_ladder_power` (`TdMain`).

Proof plan.
* `td_ladderInt_monoOn`: `intro a ha b hb hab; unfold ladderInt`; `tsub_le_tsub_left _ 1`; `Finset.sum_le_sum`;
  per `k`: `ENNReal.ofReal_le_ofReal (td_betaLat_antitoneOn n (dk k) (hdk k) (x k) (L k) D (amp k) (μ k) (σ k)
  (hx k) (hL k) ha hb hab)`.
* `td_ladderInt_eq`: `unfold ladderInt`; `rw [ENNReal.ofReal_sub 1 (Finset.sum_nonneg fun k _ => td_betaLat_nonneg ..),
  ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun k _ => td_betaLat_nonneg ..)]`.
* `td_ladder_power_le`: `refine hsum.trans ?_`; rewrite the summands: `Finset.sum_congr rfl fun i _ => by
  rw [← td_ladderInt_eq K n dk x L amp μ σ D _ hx hL]`; then
  `td_left_riemann_le (ladderInt K n dk x L amp μ σ D) (td_ladderInt_monoOn ...) nc hnc` — its right side is the goal
  (`ladderInt` unfolds to the integrand; `show` / `rfl`).

`td_ladder_power_le`, checked (compiles given the two other statements):
```
refine hsum.trans ?_
simp_rw [← td_ladderInt_eq K n dk x L amp μ σ D _ hx hL]
exact td_left_riemann_le _ (td_ladderInt_monoOn K n dk hdk x L amp μ σ D hx hL) nc hnc
```
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_ladderInt_monoOn (K n : ℕ) (dk : ℕ → ℕ) (hdk : ∀ k, 1 ≤ dk k) (x L amp μ σ : ℕ → ℝ) (D : ℝ)
    (hx : ∀ k, 0 ≤ x k) (hL : ∀ k, 0 ≤ L k) :
    MonotoneOn (ladderInt K n dk x L amp μ σ D) (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold ladderInt
  refine tsub_le_tsub_left ?_ 1
  exact Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal
    (td_betaLat_antitoneOn n (dk k) (hdk k) (x k) (L k) D (amp k) (μ k) (σ k) (hx k) (hL k) ha hb hab)

theorem td_ladderInt_eq (K n : ℕ) (dk : ℕ → ℕ) (x L amp μ σ : ℕ → ℝ) (D c : ℝ)
    (hx : ∀ k, 0 ≤ x k) (hL : ∀ k, 0 ≤ L k) :
    ladderInt K n dk x L amp μ σ D c = ENNReal.ofReal (1 - ∑ k ∈ range (K + 1),
        betaLat n (dk k) (x k) (L k) D c (amp k) (μ k) (σ k)) := by
  unfold ladderInt
  rw [ENNReal.ofReal_sub 1 (Finset.sum_nonneg fun k _ =>
      td_betaLat_nonneg n (dk k) (x k) (L k) D c (amp k) (μ k) (σ k) (hx k) (hL k)),
    ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun k _ =>
      td_betaLat_nonneg n (dk k) (x k) (L k) D c (amp k) (μ k) (σ k) (hx k) (hL k))]

theorem td_ladder_power_le (K n nc : ℕ) (hn : 1 ≤ n) (hnc : 1 ≤ nc) (dk : ℕ → ℕ) (hdk : ∀ k, 1 ≤ dk k)
    (x L amp μ σ : ℕ → ℝ) (D : ℝ) (hx : ∀ k, 0 ≤ x k) (hL : ∀ k, 0 ≤ L k) (π0 : ℝ≥0∞)
    (hsum : π0 ≤ ∑ i ∈ range nc, ENNReal.ofReal (1 - ∑ k ∈ range (K + 1),
        betaLat n (dk k) (x k) (L k) D ((i : ℝ) / nc) (amp k) (μ k) (σ k)) / nc) :
    π0 ≤ ∫⁻ c, (1 - ∑ k ∈ range (K + 1),
        ENNReal.ofReal (betaLat n (dk k) (x k) (L k) D c (amp k) (μ k) (σ k)))
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine hsum.trans ((le_of_eq ?_).trans
    (td_left_riemann_le _ (td_ladderInt_monoOn K n dk hdk x L amp μ σ D hx hL) nc hnc))
  exact Finset.sum_congr rfl fun i _ => by
    rw [td_ladderInt_eq K n dk x L amp μ σ D _ hx hL]

end GwPaper.Ct
