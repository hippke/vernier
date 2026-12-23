-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenDefs
import GwExponent.Algebra.DetExist

/-!
# The premise of the determinant bound is satisfiable (package `TenNonvac`)

For `a > 1/2` and all large `m` (`h = hPow a m = (log n)^a`), and every `0 < c ≤ 1`, `K ≥ 4`, the hypotheses of
`det_sum_lower_chirp` hold for one `1 × 1` determinant (`T = {()}`, one row, class `univ`, `k0 = |CIdx m|`, `N0 = 1`)
whose entry is the spread detector of `spread_detector_exists` (DetExist). So the headline is not vacuous. (With
`k0 = |CIdx m|` its conclusion is weak; for small `k0, j, q` the conclusion is a genuine restriction: e.g. `q = j = k0 = 1`
says no linear statistic is spread once `729 Cbox8 h¹⁶/m⁶ < 9 log(1 + c²/16)⁸/(16K)`.)
Source: vacuity check required by the design rules.

Proof plan. `obtain ⟨N0, hN0⟩ := spread_detector_exists ha`; for `m ≥ N0` and `c, K` get `f` with `0 < nullVar f` and
`IsSpread … f c K`. Take `F () 0 0 = f`, `C () 0 = univ`, `p = f`.
* Disjointness: `Set.pairwise_disjoint` on a subsingleton (`Set.Subsingleton.pairwiseDisjoint`, `Fin 1` is a
  subsingleton: `Subsingleton.elim`).
* `DepOn univ f`: `x = x'` (`funext`, all coordinates agree), `congrArg`.
* `DegLe (card) f`: `Finset.card_le_univ`.
* `detFun (F ()) x = f x`: `Matrix.det_unique` (or `Matrix.det_fin_one`), `Matrix.of_apply`; `Finset.sum_singleton`.
* `0 < nullVar p`, root constant `≤ 1 · √(nullVar p)` (equality, `Finset.sum_singleton`, `one_mul`), spread: from `f`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem ten_det_nonvacuous {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ c K : ℝ, 0 < c → c ≤ 1 → 4 ≤ K →
      ∃ (F : Unit → Fin 1 → Fin 1 → (CIdx m → Bool) → ℝ) (C : Unit → Fin 1 → Finset (CIdx m))
        (p : (CIdx m → Bool) → ℝ),
        ((univ : Finset (Fin 1)) : Set (Fin 1)).PairwiseDisjoint (C ()) ∧
        (∀ r c', DepOn (C () r) (F () r c')) ∧
        (∀ r c', DegLe (Fintype.card (CIdx m)) (F () r c')) ∧
        (∀ x, p x = ∑ t ∈ ({()} : Finset Unit), detFun (F t) x) ∧
        0 < nullVar p ∧
        ∑ t ∈ ({()} : Finset Unit), Real.sqrt (nullVar (detFun (F t))) ≤ 1 * Real.sqrt (nullVar p) ∧
        IsSpread (chirpMean m (hPow a m)) p c K := by
  obtain ⟨N0, hN0⟩ := spread_detector_exists ha
  refine ⟨N0, fun m hm c K hc hc1 hK => ?_⟩
  obtain ⟨f, hnull, hsp⟩ := hN0 m hm c K hc1 hK
  have hdet : detFun (fun (_ : Fin 1) (_ : Fin 1) => f) = f := by
    funext x
    simp [detFun, Matrix.det_unique]
  refine ⟨fun _ _ _ => f, fun _ _ => univ, f, ?_, ?_, ?_, ?_, hnull, ?_, hsp⟩
  · intro i _ j _ hij
    exact absurd (Subsingleton.elim i j) hij
  · intro r c'
    exact fun x x' h => congrArg f (funext fun i => h i (Finset.mem_univ i))
  · intro r c'
    exact fun S _ => Finset.card_le_univ S
  · intro x
    simp [detFun, Matrix.det_unique]
  · simp only [Finset.sum_singleton]
    rw [hdet, one_mul]

end GwExponent.Algebra
