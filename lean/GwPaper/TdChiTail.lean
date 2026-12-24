-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdDefs

/-!
# TdChiTail: closed and open tails of the even-dof chi-square law `GwQ1.chi2 n` (`2n+2` dof)

Statements (all for `x ≥ 0`):
* `td_chiSf_le_one`: `chiSf n x ≤ 1`;
* `td_chi2_singleton`: `chi2 n {x} = 0` (the law has a density);
* `td_chi2_Ici_eq`: `chi2 n [x, ∞) = ofReal (chiSf n x)` (input of `td_chi2_Ici`, bridge `hq`);
* `td_chi2_Iio_eq`: `chi2 n (-∞, x) = ofReal (1 - chiSf n x)`.

Proof plan.
* `td_chiSf_le_one`: `GwQ1.chiSf_antitoneOn n (Set.mem_Ici.2 le_rfl) (show x ∈ Set.Ici 0 from hx) hx` gives
  `chiSf n x ≤ chiSf n 0`, and `GwQ1.chiSf_zero_right n : chiSf n 0 = 1` (same as in `GwQ1.summable_tail_terms`).
* `td_chi2_singleton`: `GwQ1.chi2 n = volume.withDensity _`; `withDensity_absolutelyContinuous volume _` applied to
  `Real.volume_singleton` (`unfold GwQ1.chi2; exact withDensity_absolutelyContinuous _ _ Real.volume_singleton`).
* `td_chi2_Ici_eq`: `Set.Ici x = insert x (Set.Ioi x)` (`Set.Ioi_insert`), `measure_union_le` / exact:
  `measure_union (Set.disjoint_singleton_left.2 (lt_irrefl x)) measurableSet_Ioi` after
  `Set.Ici x = {x} ∪ Set.Ioi x` (`(Set.Ioi_insert).symm`, `Set.insert_eq`), then `td_chi2_singleton`, `zero_add`,
  `GwQ1.chi2_Ioi n hx`. (Alternative: `measure_congr Set.Ioi_ae_eq_Ici` needs `NoAtoms`; avoid.)
* `td_chi2_Iio_eq`: `Set.Iio x = (Set.Ici x)ᶜ` (`Set.compl_Ici`), `prob_compl_eq_one_sub measurableSet_Ici`
  (instance `IsProbabilityMeasure (chi2 n)` from `GwQ1.Erlang`), `td_chi2_Ici_eq`, then
  `ENNReal.ofReal_sub 1 (GwQ1.chiSf_nonneg n hx)` and `ENNReal.ofReal_one`.
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_chiSf_le_one (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : GwQ1.chiSf n x ≤ 1 := by
  have h := GwQ1.chiSf_antitoneOn n (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  rw [GwQ1.chiSf_zero_right] at h
  exact h

theorem td_chi2_singleton (n : ℕ) (x : ℝ) : GwQ1.chi2 n {x} = 0 := by
  unfold GwQ1.chi2
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

theorem td_chi2_Ici_eq (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    GwQ1.chi2 n (Set.Ici x) = ENNReal.ofReal (GwQ1.chiSf n x) := by
  have hI : Set.Ici x = {x} ∪ Set.Ioi x := by
    rw [← Set.insert_eq, Set.insert_Ioi]
  rw [hI, measure_union (Set.disjoint_singleton_left.2 (fun h => lt_irrefl x h)) measurableSet_Ioi,
    td_chi2_singleton, zero_add, GwQ1.chi2_Ioi n hx]

theorem td_chi2_Iio_eq (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    GwQ1.chi2 n (Set.Iio x) = ENNReal.ofReal (1 - GwQ1.chiSf n x) := by
  rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici, td_chi2_Ici_eq n x hx,
    ENNReal.ofReal_sub 1 (GwQ1.chiSf_nonneg n hx), ENNReal.ofReal_one]

end GwPaper.Ct
