-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdNcxCdf
import GwPaper.TdNcxMono

/-!
# TdBridge: from the laws of the stage statistics to the hypotheses `hq`, `hmiss` of `design_guarantee`

* `td_tail_eq_of_law` (= `td_tail_of_law`): `S ~ chi2 n` under `P0` ⟹ `P0 {x ≤ S} = ofReal (chiSf n x)`, `x ≥ 0`;
* `td_miss_le_of_law` (= `td_miss_of_law`): `S ~ ncxD d λ` under `Pθ`, `0 ≤ λlo ≤ λ` ⟹ `Pθ {S < x} ≤ ofReal (ncCdf d λlo x)`;
* threshold guard (`cert.py`, `THRESH_GUARD_CERT`): the executed threshold `x'` is only known up to rounding,
  `x (1 - g) ≤ x' ≤ x`. Tails are certified at the lower end, misses at the upper end:
  `td_tail_le_guard` (`x ≤ x'` ⟹ `P0 {x' ≤ S} ≤ ofReal (chiSf n x)`, used with `x = x(1-g)`) and
  `td_miss_le_guard` (`x' ≤ x` ⟹ `Pθ {S < x'} ≤ ofReal (ncCdf d λlo x)`, used with the plain `x`). This matches
  `cert.py` (`x_eff` for tails, plain `x` in `ncx2_cdf_table`); `P0`, `Pθ` need not be probability measures.

Proof plan.
* `td_tail_eq_of_law`: `{ω | x ≤ S ω} = S ⁻¹' Set.Ici x` (`rfl`/`Set.ext`), `← Measure.map_apply hS measurableSet_Ici`,
  `hlaw`, `td_chi2_Ici_eq n x hx`.
* `td_tail_le_guard`: `measure_mono` (`{x' ≤ S} ⊆ {x ≤ S}` by `le_trans hxx`), then `td_tail_eq_of_law ... hx`.
* `td_miss_le_of_law`: `{S < x} = S ⁻¹' Set.Iio x`, `← Measure.map_apply hS measurableSet_Iio`, `hlaw`,
  `td_ncxD_Iio_eq d lam x hx`, `ENNReal.ofReal_le_ofReal`, `td_ncCdf_antitoneOn d x hx hlo0 lam.2 hlo`
  (`Set.mem_Ici`).
* `td_miss_le_guard`: `measure_mono` (`{S < x'} ⊆ {S < x}` by `lt_of_lt_of_le · hxx`), then `td_miss_le_of_law`.
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_tail_eq_of_law {N : Type*} [MeasurableSpace N] (P0 : Measure N) (S : N → ℝ) (hS : Measurable S)
    (n : ℕ) (hlaw : P0.map S = GwQ1.chi2 n) (x : ℝ) (hx : 0 ≤ x) :
    P0 {ω | x ≤ S ω} = ENNReal.ofReal (GwQ1.chiSf n x) := by
  have hset : {ω | x ≤ S ω} = S ⁻¹' Set.Ici x := rfl
  rw [hset, ← Measure.map_apply hS measurableSet_Ici, hlaw, td_chi2_Ici_eq n x hx]

theorem td_tail_le_guard {N : Type*} [MeasurableSpace N] (P0 : Measure N) (S : N → ℝ) (hS : Measurable S)
    (n : ℕ) (hlaw : P0.map S = GwQ1.chi2 n) (x x' : ℝ) (hx : 0 ≤ x) (hxx : x ≤ x') :
    P0 {ω | x' ≤ S ω} ≤ ENNReal.ofReal (GwQ1.chiSf n x) := by
  calc P0 {ω | x' ≤ S ω} ≤ P0 {ω | x ≤ S ω} := measure_mono (fun ω hω => le_trans hxx hω)
    _ = ENNReal.ofReal (GwQ1.chiSf n x) := td_tail_eq_of_law P0 S hS n hlaw x hx

theorem td_miss_le_of_law {N : Type*} [MeasurableSpace N] (Pθ : Measure N) (S : N → ℝ) (hS : Measurable S)
    (d : ℕ) (hd : 1 ≤ d) (lam : ℝ≥0) (hlaw : Pθ.map S = ncxD d lam) (lamLo : ℝ) (hlo0 : 0 ≤ lamLo)
    (hlo : lamLo ≤ lam) (x : ℝ) (hx : 0 ≤ x) :
    Pθ {ω | S ω < x} ≤ ENNReal.ofReal (ncCdf d lamLo x) := by
  have hset : {ω | S ω < x} = S ⁻¹' Set.Iio x := rfl
  rw [hset, ← Measure.map_apply hS measurableSet_Iio, hlaw, td_ncxD_Iio_eq d lam x hx]
  apply ENNReal.ofReal_le_ofReal
  exact td_ncCdf_antitoneOn d x hx (Set.mem_Ici.2 hlo0) (Set.mem_Ici.2 lam.2) hlo

theorem td_miss_le_guard {N : Type*} [MeasurableSpace N] (Pθ : Measure N) (S : N → ℝ) (hS : Measurable S)
    (d : ℕ) (hd : 1 ≤ d) (lam : ℝ≥0) (hlaw : Pθ.map S = ncxD d lam) (lamLo : ℝ) (hlo0 : 0 ≤ lamLo)
    (hlo : lamLo ≤ lam) (x x' : ℝ) (hx : 0 ≤ x) (hxx : x' ≤ x) :
    Pθ {ω | S ω < x'} ≤ ENNReal.ofReal (ncCdf d lamLo x) := by
  calc Pθ {ω | S ω < x'} ≤ Pθ {ω | S ω < x} := measure_mono (fun ω hω => lt_of_lt_of_le hω hxx)
    _ ≤ ENNReal.ofReal (ncCdf d lamLo x) :=
        td_miss_le_of_law Pθ S hS d hd lam hlaw lamLo hlo0 hlo x hx

end GwPaper.Ct
