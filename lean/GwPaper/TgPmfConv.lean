-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: convolution of level laws is the discrete convolution of the pmfs

Sub-part Tg (group Ct), package `TgPmfConv`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S7 (ii)-(iii) ("in certification by direct convolution of nonnegative arrays").

## Statement
`convN (l.map (levelMeasure Lv)) = levelMeasure Lv (pmfConv l)` for `Lv > 0`, and
`∫⁻ g d(levelMeasure Lv p) = Σ' q, p q · g(q/Lv)`.

## Proof plan
* integral: `MeasureTheory.lintegral_sum_measure`, `lintegral_smul_measure`, `lintegral_dirac`.
* convolution: induction on `l`. Base: `levelMeasure Lv (pmfConv [])` is `dirac 0` (all terms vanish but `q = 0`:
  `Measure.sum` of `ite` with `tsum_ite_eq`-style `Measure.sum_ite_eq`/`Measure.ext` on measurable sets,
  `ENNReal.tsum_eq_single`). Step: `Measure.conv` is bilinear over `Measure.sum` and `•` (`Measure.prod_sum`,
  `Measure.map_sum`, `Measure.sum_prod`, `Measure.prod_smul_left/right`), `Measure.dirac_prod_dirac`,
  `Measure.map_dirac measurable_add`: `δ(i/Lv) ∗ δ(j/Lv) = δ((i+j)/Lv)` (`add_div`, `Nat.cast_add`); regroup the
  double sum by `T = i + j` (`ENNReal.tsum_prod`-type reindexing `Finset.Nat.antidiagonal`,
  `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`, `ENNReal.tsum_sigma'`). Compare on measurable sets via
  `Measure.ext` and `Measure.sum_apply`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_lintegral_level (Lv : ℕ) (p : ℕ → ℝ≥0∞) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂(levelMeasure Lv p) = ∑' q, p q * g ((q : ℝ) / Lv) := by
  unfold levelMeasure
  rw [lintegral_sum_measure]
  refine tsum_congr fun q => ?_
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

/-- Reindexing of a double sum along the antidiagonal. -/
private theorem tgpc_double_sum (h : ℕ × ℕ → ℝ≥0∞) :
    ∑' i, ∑' j, h (i, j) = ∑' n, ∑ k ∈ Finset.range (n + 1), h (k, n - k) := by
  rw [← ENNReal.tsum_prod (f := fun i j => h (i, j))]
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq (fun x : ℕ × ℕ => h x)]
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_coe_sort, tsum_fintype]
  rfl

private theorem tgpc_conv (Lv : ℕ) (p r : ℕ → ℝ≥0∞) :
    Measure.conv (levelMeasure Lv p) (levelMeasure Lv r)
      = levelMeasure Lv (fun T => ∑ i ∈ Finset.range (T + 1), p i * r (T - i)) := by
  have hs : SFinite (levelMeasure Lv r) := by unfold levelMeasure; infer_instance
  refine Measure.ext fun s hs' => ?_
  rw [← lintegral_indicator_one hs', ← lintegral_indicator_one hs']
  rw [Measure.lintegral_conv (by fun_prop)]
  rw [tg_lintegral_level, tg_lintegral_level]
  generalize s.indicator (1 : ℝ → ℝ≥0∞) = f
  simp_rw [tg_lintegral_level, ← ENNReal.tsum_mul_left]
  rw [tgpc_double_sum (fun x => p x.1 * (r x.2 * f ((x.1 : ℝ) / Lv + (x.2 : ℝ) / Lv)))]
  refine tsum_congr fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have : (k : ℝ) / Lv + ((n - k : ℕ) : ℝ) / Lv = (n : ℝ) / Lv := by
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_cancel' hk']
  simp only [this, mul_assoc]

theorem tg_convN_level (Lv : ℕ) (hLv : 0 < Lv) (l : List (ℕ → ℝ≥0∞)) :
    convN (l.map (levelMeasure Lv)) = levelMeasure Lv (pmfConv l) := by
  induction l with
  | nil =>
    simp only [List.map_nil, convN, pmfConv]
    refine Measure.ext fun s hs => ?_
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    rw [lintegral_dirac, tg_lintegral_level]
    rw [tsum_eq_single 0]
    · simp
    · intro q hq
      simp [hq]
  | cons p l ih =>
    simp only [List.map_cons, convN, ih]
    rw [tgpc_conv]
    rfl

end GwPaper.Ct
