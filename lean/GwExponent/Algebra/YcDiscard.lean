-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcCover
import GwExponent.Algebra.YcStrip

/-!
# Yc package `YcDiscard`: the discarded set has volume at most `1`

Statements (`η = ycEta T`):
* `yc_strip_subset`: `ycStrip k T w ⊆ ⋃_{(i,j), i ≠ j} {x ∈ cube : |x i - x j| < w}`.
* `yc_strip_volume`: `volume (ycStrip k T w) ≤ k² · 2w (2T)^{k-1}` for `T, w ≥ 0`.
* `yc_disc_subset`: `ycDisc k T ⊆ ycStrip k T (2Tη)` for `k ≥ 3`, `T ≥ 2`.
* `yc_disc_volume`: `volume (ycDisc k T) ≤ 1` for `3 ≤ k ≤ 5`, `T ≥ 2`
  (in fact `≤ 2k² η (2T)^k ≤ 1600 T^{-15} ≤ 1600/2¹⁵`).

Source: EXTENSION.md B2, last paragraph (input volume `O(T^k T^{-20})`).

Proof plan:
* `yc_strip_subset`: unfold `ycStrip`; for `x` with witnesses `i ≠ j`, `Set.mem_iUnion₂.2 ⟨(i, j), by simp [hij], ⟨hx, h⟩⟩`
  (`Finset.mem_filter`, `Finset.mem_univ`).
* `yc_strip_volume`: `measure_mono yc_strip_subset`, `measure_biUnion_finset_le`, each term by
  `yc_strip_pair_volume`; `Finset.sum_le_card_nsmul`; card of the filter `≤ card univ = k²`
  (`Finset.card_filter_le`, `Finset.card_univ`, `Fintype.card_prod`, `Fintype.card_fin`); `nsmul_eq_mul`,
  `ENNReal.ofReal_natCast`, `ENNReal.ofReal_mul`.
* `yc_disc_subset`: `x ∈ ycDisc` means `x ∈ cube` and `x ∉ ⋃ ycQ`; by contraposition of `yc_cover hk3 hT hx`,
  `x ∈ ycStrip k T (2Tη)` (`by_contra`, `Set.mem_diff`).
* `yc_disc_volume`: `measure_mono yc_disc_subset`, `yc_strip_volume` with `w = 2Tη` (`yc_eta_pos`): bound
  `k² · 2 · 2Tη · (2T)^{k-1} = 2k² η (2T)^k` (`pow_succ`, `Nat.sub_add_cancel`) `≤ 50 η (2T)^5` (`k ≤ 5`, `2T ≥ 1`,
  `pow_le_pow_right₀`) `= 1600 η T^5 ≤ 1600 T^{-15}` (`yc_eta_mul_pow_le`: `η T^20 ≤ 1`) `≤ 1600/32768 ≤ 1`
  (`T^15 ≥ 2^15`, `pow_le_pow_left₀`). Do it in `ℝ` and finish with `ENNReal.ofReal_le_one`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_strip_subset (k : ℕ) (T w : ℝ) :
    ycStrip k T w ⊆ ⋃ p ∈ (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)),
      {x : Fin k → ℝ | x ∈ yeCube k T ∧ |x p.1 - x p.2| < w} := by
  rintro x ⟨hx, i, j, hij, h⟩
  exact Set.mem_iUnion₂.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩, ⟨hx, h⟩⟩

theorem yc_strip_volume (k : ℕ) {T w : ℝ} (hT : 0 ≤ T) (hw : 0 ≤ w) :
    volume (ycStrip k T w) ≤ ENNReal.ofReal ((k : ℝ) ^ 2 * (2 * w * (2 * T) ^ (k - 1))) := by
  set S := Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2) with hS
  set c : ℝ := 2 * w * (2 * T) ^ (k - 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcard : (S.card : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : S.card ≤ k ^ 2 := by
      calc S.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
        _ = k ^ 2 := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    exact_mod_cast h1
  calc volume (ycStrip k T w)
      ≤ volume (⋃ p ∈ S, {x : Fin k → ℝ | x ∈ yeCube k T ∧ |x p.1 - x p.2| < w}) :=
        measure_mono (yc_strip_subset k T w)
    _ ≤ ∑ p ∈ S, volume {x : Fin k → ℝ | x ∈ yeCube k T ∧ |x p.1 - x p.2| < w} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ S, ENNReal.ofReal c := by
        apply Finset.sum_le_sum
        intro p hp
        exact yc_strip_pair_volume (Finset.mem_filter.1 hp).2 hT hw
    _ = ENNReal.ofReal ((S.card : ℝ) * c) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((k : ℝ) ^ 2 * c) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hc0)

theorem yc_disc_subset {k : ℕ} (hk3 : 3 ≤ k) {T : ℝ} (hT : 2 ≤ T) :
    ycDisc k T ⊆ ycStrip k T (2 * T * ycEta T) := by
  intro x hx
  have hx' : x ∈ yeCube k T ∧ x ∉ ⋃ c ∈ ycIdx k T, ycQ k T c := hx
  by_contra hns
  exact hx'.2 (yc_cover hk3 hT hx'.1 hns)

theorem yc_disc_volume {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) {T : ℝ} (hT : 2 ≤ T) :
    volume (ycDisc k T) ≤ 1 := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hη : 0 < ycEta T := yc_eta_pos T
  have hw : (0 : ℝ) ≤ 2 * T * ycEta T := by positivity
  refine (measure_mono (yc_disc_subset hk3 hT)).trans ((yc_strip_volume k hT0 hw).trans ?_)
  rw [ENNReal.ofReal_le_one]
  -- Real-number bound: k² · 2 · (2Tη) · (2T)^(k-1) ≤ 1600 η T⁵ ≤ 1.
  set η := ycEta T with hηdef
  have hT1 : (1 : ℝ) ≤ 2 * T := by linarith
  have hpow : (2 * T) ^ (k - 1) ≤ (2 * T) ^ 4 :=
    pow_le_pow_right₀ hT1 (by omega)
  have hk5' : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk2 : (k : ℝ) ^ 2 ≤ 25 := by nlinarith
  have hinner0 : 0 ≤ 2 * (2 * T * η) * (2 * T) ^ (k - 1) := by positivity
  have hstep1 : (k : ℝ) ^ 2 * (2 * (2 * T * η) * (2 * T) ^ (k - 1))
      ≤ 25 * (2 * (2 * T * η) * (2 * T) ^ 4) := by
    apply mul_le_mul hk2 _ hinner0 (by norm_num)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hηT : η * T ^ 20 ≤ 1 := yc_eta_mul_pow_le (by linarith)
  have hT15 : (2 : ℝ) ^ 15 ≤ T ^ 15 := pow_le_pow_left₀ (by norm_num) hT 15
  have hnn : 0 ≤ η * T ^ 5 := by positivity
  have hmul : η * T ^ 5 * 2 ^ 15 ≤ η * T ^ 5 * T ^ 15 :=
    mul_le_mul_of_nonneg_left hT15 hnn
  have hT20 : η * T ^ 5 * T ^ 15 = η * T ^ 20 := by ring
  have hsmall : η * T ^ 5 ≤ 1 / 32768 := by
    norm_num at hmul
    linarith
  have hexp : (25 : ℝ) * (2 * (2 * T * η) * (2 * T) ^ 4) = 1600 * (η * T ^ 5) := by ring
  nlinarith [hstep1, hexp, hsmall]

end GwExponent.Algebra
