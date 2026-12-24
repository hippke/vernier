-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Ia (group Ik), package `IaBins`: upper Riemann sum of a lintegral over `K` uniform bins of `[0,1]`

(floor arithmetic, `lintegral_mono_set`, `lintegral_biUnion_finset`-type bound, `Real.volume_Icc`).

Generic lemma used for the orientation bins of the population bound (paper Sect. 4.1, finite set of orientation
nodes): if `f ≤ ofReal (b k)` on the closed bin `[k/K, (k+1)/K]` and `b k ≥ 0`, then
`∫⁻_{[0,1]} f ≤ ofReal ((Σ_k b k)/K)`. No measurability of `f` is needed.

## Statements
* `ia_mem_bin`: every `c ∈ [0,1]` lies in some bin `k < K`.
* `ia_Icc_subset_bins`: `[0,1] ⊆ ⋃_{k ∈ range K} [k/K, (k+1)/K]`.
* `ia_volume_bin`: `volume [k/K, (k+1)/K] = ofReal (1/K)`.
* `ia_lintegral_Icc_le_bins`: the Riemann bound.

## Proof plan
* `ia_mem_bin`: `by_cases h1 : c = 1`: then `k = K - 1` (`Nat.sub_lt hK one_pos`; bounds by `Nat.cast_sub`,
  `div_le_one`, `field_simp`). Else `c < 1`, take `k = ⌊c * K⌋₊`: `k ≤ c * K` (`Nat.floor_le`, `c * K ≥ 0`),
  `c * K < k + 1` (`Nat.lt_floor_add_one`), `k < K` (`Nat.floor_lt` + `c * K < K` from `mul_lt_of_lt_one_left`);
  convert with `div_le_iff₀`, `le_div_iff₀` (`(K:ℝ) > 0` from `Nat.cast_pos.2 hK`).
* `ia_Icc_subset_bins`: `intro c hc; obtain ⟨k, hk, hck⟩ := ia_mem_bin hK hc;
  exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, hck⟩`.
* `ia_volume_bin`: `rw [Real.volume_Icc]; congr 1; field_simp; ring`.
* `ia_lintegral_Icc_le_bins`:
  1. `lintegral_mono_set (ia_Icc_subset_bins hK)`: `∫⁻ in Icc 0 1 ≤ ∫⁻ in ⋃ k ∈ range K, bin k`.
  2. finite-union bound `∫⁻ in ⋃ k ∈ s, t k, f ≤ Σ_{k ∈ s} ∫⁻ in t k, f`: induction on `s`
     (`Finset.induction_on`; `Set.biUnion_insert`, `lintegral_union_le`, `Finset.sum_insert`, `add_le_add`), or
     `Measure.restrict_biUnion_finset_le`-style; holds for arbitrary `f` (`lintegral_union_le` has no hypotheses).
  3. each bin: `setLIntegral_mono measurable_const (hf k hk)` then `setLIntegral_const`, `ia_volume_bin`:
     `∫⁻ in bin k, f ≤ ofReal (b k) * ofReal (1/K)`.
  4. `Σ_k ofReal (b k) * ofReal (1/K) = ofReal ((Σ b k)/K)`: `← ENNReal.ofReal_mul (hb0 k hk)`,
     `← ENNReal.ofReal_sum_of_nonneg`, `Finset.sum_div`, `div_eq_mul_one_div` (`Finset.sum_congr` with
     `Finset.mem_range`).
-/

open MeasureTheory Real Finset
open scoped ENNReal

noncomputable section

namespace GwPaper.Ik

theorem ia_mem_bin {K : ℕ} (hK : 0 < K) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < K, c ∈ Set.Icc ((k : ℝ) / K) (((k : ℝ) + 1) / K) := by
  obtain ⟨hc0, hc1⟩ := hc
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK
  by_cases h1 : c = 1
  · have hk : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    refine ⟨K - 1, by omega, Set.mem_Icc.2 ⟨?_, ?_⟩⟩
    · rw [hk, h1, div_le_one hKr]
      linarith
    · rw [hk, h1, sub_add_cancel, div_self hKr.ne']
  · have hlt1 : c < 1 := lt_of_le_of_ne hc1 h1
    have hcK : 0 ≤ c * K := mul_nonneg hc0 hKr.le
    have hfl : ((⌊c * K⌋₊ : ℕ) : ℝ) ≤ c * K := Nat.floor_le hcK
    have hlt : c * K < ((⌊c * K⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (c * K)
    have hkK : ⌊c * K⌋₊ < K := by
      rw [Nat.floor_lt hcK]
      exact mul_lt_of_lt_one_left hKr hlt1
    refine ⟨⌊c * K⌋₊, hkK, Set.mem_Icc.2 ⟨?_, ?_⟩⟩
    · rw [div_le_iff₀ hKr]
      exact hfl
    · rw [le_div_iff₀ hKr]
      exact hlt.le

theorem ia_Icc_subset_bins {K : ℕ} (hK : 0 < K) :
    Set.Icc (0 : ℝ) 1 ⊆ ⋃ k ∈ range K, Set.Icc ((k : ℝ) / K) (((k : ℝ) + 1) / K) := by
  intro c hc
  obtain ⟨k, hk, hck⟩ := ia_mem_bin hK hc
  exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, hck⟩

theorem ia_volume_bin {K : ℕ} (hK : 0 < K) (k : ℕ) :
    volume (Set.Icc ((k : ℝ) / K) (((k : ℝ) + 1) / K)) = ENNReal.ofReal (1 / K) := by
  rw [Real.volume_Icc]
  congr 1
  ring

/-- Finite union bound for lintegrals over a finite family of sets (arbitrary `f`). -/
theorem ia_lintegral_biUnion_le (f : ℝ → ℝ≥0∞) (t : ℕ → Set ℝ) (s : Finset ℕ) :
    ∫⁻ c in ⋃ k ∈ s, t k, f c ≤ ∑ k ∈ s, ∫⁻ c in t k, f c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

theorem ia_lintegral_Icc_le_bins {K : ℕ} (hK : 0 < K) (f : ℝ → ℝ≥0∞) (b : ℕ → ℝ)
    (hb0 : ∀ k < K, 0 ≤ b k)
    (hf : ∀ k < K, ∀ c ∈ Set.Icc ((k : ℝ) / K) (((k : ℝ) + 1) / K), f c ≤ ENNReal.ofReal (b k)) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, f c ≤ ENNReal.ofReal ((∑ k ∈ range K, b k) / K) := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK
  calc ∫⁻ c in Set.Icc (0 : ℝ) 1, f c
      ≤ ∫⁻ c in ⋃ k ∈ range K, Set.Icc ((k : ℝ) / K) (((k : ℝ) + 1) / K), f c :=
        lintegral_mono_set (ia_Icc_subset_bins hK)
    _ ≤ ∑ k ∈ range K, ∫⁻ c in Set.Icc ((k : ℝ) / K) (((k : ℝ) + 1) / K), f c :=
        ia_lintegral_biUnion_le _ _ _
    _ ≤ ∑ k ∈ range K, ENNReal.ofReal (b k) * ENNReal.ofReal (1 / K) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkK : k < K := Finset.mem_range.1 hk
        calc ∫⁻ c in Set.Icc ((k : ℝ) / K) (((k : ℝ) + 1) / K), f c
            ≤ ∫⁻ c in Set.Icc ((k : ℝ) / K) (((k : ℝ) + 1) / K), ENNReal.ofReal (b k) :=
              setLIntegral_mono measurable_const (fun c hc => hf k hkK c hc)
          _ = ENNReal.ofReal (b k) * volume (Set.Icc ((k : ℝ) / K) (((k : ℝ) + 1) / K)) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal (b k) * ENNReal.ofReal (1 / K) := by
              rw [ia_volume_bin hK k]
    _ = ∑ k ∈ range K, ENNReal.ofReal (b k * (1 / K)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        exact (ENNReal.ofReal_mul (hb0 k (Finset.mem_range.1 hk))).symm
    _ = ENNReal.ofReal (∑ k ∈ range K, b k * (1 / K)) := by
        refine (ENNReal.ofReal_sum_of_nonneg fun k hk => ?_).symm
        exact mul_nonneg (hb0 k (Finset.mem_range.1 hk)) (by positivity)
    _ = ENNReal.ofReal ((∑ k ∈ range K, b k) / K) := by
        congr 1
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => mul_one_div _ _

end GwPaper.Ik
