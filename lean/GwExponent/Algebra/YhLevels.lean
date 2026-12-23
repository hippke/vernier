-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhHolder

/-!
# Yh package: summation over the levels

Level sets instead of mixed-norm interpolation (EXTENSION.md sect. C; plan item 4 of `YhMain.lean`). Generic statement on
`[-M, M]`: if `u < a 4^N` there and `∫_{E_j} u² ≤ B` on each level `E_j = yhLevel u M a j`, `j < N`, then
`∫ w u ≤ a ∫ w + N ‖w‖₂ B^{1/2}`.

* `yh_level_measurable`: `yhLevel u M a j` is measurable (`measurableSet_Icc`, `measurableSet_le`, `measurableSet_lt` with `hu`).
* `yh_levels`. Plan (about 120 lines):
  1. Cover: `Set.Icc (-M) M ⊆ {s | u s < a} ∪ ⋃_{j < N} yhLevel u M a j`. For `s` with `a ≤ u s < a 4^N` take the largest
     `j < N` with `a 4^j ≤ u s` (`Nat.find` on `fun k => u s < a * 4 ^ (k + 1)`, which holds at `k = N - 1`; `N ≥ 1` since
     `a ≤ u s < a 4^N` excludes `N = 0`).
  2. `∫_{Icc} w u ≤ ∫_{Icc ∩ {u < a}} w u + ∑_{j < N} ∫_{E_j} w u` (`lintegral_union_le`, `lintegral_biUnion_finset_le`
     or `measure_biUnion_finset_le` style for lintegrals: `lintegral_finset_sum_measure` with `Measure.restrict_biUnion_le`;
     simplest: `setLIntegral_mono_set` + `MeasureTheory.lintegral_iUnion_le` / `lintegral_union_le`).
  3. On `{u < a}`: `w u ≤ a w` (`setLIntegral_mono`, `mul_le_mul_left'`), so `≤ a ∫_{Icc} w` (`lintegral_const_mul`,
     `lintegral_mono_set`).
  4. On `E_j ⊆ Icc`: `yh_cs` on `volume.restrict E_j`: `∫_{E_j} w u ≤ (∫_{E_j} w²)^{1/2} (∫_{E_j} u²)^{1/2}
     ≤ (∫_{Icc} w²)^{1/2} B^{1/2}` (`lintegral_mono_set`, `ENNReal.rpow_le_rpow`; `u ^ (2:ℝ) = u ^ 2` by `ENNReal.rpow_two`).
  5. Sum of `N` equal bounds: `Finset.sum_const`, `Finset.card_range`, `nsmul_eq_mul`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yh_level_measurable (u : ℝ → ℝ≥0∞) (hu : Measurable u) (M : ℝ) (a : ℝ≥0∞) (j : ℕ) :
    MeasurableSet (yhLevel u M a j) := by
  unfold yhLevel
  have h1 : MeasurableSet {s : ℝ | a * 4 ^ j ≤ u s} := measurableSet_le measurable_const hu
  have h2 : MeasurableSet {s : ℝ | u s < a * 4 ^ (j + 1)} := measurableSet_lt hu measurable_const
  exact measurableSet_Icc.inter (h1.inter h2)

/-- Cover of `[-M, M]` by `{u < a}` and the `N` levels. -/
private lemma yh_levels_cover (u : ℝ → ℝ≥0∞) (M : ℝ) (a : ℝ≥0∞) (N : ℕ)
    (hsup : ∀ s ∈ Set.Icc (-M) M, u s < a * 4 ^ N) :
    Set.Icc (-M) M ⊆ (Set.Icc (-M) M ∩ {s | u s < a}) ∪ ⋃ j : Fin N, yhLevel u M a j := by
  intro s hs
  by_cases hlt : u s < a
  · exact Or.inl ⟨hs, hlt⟩
  right
  rw [not_lt] at hlt
  have hN := hsup s hs
  have hex : ∃ k, u s < a * 4 ^ (k + 1) := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at hN
      exact absurd hN (not_lt.mpr hlt)
    · exact ⟨N - 1, by rwa [Nat.sub_add_cancel h0]⟩
  classical
  set j := Nat.find hex with hj
  have hjP : u s < a * 4 ^ (j + 1) := Nat.find_spec hex
  have hjN : j < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at hN
      exact absurd hN (not_lt.mpr hlt)
    · have : j ≤ N - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel h0])
      omega
  have hlow : a * 4 ^ j ≤ u s := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; simpa using hlt
    · obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have : ¬ u s < a * 4 ^ (k + 1) := Nat.find_min hex (by omega)
      rw [hk]; exact not_lt.mp this
  exact Set.mem_iUnion.mpr ⟨⟨j, hjN⟩, hs, hlow, hjP⟩

/-- Corrected form of `yh_levels` (the frozen statement parses `a * ∫⁻ ..., w s + ...` with the whole sum inside the
integral and is false; here the integral is parenthesised). -/
theorem yh_levels_fixed (u w : ℝ → ℝ≥0∞) (hu : Measurable u) (hw : Measurable w) (M : ℝ) (a : ℝ≥0∞) (N : ℕ)
    (hsup : ∀ s ∈ Set.Icc (-M) M, u s < a * 4 ^ N) (B : ℝ≥0∞)
    (hlev : ∀ j < N, ∫⁻ s in yhLevel u M a j, u s ^ 2 ≤ B) :
    (∫⁻ s in Set.Icc (-M) M, w s * u s) ≤
      a * (∫⁻ s in Set.Icc (-M) M, w s) +
        (N : ℝ≥0∞) * ((∫⁻ s in Set.Icc (-M) M, w s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2)) := by
  have hcov := yh_levels_cover u M a N hsup
  -- step 2
  have h2 : (∫⁻ s in Set.Icc (-M) M, w s * u s) ≤
      (∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, w s * u s) +
        ∑ j : Fin N, ∫⁻ s in yhLevel u M a j, w s * u s := by
    calc ∫⁻ s in Set.Icc (-M) M, w s * u s
        ≤ ∫⁻ s in (Set.Icc (-M) M ∩ {s | u s < a}) ∪ ⋃ j : Fin N, yhLevel u M a j, w s * u s :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, w s * u s) +
            ∫⁻ s in ⋃ j : Fin N, yhLevel u M a j, w s * u s :=
          lintegral_union_le (μ := volume) (fun s => w s * u s) _ _
      _ ≤ _ := by
          refine add_le_add le_rfl ((lintegral_iUnion_le _ _).trans ?_)
          rw [tsum_fintype]
  have hmeasA : MeasurableSet (Set.Icc (-M) M ∩ {s | u s < a}) :=
    measurableSet_Icc.inter (measurableSet_lt hu measurable_const)
  have h3 : (∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, w s * u s) ≤ a * (∫⁻ s in Set.Icc (-M) M, w s) := by
    calc ∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, w s * u s
        ≤ ∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, a * w s := by
          refine setLIntegral_mono' hmeasA fun s hs => ?_
          rw [mul_comm (w s)]
          exact mul_le_mul' (le_of_lt (show u s < a from hs.2)) le_rfl
      _ = a * ∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, w s := lintegral_const_mul _ hw
      _ ≤ _ := by
          exact mul_le_mul_right (lintegral_mono_set Set.inter_subset_left) _
  have h4 : ∀ j : Fin N, ∫⁻ s in yhLevel u M a j, w s * u s ≤
      (∫⁻ s in Set.Icc (-M) M, w s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) := by
    intro j
    have hsub : yhLevel u M a j ⊆ Set.Icc (-M) M := fun s hs => hs.1
    calc ∫⁻ s in yhLevel u M a j, w s * u s
        ≤ (∫⁻ s in yhLevel u M a j, w s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
            (∫⁻ s in yhLevel u M a j, u s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          yh_cs _ w u hw.aemeasurable hu.aemeasurable
      _ ≤ _ := by
          refine mul_le_mul (ENNReal.rpow_le_rpow (lintegral_mono_set hsub) (by norm_num))
            (ENNReal.rpow_le_rpow ?_ (by norm_num)) (zero_le) (zero_le)
          simpa [ENNReal.rpow_two] using hlev j j.2
  calc (∫⁻ s in Set.Icc (-M) M, w s * u s)
      ≤ _ := h2
    _ ≤ a * (∫⁻ s in Set.Icc (-M) M, w s) +
        ∑ _j : Fin N, (∫⁻ s in Set.Icc (-M) M, w s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) := by
          refine add_le_add h3 (Finset.sum_le_sum fun j _ => h4 j)
    _ = _ := by simp


/-- The frozen `yh_levels` statement is false: u ≡ 1, w ≡ 1, M = 1/2, a = 1/3, N = 1, B = 1. -/
theorem yh_levels_frozen_false : ¬ (∀ (u w : ℝ → ℝ≥0∞) (_hu : Measurable u) (_hw : Measurable w) (M : ℝ) (a : ℝ≥0∞) (N : ℕ)
    (_hsup : ∀ s ∈ Set.Icc (-M) M, u s < a * 4 ^ N) (B : ℝ≥0∞)
    (_hlev : ∀ j < N, ∫⁻ s in GwExponent.Algebra.yhLevel u M a j, u s ^ 2 ≤ B),
    ∫⁻ s in Set.Icc (-M) M, w s * u s ≤
      a * ∫⁻ s in Set.Icc (-M) M, w s +
        (N : ℝ≥0∞) * ((∫⁻ s in Set.Icc (-M) M, w s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2))) := by
  intro h
  have hvol : volume (Set.Icc (-(1/2:ℝ)) (1/2)) = 1 := by
    rw [Real.volume_Icc]; norm_num
  have key := h (fun _ => 1) (fun _ => 1) measurable_const measurable_const (1/2) 3⁻¹ 1
    (fun s _ => by
      show (1:ℝ≥0∞) < 3⁻¹ * 4 ^ 1
      rw [pow_one, mul_comm, ← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
      norm_num) 1
    (fun j hj => by
      simp only [one_pow, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      calc volume (GwExponent.Algebra.yhLevel (fun _ => (1:ℝ≥0∞)) (1/2) 3⁻¹ j)
          ≤ volume (Set.Icc (-(1/2:ℝ)) (1/2)) := measure_mono (fun s hs => hs.1)
        _ = 1 := hvol)
  simp only [ENNReal.one_rpow, one_mul, mul_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, hvol, Nat.cast_one] at key
  -- key : 1 ≤ 3⁻¹ * (1 + 1)
  have : (3⁻¹ : ℝ≥0∞) * (1 + 1) < 1 := by
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num
  exact absurd key (not_le.mpr (by simpa using this))

theorem yh_levels (u w : ℝ → ℝ≥0∞) (hu : Measurable u) (hw : Measurable w) (M : ℝ) (a : ℝ≥0∞) (N : ℕ)
    (hsup : ∀ s ∈ Set.Icc (-M) M, u s < a * 4 ^ N) (B : ℝ≥0∞)
    (hlev : ∀ j < N, ∫⁻ s in yhLevel u M a j, u s ^ 2 ≤ B) :
    ∫⁻ s in Set.Icc (-M) M, w s * u s ≤
      a * (∫⁻ s in Set.Icc (-M) M, w s) +
        (N : ℝ≥0∞) * ((∫⁻ s in Set.Icc (-M) M, w s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2)) := by
  exact yh_levels_fixed u w hu hw M a N hsup B hlev

end GwExponent.Algebra
