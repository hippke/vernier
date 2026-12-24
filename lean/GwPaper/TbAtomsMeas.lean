-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbAtomsMeas`: a nondecreasing function of `T` is dominated by its right-endpoint step function

Statement: `tb_atoms_meas`: for a finite measure `ρ`, measurable `T`, nondecreasing `tj` with `T ≤ tj (n-1)` everywhere
(`n ≥ 1`), and nondecreasing `m : ℝ → ℝ≥0∞`,
`∫⁻ m(T) dρ ≤ Σ_{j<n} (ρ{T ≤ tj j} - ρ{T ≤ tj (j-1)}) · m(tj j)` (the `j = 0` term with `ρ{T ≤ tj 0}`).

Proof plan.
1. `D j := {ω | T ω ≤ tj j} \ (if j = 0 then ∅ else {ω | T ω ≤ tj (j - 1)})`; measurable (`measurableSet_le hT
   measurable_const`, `MeasurableSet.diff`, `split_ifs`).
2. Pointwise: `m (T ω) ≤ Σ_{j<n} (D j).indicator (fun _ => m (tj j)) ω`. Let `J := Nat.find (⟨n - 1, hTn ω⟩ :
   ∃ j, T ω ≤ tj j)`; `J ≤ n - 1 < n` (`Nat.find_min'`), `T ω ≤ tj J` (`Nat.find_spec`), and for `J > 0`,
   `¬ T ω ≤ tj (J - 1)` (`Nat.find_min`), so `ω ∈ D J`. Then
   `m (T ω) ≤ m (tj J) = (D J).indicator _ ω ≤ Σ ...` (`hm`, `Set.indicator_of_mem`,
   `Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.2 _)`).
3. `lintegral_mono` (pointwise, no measurability needed), `lintegral_finsetSum` (measurable indicators:
   `measurable_const.indicator (hD j)`), `lintegral_indicator_const (hD j)` (gives `m (tj j) * ρ (D j)`), `mul_comm`.
4. `ρ (D j) = ρ{T ≤ tj j} - ρ{T ≤ tj (j-1)}` for `j > 0`: `measure_diff` (deprecated alias of `measure_sdiff`:
   `s₂ ⊆ s₁ → NullMeasurableSet s₂ → μ s₂ ≠ ⊤ → μ (s₁ \ s₂) = μ s₁ - μ s₂`), inclusion by `htj (Nat.sub_le j 1)`,
   finiteness `measure_ne_top`; for `j = 0`, `Set.diff_empty`, `if_pos rfl`, `tsub_zero`. `Finset.sum_congr`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_atoms_meas {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsFiniteMeasure ρ] (T : Ω → ℝ)
    (hT : Measurable T) (n : ℕ) (hn : 1 ≤ n) (tj : ℕ → ℝ) (htj : Monotone tj) (hTn : ∀ ω, T ω ≤ tj (n - 1))
    (m : ℝ → ℝ≥0∞) (hm : Monotone m) :
    ∫⁻ ω, m (T ω) ∂ρ ≤
      ∑ j ∈ range n, (ρ {ω | T ω ≤ tj j} - (if j = 0 then 0 else ρ {ω | T ω ≤ tj (j - 1)})) * m (tj j) := by
  classical
  set D : ℕ → Set Ω := fun j =>
    {ω | T ω ≤ tj j} \ (if j = 0 then ∅ else {ω | T ω ≤ tj (j - 1)}) with hDdef
  have hD : ∀ j, MeasurableSet (D j) := by
    intro j
    refine (measurableSet_le hT measurable_const).diff ?_
    split_ifs
    · exact MeasurableSet.empty
    · exact measurableSet_le hT measurable_const
  have hpt : ∀ ω, m (T ω) ≤ ∑ j ∈ range n, (D j).indicator (fun _ => m (tj j)) ω := by
    intro ω
    have hex : ∃ j, T ω ≤ tj j := ⟨n - 1, hTn ω⟩
    set J := Nat.find hex with hJ
    have hJn : J ≤ n - 1 := Nat.find_min' hex (hTn ω)
    have hJlt : J < n := by omega
    have hspec : T ω ≤ tj J := Nat.find_spec hex
    have hmem : ω ∈ D J := by
      refine ⟨hspec, ?_⟩
      by_cases h0 : J = 0
      · simp [h0]
      · rw [if_neg h0]
        have := Nat.find_min hex (m := J - 1) (by omega)
        exact this
    calc m (T ω) ≤ m (tj J) := hm hspec
      _ = (D J).indicator (fun _ => m (tj J)) ω := by rw [Set.indicator_of_mem hmem]
      _ ≤ _ := Finset.single_le_sum (f := fun j => (D j).indicator (fun _ => m (tj j)) ω)
            (fun _ _ => bot_le) (Finset.mem_range.2 hJlt)
  calc ∫⁻ ω, m (T ω) ∂ρ
      ≤ ∫⁻ ω, ∑ j ∈ range n, (D j).indicator (fun _ => m (tj j)) ω ∂ρ := lintegral_mono hpt
    _ = ∑ j ∈ range n, ∫⁻ ω, (D j).indicator (fun _ => m (tj j)) ω ∂ρ := by
        rw [lintegral_finsetSum]
        intro j _
        exact measurable_const.indicator (hD j)
    _ = ∑ j ∈ range n, m (tj j) * ρ (D j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact lintegral_indicator_const (hD j) _
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm]
        congr 1
        by_cases h0 : j = 0
        · simp [hDdef, h0]
        · simp only [hDdef, if_neg h0]
          apply measure_sdiff
          · intro ω hω
            exact le_trans hω (htj (Nat.sub_le j 1))
          · exact (measurableSet_le hT measurable_const).nullMeasurableSet
          · exact measure_ne_top _ _

end GwPaper.Ct
