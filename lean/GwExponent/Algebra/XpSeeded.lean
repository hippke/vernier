-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpSearchCore

/-!
# Part Xp: randomised searches (package `XpSeeded`)

Source: as `exponent_twelve_seeded` (Theorems.lean): a finite seed space with weights `w` (summing to one); every
quantity may depend on the seed, the footprint constants `c, ξ, δ` and the budget `α` may not.

`xpSearch_bound_seeded`: `(1 - α)₊ (π - c α)₊ ≤ (δ + ξ) ∑_ω w ω E₀[cost_ω]` when the averaged power is `≥ π`.
Plan: per seed `xpSearch_power_le` (`∫⁻ power_ω ≤ c α + N_ω (δ + ξ)`, with `hα ω`) and `xpSearch_cost_ge`
(`N_ω (1 - α)₊ ≤ E₀[cost_ω]`). Average: `ofReal π ≤ ∑ w_ω (c α + N_ω(δ+ξ)) = c α + (δ+ξ) ∑ w_ω N_ω`
(`Finset.sum_add_distrib`, `← Finset.sum_mul`, `hw`), so `ofReal(π - cα) ≤ (δ+ξ) ∑ w_ω N_ω`; multiply by
`ofReal(1-α)` and use the cost bound termwise (`Finset.mul_sum`, `Finset.sum_le_sum`, `mul_le_mul_left'`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

/-- `xpSearch_bound_seeded` with the extra hypothesis `0 ≤ α` (added to `xpSearch_bound_seeded` on 2026-12-23).
The originally frozen statement (without `0 ≤ α`) is false for `α < 0` (`Ω = Unit`, `failSet = ∅`, `pass = ∅`, `alarm = False`, `π = 0`, `c = 1`,
`ξ = δ = 0`, `α = -1` gives LHS `2` and RHS `0`), so this helper is the proof of the corrected form. -/
private theorem xpSearch_bound_seeded_of_nonneg {d : ℕ} {ι : Type*} {Λ Ω : Type*} [MeasurableSpace Λ]
    [Fintype Ω]
    (S : Ω → XpSearch d ι) (w : Ω → ℝ≥0∞) (hw : ∑ ω, w ω = 1)
    (hpass : ∀ ω j, MeasurableSet ((S ω).pass j)) (μ : Measure Λ) [IsProbabilityMeasure μ]
    (s : Λ → Sp d) (E : Ω → ι → Set Λ) (hE : ∀ ω j, MeasurableSet (E ω j)) {c ξ δ α π : ℝ}
    (hc : 0 ≤ c) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hmass : ∀ ω, ∀ j ∈ (S ω).failSet, μ (E ω j) ≤ ENNReal.ofReal δ)
    (hfoot : ∀ ω, ∀ j ∈ (S ω).failSet, ∀ l ∉ E ω j,
      γ d {x | x + s l ∈ (S ω).pass j} ≤ ENNReal.ofReal c * γ d ((S ω).pass j) + ENNReal.ofReal ξ)
    (hα : ∀ ω, ∑ j ∈ (S ω).failSet, γ d ((S ω).pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∑ ω, w ω * ∫⁻ l, γ d {x | (S ω).alarm (x + s l)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * α) ≤
      ENNReal.ofReal (δ + ξ) * ∑ ω, w ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d) := by
  set N : Ω → ℝ≥0∞ := fun ω => ((S ω).failSet.card : ℝ≥0∞) with hN
  have hpow : ∀ ω, ∫⁻ l, γ d {x | (S ω).alarm (x + s l)} ∂μ ≤
      ENNReal.ofReal c * ENNReal.ofReal α + N ω * (ENNReal.ofReal δ + ENNReal.ofReal ξ) := fun ω =>
    (xpSearch_power_le (S ω) μ s (E ω) (hE ω) (ENNReal.ofReal c) (ENNReal.ofReal ξ) (ENNReal.ofReal δ)
      (hmass ω) (hfoot ω)).trans (by gcongr; exact hα ω)
  have hcost : ∀ ω, ENNReal.ofReal (1 - α) * N ω ≤ ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d) := by
    intro ω
    have hsub1 : ENNReal.ofReal (1 - α) ≤ 1 - ∑ j ∈ (S ω).failSet, γ d ((S ω).pass j) := by
      rw [ENNReal.ofReal_sub _ hα0, ENNReal.ofReal_one]
      exact tsub_le_tsub_left (hα ω) 1
    calc ENNReal.ofReal (1 - α) * N ω = N ω * ENNReal.ofReal (1 - α) := mul_comm _ _
      _ ≤ N ω * (1 - ∑ j ∈ (S ω).failSet, γ d ((S ω).pass j)) := by gcongr
      _ ≤ _ := xpSearch_cost_ge (S ω) (hpass ω)
  have hP : ENNReal.ofReal π ≤ ENNReal.ofReal c * ENNReal.ofReal α +
      (ENNReal.ofReal δ + ENNReal.ofReal ξ) * ∑ ω, w ω * N ω := by
    calc ENNReal.ofReal π ≤ ∑ ω, w ω * ∫⁻ l, γ d {x | (S ω).alarm (x + s l)} ∂μ := hπ
      _ ≤ ∑ ω, w ω * (ENNReal.ofReal c * ENNReal.ofReal α +
            N ω * (ENNReal.ofReal δ + ENNReal.ofReal ξ)) := by
          gcongr with ω; exact hpow ω
      _ = ∑ ω, (w ω * (ENNReal.ofReal c * ENNReal.ofReal α) +
            (ENNReal.ofReal δ + ENNReal.ofReal ξ) * (w ω * N ω)) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [mul_add]; congr 1; ring
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, ← Finset.mul_sum]
  have hpi : ENNReal.ofReal (π - c * α) ≤
      (ENNReal.ofReal δ + ENNReal.ofReal ξ) * ∑ ω, w ω * N ω := by
    rw [ENNReal.ofReal_sub _ (mul_nonneg hc hα0), ENNReal.ofReal_mul hc, tsub_le_iff_right, add_comm]
    exact hP.trans (by rw [add_comm])
  rw [ENNReal.ofReal_add hδ hξ]
  calc ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * α)
      ≤ ENNReal.ofReal (1 - α) * ((ENNReal.ofReal δ + ENNReal.ofReal ξ) * ∑ ω, w ω * N ω) := by
        gcongr
    _ = (ENNReal.ofReal δ + ENNReal.ofReal ξ) * ∑ ω, w ω * (ENNReal.ofReal (1 - α) * N ω) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ (ENNReal.ofReal δ + ENNReal.ofReal ξ) * ∑ ω, w ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d) := by
        gcongr with ω; exact hcost ω

theorem xpSearch_bound_seeded {d : ℕ} {ι : Type*} {Λ Ω : Type*} [MeasurableSpace Λ] [Fintype Ω]
    (S : Ω → XpSearch d ι) (w : Ω → ℝ≥0∞) (hw : ∑ ω, w ω = 1)
    (hpass : ∀ ω j, MeasurableSet ((S ω).pass j)) (μ : Measure Λ) [IsProbabilityMeasure μ]
    (s : Λ → Sp d) (E : Ω → ι → Set Λ) (hE : ∀ ω j, MeasurableSet (E ω j)) {c ξ δ α π : ℝ}
    (hc : 0 ≤ c) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ)
    (hmass : ∀ ω, ∀ j ∈ (S ω).failSet, μ (E ω j) ≤ ENNReal.ofReal δ)
    (hfoot : ∀ ω, ∀ j ∈ (S ω).failSet, ∀ l ∉ E ω j,
      γ d {x | x + s l ∈ (S ω).pass j} ≤ ENNReal.ofReal c * γ d ((S ω).pass j) + ENNReal.ofReal ξ)
    (hα0 : 0 ≤ α)
    (hα : ∀ ω, ∑ j ∈ (S ω).failSet, γ d ((S ω).pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∑ ω, w ω * ∫⁻ l, γ d {x | (S ω).alarm (x + s l)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * α) ≤
      ENNReal.ofReal (δ + ξ) * ∑ ω, w ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d) := by
  exact xpSearch_bound_seeded_of_nonneg S w hw hpass μ s E hE hc hξ hδ hα0 hmass hfoot hα hπ

end GwExponent.Algebra
