-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpSearchCore

/-!
# Part Xp: the abstract search bound (package `XpSearchBound`)

Source: `COMPOSE.md` Cor. 2.2 (a) in the form used by `TREESHARED.md` Thm TS-thr.

`xpSearch_bound`: with footprints `(E j, c, ξ)` of mass `≤ δ` for the fail-path tests, fail-path false-alarm budget
`∑_{failSet} P₀(pass j) ≤ α` and power `π`:
  `(1 - α)₊ (π - c α)₊ ≤ (δ + ξ) E₀[cost]`.
(The positive parts are the `ENNReal.ofReal` truncations; without them the statement would be false for `α > 1`.)

Plan: `xpSearch_power_le` with `ofReal c, ofReal ξ, ofReal δ`, together with `hπ`, `hα` gives
`ofReal π ≤ ofReal c * ofReal α + N (ofReal δ + ofReal ξ)` (`N = #failSet`), hence
`ofReal (π - c α) ≤ N ofReal (δ + ξ)` (`ENNReal.ofReal_sub`-style: `ENNReal.sub_le_iff_le_add`,
`ENNReal.ofReal_mul`, `ENNReal.ofReal_add`). `xpSearch_cost_ge` and `ofReal (1 - α) ≤ 1 - ∑ γ(pass j)`
(`ENNReal.ofReal_sub`, `ENNReal.ofReal_one`, `tsub_le_tsub_left hα`) give `N ofReal(1 - α) ≤ E₀[cost]`.
Multiply: `ofReal(1-α) ofReal(π - cα) ≤ ofReal(1-α) N ofReal(δ+ξ) ≤ ofReal(δ+ξ) E₀[cost]` (`mul_le_mul'`,
`mul_comm`, `mul_left_comm`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

/-- `xpSearch_bound` with the extra hypothesis `0 ≤ α` (added to `xpSearch_bound` on 2026-12-23).
The originally frozen statement (without `0 ≤ α`) is false for `α < 0` (`failSet = {j}`, `pass j = ∅`, `π = 0`, `α = -1`, `c = 1`, `ξ = δ = 0`
gives LHS `2` and RHS `0`), so this helper is the proof of the corrected form. -/
private theorem xpSearch_bound_of_nonneg {d : ℕ} {ι : Type*} {Λ : Type*} [MeasurableSpace Λ]
    (S : XpSearch d ι) (hpass : ∀ j, MeasurableSet (S.pass j)) (μ : Measure Λ) [IsProbabilityMeasure μ]
    (s : Λ → Sp d) (E : ι → Set Λ) (hE : ∀ j, MeasurableSet (E j)) {c ξ δ α π : ℝ}
    (hc : 0 ≤ c) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hmass : ∀ j ∈ S.failSet, μ (E j) ≤ ENNReal.ofReal δ)
    (hfoot : ∀ j ∈ S.failSet, ∀ l ∉ E j,
      γ d {x | x + s l ∈ S.pass j} ≤ ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal ξ)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * α) ≤
      ENNReal.ofReal (δ + ξ) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  have hpow := xpSearch_power_le S μ s E hE (ENNReal.ofReal c) (ENNReal.ofReal ξ) (ENNReal.ofReal δ) hmass hfoot
  have hP : ENNReal.ofReal π ≤ ENNReal.ofReal c * (∑ j ∈ S.failSet, γ d (S.pass j)) +
      (S.failSet.card : ℝ≥0∞) * (ENNReal.ofReal δ + ENNReal.ofReal ξ) := hπ.trans hpow
  have hcost := xpSearch_cost_ge S hpass
  have hsub1 : ENNReal.ofReal (1 - α) ≤ 1 - ∑ j ∈ S.failSet, γ d (S.pass j) := by
    rw [ENNReal.ofReal_sub _ hα0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hα 1
  have hpi : ENNReal.ofReal (π - c * α) ≤
      (S.failSet.card : ℝ≥0∞) * (ENNReal.ofReal δ + ENNReal.ofReal ξ) := by
    rw [ENNReal.ofReal_sub _ (mul_nonneg hc hα0), ENNReal.ofReal_mul hc, tsub_le_iff_right]
    calc ENNReal.ofReal π
        ≤ ENNReal.ofReal c * (∑ j ∈ S.failSet, γ d (S.pass j)) +
            (S.failSet.card : ℝ≥0∞) * (ENNReal.ofReal δ + ENNReal.ofReal ξ) := hP
      _ ≤ (S.failSet.card : ℝ≥0∞) * (ENNReal.ofReal δ + ENNReal.ofReal ξ) +
            ENNReal.ofReal c * ENNReal.ofReal α := by rw [add_comm]; gcongr
  have hNα : ENNReal.ofReal (1 - α) * (S.failSet.card : ℝ≥0∞) ≤
      (S.failSet.card : ℝ≥0∞) * (1 - ∑ j ∈ S.failSet, γ d (S.pass j)) := by
    rw [mul_comm]
    gcongr
  rw [ENNReal.ofReal_add hδ hξ]
  calc ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * α)
      ≤ ENNReal.ofReal (1 - α) * ((S.failSet.card : ℝ≥0∞) * (ENNReal.ofReal δ + ENNReal.ofReal ξ)) := by
        gcongr
    _ = (ENNReal.ofReal (1 - α) * (S.failSet.card : ℝ≥0∞)) * (ENNReal.ofReal δ + ENNReal.ofReal ξ) := by
        rw [mul_assoc]
    _ ≤ ((S.failSet.card : ℝ≥0∞) * (1 - ∑ j ∈ S.failSet, γ d (S.pass j))) *
          (ENNReal.ofReal δ + ENNReal.ofReal ξ) := by gcongr
    _ ≤ (∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d)) * (ENNReal.ofReal δ + ENNReal.ofReal ξ) := by
        gcongr
    _ = (ENNReal.ofReal δ + ENNReal.ofReal ξ) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := mul_comm _ _

theorem xpSearch_bound {d : ℕ} {ι : Type*} {Λ : Type*} [MeasurableSpace Λ] (S : XpSearch d ι)
    (hpass : ∀ j, MeasurableSet (S.pass j)) (μ : Measure Λ) [IsProbabilityMeasure μ]
    (s : Λ → Sp d) (E : ι → Set Λ) (hE : ∀ j, MeasurableSet (E j)) {c ξ δ α π : ℝ}
    (hc : 0 ≤ c) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ)
    (hmass : ∀ j ∈ S.failSet, μ (E j) ≤ ENNReal.ofReal δ)
    (hfoot : ∀ j ∈ S.failSet, ∀ l ∉ E j,
      γ d {x | x + s l ∈ S.pass j} ≤ ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal ξ)
    (hα0 : 0 ≤ α)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * α) ≤
      ENNReal.ofReal (δ + ξ) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  exact xpSearch_bound_of_nonneg S hpass μ s E hE hc hξ hδ hα0 hmass hfoot hα hπ

end GwExponent.Algebra
