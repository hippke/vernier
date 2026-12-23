-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: the search model — alarm, power and cost (package `XpSearchCore`)

Source: `TREESHARED.md` Thm TS-thr via `COMPOSE.md` Thm 2.1 / Cor 2.2 (a). Simplification (see report):
an alarm needs an evaluated passing test, and before the first pass the run is the fixed fail path `failSet`; hence
every alarm is witnessed by a passing test of `failSet` (`xpSearch_alarm_mem`), and only the fail-path tests enter the
union bound (COMPOSE unions over the whole bank because its fail path depends on a front end / coins).

* `xpSearch_alarm_mem`. Plan: by contradiction; if no test of `failSet` passes at `x` then `S.run x = S.failSet`
  (`S.run_of_noPass`), and `S.alarm_witness` gives an evaluated passing test, i.e. one in `failSet`.
* `xpSearch_power_le`: with footprint sets `E j` (measurable) of mass `≤ δ` and, off `E j`, the per-label bound
  `γ{x + s l ∈ pass j} ≤ c γ(pass j) + ξ`:
  `∫⁻ γ{alarm(x + s l)} dμ ≤ c ∑_{j ∈ failSet} γ(pass j) + #failSet (δ + ξ)`.
  Plan: pointwise in `l`: `{x | alarm(x + s l)} ⊆ ⋃_{j ∈ failSet} {x | x + s l ∈ pass j}` (`xpSearch_alarm_mem`),
  `measure_biUnion_finset_le`; each term `≤ (E j).indicator 1 l + c γ(pass j) + ξ` (on `E j` use `prob_le_one`,
  off `E j` the hypothesis). Integrate: `lintegral_mono`, `lintegral_finset_sum` (measurable summands:
  `measurable_const.indicator (hE j)`), `lintegral_add_left`, `lintegral_indicator_one`/`lintegral_indicator_const`,
  `lintegral_const`, `measure_univ`; then `hmass`, `Finset.sum_add_distrib`, `Finset.mul_sum`, `Finset.sum_const`.
* `xpSearch_cost_ge`: `#failSet · (1 - ∑_{failSet} γ(pass j)) ≤ E₀[cost]`.
  Plan: on `N := {x | ∀ j ∈ failSet, x ∉ pass j}` (measurable: finite intersection of complements) the cost is
  `#failSet` (`S.run_of_noPass`). `lintegral_mono` with `N.indicator (fun _ => #failSet) ≤ cost`
  (`Set.indicator_le`), `lintegral_indicator_const`; `γ N ≥ 1 - ∑ γ(pass j)`: `Nᶜ = ⋃_{failSet} pass j`,
  `measure_biUnion_finset_le`, `prob_compl_eq_one_sub`, `tsub_le_tsub_left`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem xpSearch_alarm_mem {d : ℕ} {ι : Type*} (S : XpSearch d ι) {x : Sp d} (h : S.alarm x) :
    ∃ j ∈ S.failSet, x ∈ S.pass j := by
  by_contra hno
  push Not at hno
  obtain ⟨j, hj, hjx⟩ := S.alarm_witness x h
  rw [S.run_of_noPass x hno] at hj
  exact hno j hj hjx

/-- Pointwise union bound: the alarm event is covered by the pass events of the fail path. -/
private lemma alarm_le_sum {d : ℕ} {ι : Type*} (S : XpSearch d ι) (y : Sp d) (f : ι → ℝ≥0∞)
    (hf : ∀ j ∈ S.failSet, γ d {x | x + y ∈ S.pass j} ≤ f j) :
    γ d {x | S.alarm (x + y)} ≤ ∑ j ∈ S.failSet, f j := by
  calc γ d {x | S.alarm (x + y)}
      ≤ γ d (⋃ j ∈ S.failSet, {x | x + y ∈ S.pass j}) := by
        apply measure_mono
        intro x hx
        obtain ⟨j, hj, hjx⟩ := xpSearch_alarm_mem S hx
        simp only [Set.mem_iUnion]
        exact ⟨j, hj, hjx⟩
    _ ≤ ∑ j ∈ S.failSet, γ d {x | x + y ∈ S.pass j} := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ S.failSet, f j := Finset.sum_le_sum hf

theorem xpSearch_power_le {d : ℕ} {ι : Type*} {Λ : Type*} [MeasurableSpace Λ] (S : XpSearch d ι)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d) (E : ι → Set Λ)
    (hE : ∀ j, MeasurableSet (E j)) (c ξ δ : ℝ≥0∞) (hmass : ∀ j ∈ S.failSet, μ (E j) ≤ δ)
    (hfoot : ∀ j ∈ S.failSet, ∀ l ∉ E j, γ d {x | x + s l ∈ S.pass j} ≤ c * γ d (S.pass j) + ξ) :
    ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ ≤
      c * ∑ j ∈ S.failSet, γ d (S.pass j) + (S.failSet.card : ℝ≥0∞) * (δ + ξ) := by
  have hpt : ∀ l, γ d {x | S.alarm (x + s l)} ≤
      ∑ j ∈ S.failSet, ((E j).indicator (fun _ => (1 : ℝ≥0∞)) l + (c * γ d (S.pass j) + ξ)) := by
    intro l
    apply alarm_le_sum
    intro j hj
    by_cases hl : l ∈ E j
    · rw [Set.indicator_of_mem hl]
      calc γ d {x | x + s l ∈ S.pass j} ≤ 1 := prob_le_one
        _ ≤ _ := le_self_add
    · rw [Set.indicator_of_notMem hl, zero_add]
      exact hfoot j hj l hl
  calc ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ
      ≤ ∫⁻ l, ∑ j ∈ S.failSet,
          ((E j).indicator (fun _ => (1 : ℝ≥0∞)) l + (c * γ d (S.pass j) + ξ)) ∂μ :=
        lintegral_mono hpt
    _ = ∑ j ∈ S.failSet, (μ (E j) + (c * γ d (S.pass j) + ξ)) := by
        rw [lintegral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_const (hE j), one_mul,
            lintegral_const, measure_univ, mul_one]
        · intro j _
          exact (measurable_const.indicator (hE j)).add measurable_const
    _ ≤ ∑ j ∈ S.failSet, ((δ + ξ) + c * γ d (S.pass j)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have := hmass j hj
        calc μ (E j) + (c * γ d (S.pass j) + ξ) = (μ (E j) + ξ) + c * γ d (S.pass j) := by ring
          _ ≤ _ := by gcongr
    _ = c * ∑ j ∈ S.failSet, γ d (S.pass j) + (S.failSet.card : ℝ≥0∞) * (δ + ξ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, add_comm]

theorem xpSearch_cost_ge {d : ℕ} {ι : Type*} (S : XpSearch d ι)
    (hpass : ∀ j, MeasurableSet (S.pass j)) :
    (S.failSet.card : ℝ≥0∞) * (1 - ∑ j ∈ S.failSet, γ d (S.pass j)) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  set N : Set (Sp d) := {x | ∀ j ∈ S.failSet, x ∉ S.pass j} with hN
  have hNc : Nᶜ = ⋃ j ∈ S.failSet, S.pass j := by
    ext x; simp [hN]
  have hNm : MeasurableSet N := by
    have : MeasurableSet (⋃ j ∈ S.failSet, S.pass j) :=
      Finset.measurableSet_biUnion _ fun j _ => hpass j
    rw [← hNc] at this
    exact this.of_compl
  have hle : N.indicator (fun _ => (S.failSet.card : ℝ≥0∞)) ≤ fun x => (S.cost x : ℝ≥0∞) := by
    intro x
    by_cases hx : x ∈ N
    · rw [Set.indicator_of_mem hx]
      simp [XpSearch.cost, S.run_of_noPass x hx]
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  calc (S.failSet.card : ℝ≥0∞) * (1 - ∑ j ∈ S.failSet, γ d (S.pass j))
      ≤ (S.failSet.card : ℝ≥0∞) * γ d N := by
        gcongr
        have h1 : γ d Nᶜ ≤ ∑ j ∈ S.failSet, γ d (S.pass j) := by
          rw [hNc]; exact measure_biUnion_finset_le _ _
        rw [prob_compl_eq_one_sub hNm] at h1
        calc 1 - ∑ j ∈ S.failSet, γ d (S.pass j) ≤ 1 - (1 - γ d N) := tsub_le_tsub_left h1 _
          _ = γ d N := ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
    _ = ∫⁻ x, N.indicator (fun _ => (S.failSet.card : ℝ≥0∞)) x ∂(γ d) := by
        rw [lintegral_indicator_const hNm, mul_comm]
    _ ≤ _ := lintegral_mono hle

end GwExponent.Algebra
