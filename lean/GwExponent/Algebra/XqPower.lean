-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqTest
import GwExponent.Algebra.XqRun
import GwExponent.Algebra.XqCost

/-!
# Part Xq: the power of a symmetric search is carried by proxies and footprints (package `XqPower`)

Source: `CROSSCORR.md` Cor CC with `TREESHARED.md` sect. 4 (COMPOSE Thm 2.1,
fail-assumed list = unconditional gates). For a search whose alarm event has no empty clause, signal family
`s : Λs → Sp d` with `‖s l‖² ≤ H`, Chernoff parameters `t i > 0` (split level `1/(4 t i)`):
  `∫ P_{s l}(alarm) dμ ≤ ∑_{i ∈ uncond} (e^{5ε/2} p̂ᵢ + μ(footprintᵢ))`.

Proof plan.
* `xq_gate_pass_iff`: `g.Pass 0 y ↔ g.eta ≤ qf g.A y` (unfold `Pass`, `score`, `eta`; `sub_zero`, `le_sub_iff_add_le`).
* `xq_gate_test`: per gate, off the footprint: `γ d {x | g.Pass 0 (x + v)} ≤ ofReal (e^{5ε/2} g.proxy t)`
  (`xq_gate_pass_iff`, `xq_test_bound g.symm` with `a0 = 1/(4t)`, `4 t a0 = 1`).
* `xq_power_le`: pointwise in `l`: `{x | S.alarm (x + s l)} ⊆ ⋃_{i ∈ uncond} {x | (bank i).Pass 0 (x + s l)}`
  (`xq_alarm_uncond`), `measure_biUnion_finset_le`; each term `≤ footᵢ.indicator 1 l + ofReal (e^{5ε/2} p̂ᵢ)`
  (on the footprint `prob_le_one`, off it `xq_gate_test`). Integrate: `lintegral_mono`, `lintegral_finset_sum`
  (measurable: the footprint sets `{l | (bank i).foot (t i) ε H Λ (s l)}` are measurable: finite unions of
  `{c < continuous ∘ s}`, `hs`), `lintegral_indicator_one`, `lintegral_const`, `measure_univ`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem xq_gate_pass_iff (g : XqGate d) (y : Sp d) : g.Pass 0 y ↔ g.eta ≤ qf g.A y := by
  unfold XqGate.Pass XqGate.score XqGate.eta
  rw [sub_zero]
  constructor <;> intro h <;> linarith

theorem xq_gate_test (g : XqGate d) {t ε H Λ : ℝ} (ht : 0 < t) (hε : 0 < ε) (hεH : 2 * ε ≤ H)
    (hεΛ : ε < Λ) (hp : Real.exp (-Λ) ≤ g.proxy t) {v : Sp d} (hv : ‖v‖ ^ 2 ≤ H)
    (hfoot : ¬ g.foot t ε H Λ v) :
    γ d {x | g.Pass 0 (x + v)} ≤ ENNReal.ofReal (Real.exp (5 * ε / 2) * g.proxy t) := by
  have hset : {x | g.Pass 0 (x + v)} = {x | g.eta ≤ qf g.A (x + v)} := by
    ext x
    simp only [Set.mem_ofPred_eq, xq_gate_pass_iff]
  rw [hset]
  refine xq_test_bound g.symm (a0 := 1 / (4 * t)) (by positivity) ht.le ?_ hε hεH hεΛ hp hv hfoot
  rw [le_iff_eq_or_lt]
  left
  field_simp

/-- The footprint of a gate is an open set of signal vectors, hence measurable. -/
private theorem xq_foot_measurableSet (g : XqGate d) (t ε H Λ : ℝ) :
    MeasurableSet {v : Sp d | g.foot t ε H Λ v} := by
  have hcoord : ∀ i, Continuous fun v : Sp d => xqCoord g.symm v i := fun i => by
    unfold xqCoord
    fun_prop
  refine IsOpen.measurableSet ?_
  have hset : {v : Sp d | g.foot t ε H Λ v} =
      (⋃ i ∈ xqBig g.symm.eigenvalues (1 / (4 * t)),
        {v : Sp d | xqSStar ε H Λ < xqCoord g.symm v i ^ 2}) ∪
      {v : Sp d | ε < ∑ i ∈ xqSmall g.symm.eigenvalues (1 / (4 * t)),
        t * g.symm.eigenvalues i * xqCoord g.symm v i ^ 2 /
          (1 - 2 * t * g.symm.eigenvalues i)} := by
    ext v
    simp [XqGate.foot, xqFoot, xqCFoot, xqPhi]
  rw [hset]
  refine IsOpen.union ?_ ?_
  · refine isOpen_biUnion fun i _ => ?_
    exact isOpen_lt continuous_const (by have := hcoord i; fun_prop)
  · refine isOpen_lt continuous_const ?_
    refine continuous_finsetSum _ fun i _ => ?_
    have := hcoord i
    fun_prop

theorem xq_power_le {Λs : Type*} [MeasurableSpace Λs] (S : XqSearch d ι) (μ : Measure Λs)
    [IsProbabilityMeasure μ] (s : Λs → Sp d) (hs : Measurable s) (t : ι → ℝ) {H Λ ε : ℝ}
    (ht : ∀ i, 0 < t i) (hε : 0 < ε) (hεH : 2 * ε ≤ H) (hεΛ : ε < Λ) (hH : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hΛ : ∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i)) (hne : ∅ ∉ S.alarmEv.clauses) :
    ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ ≤
      ∑ i ∈ S.uncond, (ENNReal.ofReal (Real.exp (5 * ε / 2) * (S.bank i).proxy (t i)) +
        μ {l | (S.bank i).foot (t i) ε H Λ (s l)}) := by
  classical
  set F : ι → Set Λs := fun i => {l | (S.bank i).foot (t i) ε H Λ (s l)} with hFdef
  set c : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (Real.exp (5 * ε / 2) * (S.bank i).proxy (t i))
    with hcdef
  have hF : ∀ i, MeasurableSet (F i) := fun i =>
    hs (xq_foot_measurableSet (S.bank i) (t i) ε H Λ)
  -- pointwise bound
  have hpt : ∀ l, γ d {x | S.alarm (x + s l)} ≤ ∑ i ∈ S.uncond, ((F i).indicator 1 l + c i) := by
    intro l
    calc γ d {x | S.alarm (x + s l)}
        ≤ γ d (⋃ i ∈ S.uncond, {x | (S.bank i).Pass 0 (x + s l)}) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨i, hi, hpass⟩ := xq_alarm_uncond S hne hx
          exact Set.mem_biUnion hi hpass
      _ ≤ ∑ i ∈ S.uncond, γ d {x | (S.bank i).Pass 0 (x + s l)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ S.uncond, ((F i).indicator 1 l + c i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          by_cases hf : l ∈ F i
          · rw [Set.indicator_of_mem hf]
            exact (prob_le_one).trans (le_add_right (by simp))
          · rw [Set.indicator_of_notMem hf, zero_add]
            exact xq_gate_test (S.bank i) (ht i) hε hεH hεΛ (hΛ i hi) (hH l) hf
  calc ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ
      ≤ ∫⁻ l, ∑ i ∈ S.uncond, ((F i).indicator 1 l + c i) ∂μ := lintegral_mono hpt
    _ = ∑ i ∈ S.uncond, ∫⁻ l, ((F i).indicator 1 l + c i) ∂μ :=
        lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hF i)).add measurable_const
    _ = ∑ i ∈ S.uncond, (c i + μ (F i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_add_left (measurable_one.indicator (hF i)), lintegral_indicator_one (hF i),
          lintegral_const, measure_univ, mul_one, add_comm]

end GwExponent.Algebra
