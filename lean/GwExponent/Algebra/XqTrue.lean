-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqSearchThm

/-!
# Part Xq: interfaces — true false-alarm probabilities, and PSD searches (package `XqTrue`)

Source: brief Xq item 3. (1) `xq_search_true`: the search bound with TRUE null pass probabilities
`pᵢ = γ d {x | gate i passes}` of the unconditional gates, given a per-test comparison `p̂ᵢ ≤ C pᵢ` (to be supplied
by part Xr: reverse Chernoff / margin lemma); the rarity hypothesis is also on the true `pᵢ`
(`e^{-Λ} ≤ pᵢ ≤ p̂ᵢ` by `xq_null_le_proxy`). (2) `xq_search_psd`: every PSD search of `exponent_twelve`
(`GwExponent.Search`) is an `XqSearch` with the same run, alarm and cost (`Search.toXq`), so `xq_search_bound`
applies to it verbatim (with the proxies of its gates).

Proof plan.
* `xq_search_true`: `xq_search_bound` with `αh := C * αt`: `∑ p̂ᵢ ≤ C ∑ pᵢ ≤ C αt` (`Finset.mul_sum`,
  `Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left`); `e^{-Λ} ≤ pᵢ ≤ p̂ᵢ` where `pᵢ ≤ p̂ᵢ` is
  `xq_null_le_proxy (bank i).symm` with `a0 = 1/(4 tᵢ)` after `xq_gate_pass_iff` (`x + 0`), converted with
  `ENNReal.toReal_le_of_le_ofReal` (proxy `≥ 0`).
* `xq_search_psd`: `exact xq_search_bound S.toXq ...` (all fields of `S.toXq` are those of `S` by `rfl`; `cost` too).
-/

open MeasureTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem xq_search_true {Λs : Type*} [MeasurableSpace Λs] (S : XqSearch d ι) (μ : Measure Λs)
    [IsProbabilityMeasure μ] (s : Λs → Sp d) (hs : Measurable s) (j : ℕ) (t : ι → ℝ)
    {F H Λ ε Θ α αt π C : ℝ} (hF : 0 ≤ F) (hC : 0 ≤ C)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (hH : ∀ l, ‖s l‖ ^ 2 ≤ H) (hε : 0 < ε) (hεH : 2 * ε ≤ H) (hεΛ : ε < Λ) (hΘ : 0 ≤ Θ)
    (ht : ∀ i, 0 < t i ∧ t i ≤ Θ)
    (hcmp : ∀ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ C * (γ d {x | (S.bank i).Pass 0 x}).toReal)
    (hΛ : ∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (γ d {x | (S.bank i).Pass 0 x}).toReal)
    (hαt : ∑ i ∈ S.uncond, (γ d {x | (S.bank i).Pass 0 x}).toReal ≤ αt) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA0 : γ d (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α)
    (hpow : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal ((1 - α) * (π - Real.exp (5 * ε / 2) * (C * αt)) / xqMass F j Θ H Λ ε) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  classical
  -- the true pass probability is dominated by the proxy (`xq_null_le_proxy`, split level `1/(4 t i)`)
  have hle : ∀ i ∈ S.uncond, (γ d {x | (S.bank i).Pass 0 x}).toReal ≤ (S.bank i).proxy (t i) := by
    intro i _
    have hpt : 0 < t i := (ht i).1
    have hset : {x | (S.bank i).Pass 0 x} = {x | (S.bank i).eta ≤ qf (S.bank i).A x} :=
      Set.ext fun x => xq_gate_pass_iff (S.bank i) x
    have hta : 4 * t i * (1 / (4 * t i)) ≤ 1 := le_of_eq (by field_simp)
    have hpr : 0 ≤ (S.bank i).proxy (t i) :=
      (xq_proxy_pos (S.bank i).symm hpt.le hta _).le
    have hnull := xq_null_le_proxy (S.bank i).symm (a0 := 1 / (4 * t i)) (by positivity) hpt.le hta
      (S.bank i).eta
    rw [hset]
    exact ENNReal.toReal_le_of_le_ofReal hpr hnull
  have hΛ' : ∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i) :=
    fun i hi => (hΛ i hi).trans (hle i hi)
  have hαh : ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ C * αt := by
    calc ∑ i ∈ S.uncond, (S.bank i).proxy (t i)
        ≤ ∑ i ∈ S.uncond, C * (γ d {x | (S.bank i).Pass 0 x}).toReal :=
          Finset.sum_le_sum fun i hi => hcmp i hi
      _ = C * ∑ i ∈ S.uncond, (γ d {x | (S.bank i).Pass 0 x}).toReal := by rw [Finset.mul_sum]
      _ ≤ C * αt := mul_le_mul_of_nonneg_left hαt hC
  exact xq_search_bound S μ s hs j t hF hfoot hH hε hεH hεΛ hΘ ht hΛ' hαh hα0 hα1 hA0 hpow

theorem xq_search_psd {Λs : Type*} [MeasurableSpace Λs] (S : Search d ι) (μ : Measure Λs)
    [IsProbabilityMeasure μ] (s : Λs → Sp d) (hs : Measurable s) (j : ℕ) (t : ι → ℝ)
    {F H Λ ε Θ α αh π : ℝ} (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (hH : ∀ l, ‖s l‖ ^ 2 ≤ H) (hε : 0 < ε) (hεH : 2 * ε ≤ H) (hεΛ : ε < Λ) (hΘ : 0 ≤ Θ)
    (ht : ∀ i, 0 < t i ∧ t i ≤ Θ)
    (hΛ : ∀ i ∈ S.toXq.uncond, Real.exp (-Λ) ≤ (S.bank i).toXq.proxy (t i))
    (hαh : ∑ i ∈ S.toXq.uncond, (S.bank i).toXq.proxy (t i) ≤ αh) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA0 : γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α)
    (hpow : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal ((1 - α) * (π - Real.exp (5 * ε / 2) * αh) / xqMass F j Θ H Λ ε) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  exact xq_search_bound S.toXq μ s hs j t hF hfoot hH hε hεH hεΛ hΘ ht hΛ hαh hα0 hα1 hA0 hpow

end GwExponent.Algebra
