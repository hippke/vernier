-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqPower
import GwExponent.Algebra.XqMass

/-!
# Part Xq: Cor CC, the search bound for threshold tests of arbitrary symmetric forms (package `XqSearchThm`)

Source: `CROSSCORR.md` Cor CC (with `TREESHARED.md` sect. 4-5).
Search: `XqSearch d ι` (the positive-activation searches of `exponent_twelve`, gates `xᵀAx - tr A ≥ b` with ANY
real symmetric `A`, `‖A‖_F = 1`). Signal family `s : Λs → Sp d`, label law `μ`. Inputs:
* pair-response moment of order `j` for PSD gates: `∫ ν_g^j dμ ≤ F` (the hypothesis of `exponent_twelve` for `j = 6`);
* energy `‖s l‖² ≤ H`, slack `0 < ε`, `2ε ≤ H`;
* Chernoff parameters `0 < tᵢ ≤ Θ` (split levels `1/(4tᵢ)`), proxies `p̂ᵢ = (bank i).proxy (tᵢ)` of the
  unconditional gates with `p̂ᵢ ≥ e^{-Λ}`, `Λ > ε`, and proxy budget `∑_{uncond} p̂ᵢ ≤ α̂`;
* null alarm-event probability `≤ α`, `0 ≤ α < 1`; power `≥ π`.
Conclusion:  `E₀[cost] ≥ (1 - α)(π - e^{5ε/2} α̂) / (F (16 Θ² (HΛ/ε²)^j + 2 (2Θ/ε)^j))`.
The proxy enters only through the budget `α̂` and the rarity `Λ`; part Xr supplies `p̂ ≤ C p`, see `xq_search_true`.

Proof plan. `hne := xq_empty_not_mem` (`γ(alarm) ≤ α < 1`). `xq_power_le` and `xq_gate_mass` (with `xqSStar`,
`H > 0`, `Λ > 0`) give `π ≤ e^{5ε/2} α̂ + #uncond · M`, `M = xqMass F j Θ H Λ ε ≥ 0`
(`Finset.sum_add_distrib`, `Finset.sum_le_sum`, `ENNReal.ofReal_sum_of_nonneg`, `Finset.sum_const`,
`ENNReal.ofReal_le_ofReal` with `hαh`). `xq_cost_ge`: `#uncond (1 - α) ≤ E₀ cost` (`ENNReal.sub_le_sub`,
`ENNReal.ofReal_one`). Real arithmetic: if `π - e^{5ε/2}α̂ ≤ 0` or `M = 0` the left side is `ofReal 0`-or-`ofReal (x/0)=0`;
otherwise `(1-α)(π - e α̂)/M ≤ (1-α) #uncond ≤ E₀ cost` (`div_le_iff₀`). Convert with `ENNReal.toReal`/`ofReal`
(all quantities finite: `π ≤ 1` as the power is at most `1`).
-/

open MeasureTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem xq_search_bound {Λs : Type*} [MeasurableSpace Λs] (S : XqSearch d ι) (μ : Measure Λs)
    [IsProbabilityMeasure μ] (s : Λs → Sp d) (hs : Measurable s) (j : ℕ) (t : ι → ℝ)
    {F H Λ ε Θ α αh π : ℝ} (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (hH : ∀ l, ‖s l‖ ^ 2 ≤ H) (hε : 0 < ε) (hεH : 2 * ε ≤ H) (hεΛ : ε < Λ) (hΘ : 0 ≤ Θ)
    (ht : ∀ i, 0 < t i ∧ t i ≤ Θ)
    (hΛ : ∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i))
    (hαh : ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA0 : γ d (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α)
    (hpow : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal ((1 - α) * (π - Real.exp (5 * ε / 2) * αh) / xqMass F j Θ H Λ ε) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  classical
  have hH0 : 0 < H := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΘ' : 0 ≤ Θ := hΘ
  set M := xqMass F j Θ H Λ ε with hM
  have hM0 : 0 ≤ M := by
    rw [hM]; unfold xqMass
    have : 0 ≤ H * Λ / ε ^ 2 := by positivity
    positivity
  set n : ℕ := S.uncond.card with hn
  have hα1' : 0 < 1 - α := by linarith
  have hne : ∅ ∉ S.alarmEv.clauses :=
    xq_empty_not_mem S (lt_of_le_of_lt hA0 (by simpa using ENNReal.ofReal_lt_one.mpr hα1))
  -- power bound
  have hp := xq_power_le S μ s hs t (fun i => (ht i).1) hε hεH hεΛ hH hΛ hne
  have hmass : ∀ i ∈ S.uncond, μ {l | (S.bank i).foot (t i) ε H Λ (s l)} ≤ ENNReal.ofReal M :=
    fun i _ => xq_gate_mass μ s hs hF hfoot (S.bank i) (ht i).1 (ht i).2 hε hH0 hΛ0
  have hpnn : ∀ i ∈ S.uncond, 0 ≤ (S.bank i).proxy (t i) := fun i hi =>
    ((Real.exp_pos _).trans_le (hΛ i hi)).le
  have hexp : 0 < Real.exp (5 * ε / 2) := Real.exp_pos _
  have hsum : ENNReal.ofReal π ≤
      ENNReal.ofReal (Real.exp (5 * ε / 2) * ∑ i ∈ S.uncond, (S.bank i).proxy (t i) + n * M) := by
    have hsn : 0 ≤ ∑ i ∈ S.uncond, (S.bank i).proxy (t i) := Finset.sum_nonneg hpnn
    calc ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ := hpow
      _ ≤ _ := hp
      _ ≤ ∑ i ∈ S.uncond, (ENNReal.ofReal (Real.exp (5 * ε / 2) * (S.bank i).proxy (t i)) +
            ENNReal.ofReal M) :=
          Finset.sum_le_sum fun i hi => add_le_add_right (hmass i hi) _
      _ = ENNReal.ofReal (Real.exp (5 * ε / 2) * ∑ i ∈ S.uncond, (S.bank i).proxy (t i) + n * M) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg
            (fun i hi => mul_nonneg hexp.le (hpnn i hi)), ← Finset.mul_sum,
            ENNReal.ofReal_add (mul_nonneg hexp.le hsn) (by positivity),
            ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, Finset.sum_const,
            nsmul_eq_mul]
  have hreal : π ≤ Real.exp (5 * ε / 2) * αh + n * M := by
    have hsn : 0 ≤ Real.exp (5 * ε / 2) * ∑ i ∈ S.uncond, (S.bank i).proxy (t i) :=
      mul_nonneg hexp.le (Finset.sum_nonneg hpnn)
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum
    nlinarith [mul_le_mul_of_nonneg_left hαh hexp.le]
  -- cost bound
  have hcost : ENNReal.ofReal (n * (1 - α)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
    refine le_trans ?_ (xq_cost_ge S)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sub _ hα0, ENNReal.ofReal_one]
    exact mul_le_mul_right (tsub_le_tsub_left hA0 _) _
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcost
  rcases hM0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    positivity
  · rw [div_le_iff₀ hpos]
    have : (π - Real.exp (5 * ε / 2) * αh) ≤ n * M := by linarith
    nlinarith

end GwExponent.Algebra
