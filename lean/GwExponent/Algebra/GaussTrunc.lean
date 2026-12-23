-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Truncation with alarm on timeout (package `GaussTrunc`)

Source: GE.md Cor. 4.3 proof and sect. 4.4 item 1 (the gap found there: `E₀ W₂` does not transfer through the TV
replacements; fix: stop after `p_max = ⌈4 E₀[p₂]/Δ⌉` passes and alarm on timeout).

* `markov_trunc`: `P₀(p₂ > p_max) ≤ Δ/4`.
* `trunc_gap`: with `A' = A ∪ {timeout}`: `P₁(A') - P₀(A') ≥ 3Δ/4`.
* `counter_bits`: a pass counter costs `⌈log₂(p_max + 1)⌉` bits: `log₂(|St|(p_max+1)) ≤ log₂|St| + ⌈log₂(p_max+1)⌉`.

Proof plan.
* `markov_trunc`: let `I = ∫ q`, `n = ⌈4I/Δ⌉₊`. If `n = 0` then `4I/Δ ≤ 0` (`Nat.ceil_eq_zero`), so `I ≤ 0`, `q = 0` a.e.
  (`integral_eq_zero_iff_of_nonneg`), the event is null. Else `n ≥ 4I/Δ > 0` (`Nat.le_ceil`) and Markov
  (`mul_meas_ge_le_integral_of_nonneg`) on `{q ≥ n} ⊇ {q > n}`: `n P(q > n) ≤ I`, so `P ≤ I/n ≤ Δ/4`; `toReal` via
  `ENNReal.toReal_mono`/`measure_mono`.
* `trunc_gap`: `linarith`.
* `counter_bits`: `Real.logb_mul`, `Real.le_ceil`... (`Nat.le_ceil`), `Real.logb` of naturals `≥ 1` nonneg.
-/

open MeasureTheory

namespace GwExponent.Algebra

/-- Markov's inequality for the truncation level `n = ⌈4 I / Δ⌉₊`, with `I = ∫ q`: the event `{n < q}` has
probability at most `Δ/4`. Case `n = 0`: then `I ≤ 0`, so `I = 0`, `q = 0` a.e., and the event is null. -/
theorem markov_trunc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (q : Ω → ℝ)
    (hq0 : ∀ ω, 0 ≤ q ω) (hqm : Measurable q) (hqi : Integrable q P) {Δ : ℝ} (hΔ : 0 < Δ) :
    (P {ω | ((⌈4 * (∫ ω, q ω ∂P) / Δ⌉₊ : ℕ) : ℝ) < q ω}).toReal ≤ Δ / 4 := by
  have hI0 : 0 ≤ ∫ ω, q ω ∂P := integral_nonneg hq0
  have hqnn : 0 ≤ᵐ[P] q := Filter.Eventually.of_forall hq0
  set I := ∫ ω, q ω ∂P with hI
  rcases Nat.eq_zero_or_pos ⌈4 * I / Δ⌉₊ with hn | hn
  · -- `n = 0`: `4 I / Δ ≤ 0`, hence `I = 0` and `q = 0` almost everywhere.
    have h4 : 4 * I / Δ ≤ 0 := Nat.ceil_eq_zero.mp hn
    have hIle : 4 * I ≤ 0 := by
      have := (div_le_iff₀ hΔ).mp h4
      linarith
    have hI' : I = 0 := by linarith
    have hae : q =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg (fun ω => hq0 ω) hqi).mp hI'
    have hnull : P {ω | ((⌈4 * I / Δ⌉₊ : ℕ) : ℝ) < q ω} = 0 := by
      rw [hn]
      apply measure_mono_null (t := {ω | ¬ q ω = 0})
      · intro ω hω
        have hpos : (0 : ℝ) < q ω := by simpa using hω
        exact ne_of_gt hpos
      · exact ae_iff.mp hae
    rw [hnull, ENNReal.toReal_zero]
    positivity
  · -- `n ≥ 1`: Markov on `{n ≤ q} ⊇ {n < q}` gives `n P(n < q) ≤ I`, and `4 I ≤ n Δ`.
    set n := ⌈4 * I / Δ⌉₊ with hn_def
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : 4 * I / Δ ≤ (n : ℝ) := Nat.le_ceil _
    have h4I : 4 * I ≤ (n : ℝ) * Δ := (div_le_iff₀ hΔ).mp hle
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hqnn hqi (n : ℝ)
    have hsub : P {ω | (n : ℝ) < q ω} ≤ P {ω | (n : ℝ) ≤ q ω} :=
      measure_mono (fun ω hω => le_of_lt (show (n : ℝ) < q ω from hω))
    have hfin : P {ω | (n : ℝ) ≤ q ω} ≠ ⊤ := measure_ne_top _ _
    have htoReal : (P {ω | (n : ℝ) < q ω}).toReal ≤ (P {ω | (n : ℝ) ≤ q ω}).toReal :=
      ENNReal.toReal_mono hfin hsub
    have hkey : (n : ℝ) * (P {ω | (n : ℝ) < q ω}).toReal ≤ I := le_trans
      (mul_le_mul_of_nonneg_left htoReal hnR.le) hmarkov
    have h4E : (n : ℝ) * (4 * (P {ω | (n : ℝ) < q ω}).toReal) ≤ (n : ℝ) * Δ := by
      nlinarith
    have := le_of_mul_le_mul_left h4E hnR
    linarith

/-- Gap after the truncation: `P₁(A') - P₀(A') ≥ P₁(A) - P₀(A) - P₀(T) ≥ Δ - Δ/4 = 3Δ/4`. -/
theorem trunc_gap {P0A P1A P0A' P1A' P0T Δ : ℝ} (hgap : Δ ≤ P1A - P0A) (h0 : P0A' ≤ P0A + P0T)
    (h1 : P1A ≤ P1A') (hT : P0T ≤ Δ / 4) : 3 * Δ / 4 ≤ P1A' - P0A' := by
  linarith

/-- A pass counter with `p_max + 1` values costs `⌈log₂(p_max + 1)⌉` bits:
`log₂(nSt (p_max + 1)) = log₂ nSt + log₂(p_max + 1) ≤ log₂ nSt + ⌈log₂(p_max + 1)⌉`. -/
theorem counter_bits {nSt pmax : ℕ} (h : 1 ≤ nSt) :
    Real.logb 2 ((nSt : ℝ) * (pmax + 1)) ≤
      Real.logb 2 nSt + (⌈Real.logb 2 ((pmax : ℝ) + 1)⌉₊ : ℝ) := by
  have hnSt : (nSt : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ nSt := by exact_mod_cast h
    linarith
  have hp : ((pmax : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.logb_mul hnSt hp]
  have hceil : Real.logb 2 ((pmax : ℝ) + 1) ≤ (⌈Real.logb 2 ((pmax : ℝ) + 1)⌉₊ : ℝ) :=
    Nat.le_ceil _
  linarith

end GwExponent.Algebra
