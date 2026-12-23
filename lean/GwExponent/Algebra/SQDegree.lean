-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQGeneric
import GwExponent.Algebra.SQLabelMass
import GwExponent.Algebra.SQEpsLow
import GwExponent.Algebra.SQEpsHigh
import GwExponent.Algebra.ValChirpBasics

/-!
# The degree-k trade-off, generic mean family (package `SQDegree`)

Source: SQ.md sect. 2.2, Corollary 2.5 (Theorem 1 + Theorem 2), and Theorem 2's simplified bounds.
Model (c): queries are cube functions of Walsh degree `≤ k` (`DegQuery ι k`), the null value is `E₀ P = mlExt P 0`,
the oracle family `a` answers the null value whenever it is within `τ sd(P)` of `mlExt P (μ θ)` (any other answer
otherwise). Mean family with frame bounds `FrameBound μ j (C h^{2j}/N)` for every `j ≥ 8` (chirp: `C = C₀`,
`N = n²`).

Statements.
* `sqEps_form_le` (`k ≥ 8`, `2k ≤ h²`, `h ≥ 1`): `sqEps K k τ ≤ (C/N)(7 k^8 h^28 max(1, τ^-16) + 2k h^{2k}/(k! τ²))`.
* `sqEps_form_le_small` (`1 ≤ k ≤ 7`, `h ≥ 1`): `sqEps K k τ ≤ (C/N) 7 k^8 h^28 max(1, τ^-16)`.
* `degree_lower`: `1 - α0 - α1 ≤ q (C/N)(7 k^8 h^28 max(1, τ^-16) + 2k h^{2k}/(k! τ²))`.
  Equivalently (SQ.md Cor 2.5, up to the factor 2 between a sum and a max) `q ≥ (1-α0-α1)/eps_k(τ)`.
* `degree_lower_small` (`1 ≤ k ≤ 7`): `1 - α0 - α1 ≤ q (C/N) 7 k^8 h^28 max(1, τ^-16)`.

Proof plan.
* `sqEps_form_le`: `sqEps_split`, then `sqEps_low_le` and `sqEps_high_le` (`add_le_add`), `mul_add`.
* `sqEps_form_le_small`: `sqEps_split`; `Icc 8 k = ∅` (`Finset.Icc_eq_empty`, `k ≤ 7`), `sqEps_low_le`.
* `degree_lower`: `sq_generic_alpha` with `e0 P = mlExt P.1 0`, `bad P = degBad μ τ P.1`,
  `ε = (C/N)(...)`. `hbad`: `label_mass μ P.1 P.2 hτ K` with `K r = C h^{2(q_r r)}/N` (`hK0`: `positivity`;
  `hK r hr := hF _ (le_qExp_mul (mem_Icc.1 hr).1)` from ValChirpBasics, or `qExp` facts: `8 ≤ qExp r * r`), then
  `sqEps_form_le` and `mul_comm`. `hlazy`: `θ ∉ degBad` is `¬ (τ √var < |shift|)`, i.e. `|shift| ≤ τ √var` (`not_lt`).
* `degree_lower_small`: the same with `sqEps_form_le_small`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ R : Type*} [Fintype Θ] [Fintype R]

theorem sqEps_form_le {C N h τ : ℝ} (hC : 0 ≤ C) (hN : 0 < N) (hh : 1 ≤ h) (hτ : 0 < τ) {k : ℕ}
    (hk8 : 8 ≤ k) (hkh : 2 * (k : ℝ) ≤ h ^ 2) :
    sqEps (fun r => C * h ^ (2 * (qExp r * r)) / N) k τ ≤
      C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16) +
        2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * τ ^ 2)) := by
  have hk1 : 1 ≤ k := by omega
  rw [sqEps_split, mul_add]
  exact add_le_add (sqEps_low_le hC hN hh hτ hk1) (sqEps_high_le hC hN hτ hk8 hkh)

theorem sqEps_form_le_small {C N h τ : ℝ} (hC : 0 ≤ C) (hN : 0 < N) (hh : 1 ≤ h) (hτ : 0 < τ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    sqEps (fun r => C * h ^ (2 * (qExp r * r)) / N) k τ ≤
      C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16)) := by
  have hempty : Icc 8 k = ∅ := Finset.Icc_eq_empty (by omega)
  rw [sqEps_split, hempty, Finset.sum_empty, add_zero]
  exact sqEps_low_le hC hN hh hτ (by omega)

/-- SQ.md Corollary 2.5 (degree-`k` queries, `k ≥ 8`), generic mean family. -/
theorem degree_lower [Nonempty Θ] (μ : Θ → ι → ℝ) {C N h : ℝ} (hC : 0 ≤ C) (hN : 0 < N) (hh : 1 ≤ h)
    (hF : ∀ j, 8 ≤ j → FrameBound μ j (C * h ^ (2 * j) / N))
    {k : ℕ} (hk8 : 8 ≤ k) (hkh : 2 * (k : ℝ) ≤ h ^ 2) {τ : ℝ} (hτ : 0 < τ)
    (a : Θ → DegQuery ι k → ℝ)
    (hlazy : ∀ θ P, |shift μ P.1 θ| ≤ τ * Real.sqrt (nullVar P.1) → a θ P = mlExt P.1 0)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree (DegQuery ι k)) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A (fun P => mlExt P.1 0) ≤ α0)
    (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    1 - α0 - α1 ≤
      q * (C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16) +
        2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * τ ^ 2))) := by
  -- per-label bad-set bound from the label-mass theorem and `sqEps_form_le`
  have hbad : ∀ P : DegQuery ι k,
      ((degBad μ τ P.1).card : ℝ) ≤ C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16) +
        2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * τ ^ 2)) * Fintype.card Θ := by
    intro P
    have hK0 : ∀ r ∈ Icc 1 k, 0 ≤ C * h ^ (2 * (qExp r * r)) / N := fun r _ =>
      div_nonneg (mul_nonneg hC (pow_nonneg (by linarith) _)) hN.le
    have hK : ∀ r ∈ Icc 1 k, FrameBound μ (qExp r * r) (C * h ^ (2 * (qExp r * r)) / N) := fun r hr =>
      hF _ (le_qExp_mul (mem_Icc.1 hr).1)
    have hlm := label_mass μ P.1 P.2 hτ (fun r => C * h ^ (2 * (qExp r * r)) / N) hK0 hK
    have hsq := sqEps_form_le hC hN hh hτ hk8 hkh (k := k)
    have hcard : (0 : ℝ) ≤ Fintype.card Θ := Nat.cast_nonneg _
    calc ((degBad μ τ P.1).card : ℝ)
        ≤ Fintype.card Θ * sqEps (fun r => C * h ^ (2 * (qExp r * r)) / N) k τ := hlm
      _ ≤ Fintype.card Θ * (C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16) +
            2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * τ ^ 2))) :=
          mul_le_mul_of_nonneg_left hsq hcard
      _ = _ * Fintype.card Θ := mul_comm _ _
  -- lazy oracle: outside the bad set the answer is the null value
  have hlazy' : ∀ (θ : Θ) (P : DegQuery ι k), θ ∉ degBad μ τ P.1 → a θ P = mlExt P.1 0 := fun θ P hθ =>
    hlazy θ P (not_lt.1 fun h => hθ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  -- the epsilon is non-negative
  have hε : 0 ≤ C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16) +
      2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * τ ^ 2)) := by
    have h0 : 0 ≤ h := by linarith
    exact mul_nonneg (div_nonneg hC hN.le) (add_nonneg (by positivity)
      (div_nonneg (mul_nonneg (by positivity) (pow_nonneg h0 _)) (by positivity)))
  exact sq_generic_alpha (fun P : DegQuery ι k => mlExt P.1 0) a (fun P => degBad μ τ P.1) hε hbad hlazy'
    ρ hρ0 hρ1 A hA hα0 hα1

/-- Degree-`k` queries with `1 ≤ k ≤ 7`. -/
theorem degree_lower_small [Nonempty Θ] (μ : Θ → ι → ℝ) {C N h : ℝ} (hC : 0 ≤ C) (hN : 0 < N)
    (hh : 1 ≤ h) (hF : ∀ j, 8 ≤ j → FrameBound μ j (C * h ^ (2 * j) / N))
    {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) {τ : ℝ} (hτ : 0 < τ)
    (a : Θ → DegQuery ι k → ℝ)
    (hlazy : ∀ θ P, |shift μ P.1 θ| ≤ τ * Real.sqrt (nullVar P.1) → a θ P = mlExt P.1 0)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1)
    (A : R → SQTree (DegQuery ι k)) {q : ℕ} (hA : ∀ r, (A r).DepthLe q) {α0 α1 : ℝ}
    (hα0 : accProb ρ A (fun P => mlExt P.1 0) ≤ α0)
    (hα1 : eθ (fun θ => 1 - accProb ρ A (a θ)) ≤ α1) :
    1 - α0 - α1 ≤ q * (C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16))) := by
  -- per-label bad-set bound from the label-mass theorem and `sqEps_form_le_small`
  have hbad : ∀ P : DegQuery ι k,
      ((degBad μ τ P.1).card : ℝ) ≤ C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16)) *
        Fintype.card Θ := by
    intro P
    have hK0 : ∀ r ∈ Icc 1 k, 0 ≤ C * h ^ (2 * (qExp r * r)) / N := fun r _ =>
      div_nonneg (mul_nonneg hC (pow_nonneg (by linarith) _)) hN.le
    have hK : ∀ r ∈ Icc 1 k, FrameBound μ (qExp r * r) (C * h ^ (2 * (qExp r * r)) / N) := fun r hr =>
      hF _ (le_qExp_mul (mem_Icc.1 hr).1)
    have hlm := label_mass μ P.1 P.2 hτ (fun r => C * h ^ (2 * (qExp r * r)) / N) hK0 hK
    have hsq := sqEps_form_le_small hC hN hh hτ hk1 hk7 (k := k)
    have hcard : (0 : ℝ) ≤ Fintype.card Θ := Nat.cast_nonneg _
    calc ((degBad μ τ P.1).card : ℝ)
        ≤ Fintype.card Θ * sqEps (fun r => C * h ^ (2 * (qExp r * r)) / N) k τ := hlm
      _ ≤ Fintype.card Θ * (C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16))) :=
          mul_le_mul_of_nonneg_left hsq hcard
      _ = _ * Fintype.card Θ := mul_comm _ _
  -- lazy oracle: outside the bad set the answer is the null value
  have hlazy' : ∀ (θ : Θ) (P : DegQuery ι k), θ ∉ degBad μ τ P.1 → a θ P = mlExt P.1 0 := fun θ P hθ =>
    hlazy θ P (not_lt.1 fun h => hθ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  -- the epsilon is non-negative
  have hε : 0 ≤ C / N * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / τ ^ 16)) :=
    mul_nonneg (div_nonneg hC hN.le) (by positivity)
  exact sq_generic_alpha (fun P : DegQuery ι k => mlExt P.1 0) a (fun P => degBad μ τ P.1) hε hbad hlazy'
    ρ hρ0 hρ1 A hA hα0 hα1

end GwExponent.Algebra
