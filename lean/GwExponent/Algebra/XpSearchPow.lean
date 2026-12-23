-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpSearchBound
import GwExponent.Algebra.XpFoot
import GwExponent.Algebra.XpMass

/-!
# Part Xp: search theorem for banks of power tests, explicit (package `XpSearchPow`)

Source: `TREESHARED.md` Thm TS-thr, with the `R⁴ → R` improvement of `CROSSCORR.md` sect. 3 (Lemma STIL) and the
pair-response moment count (`XpMass`).

`xp_search_powerTests`: a search (`XpSearch`, alarm only via an evaluated passing test, adaptive after the first
pass) whose tests are power tests (`XpPowerTest`: functions of one-dimensional powers of orthonormal families),
facing a signal family `s` with `‖s l‖² ≤ H`, direction caps `⟪u k, s l⟫² ≤ cap k` with `∑ₖ cap k ≤ Rc` for every
fail-path test, and pair-response moments `∫ (response g (s l))^m dμ ≤ F` for all gates, satisfies for all
`0 < ε < L`, `2ε ≤ H`:
  `(1 - α)₊ (π - e^{3ε/2} α)₊ ≤ (Rc F (H L/ε²)^(m+1) + e^{3ε/2 - L}) · E₀[cost]`.

Plan: for `j ∈ failSet` choose the caps (`Classical.choose (hcap j hj)`), else anything (`fun _ => 0`; use `dite`);
`E j := xpFootSet (bank j) s cap_j (xpSStar ε H L)` (or `∅` off `failSet`), measurable (`xp_footSet_measurable`).
Mass: `xp_footSet_measure_le` with `σ = s* = ε²/(HL) > 0` (`xp_lam_sStar`); `Rc F / s*^(m+1) = xpMass Rc F ε H L m`
(`unfold xpMass xpSStar`, `div_pow`, `field_simp`). Per-label bound off `E j`: `xp_powerTest_footprint_off`
(rewrite `S.pass j = (bank j).passSet` with `hpass`). Pass events measurable: `(bank j).meas.preimage` with
continuity of `xpCoords`. Conclude with `xpSearch_bound` (`c = e^{3ε/2}`, `ξ = e^{3ε/2 - L}`,
`δ = xpMass …`, nonnegativity from `hRc`, `hF`, `Real.exp_pos`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

/-- The search theorem for power-test banks under the extra side condition `0 ≤ α`.
STATEMENT ISSUE (rule 6, repaired 2026-12-23 by adding `(hα0 : 0 ≤ α)` to `xp_search_powerTests`): without it the
statement is false for `α < 0`
(machine-checked counterexample: `d = 1`, one empty test on the fail path, `s = 0`, `ε = 1`, `L = H = 2`,
`Rc = F = π = 0`, `m = 1`, `α = -1` gives `2 e^{3/2} ≤ e^{-1/2}`). This lemma is the corrected form. -/
theorem xp_search_powerTests_of_nonneg {d : ℕ} {ι : Type*} {Λ : Type*} [MeasurableSpace Λ]
    (S : XpSearch d ι) (bank : ι → XpPowerTest d) (hpass : ∀ j, S.pass j = (bank j).passSet)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s)
    {ε L H Rc F α π : ℝ} (m : ℕ) (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hRc : 0 ≤ Rc)
    (hF : 0 ≤ F) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hcap : ∀ j ∈ S.failSet, ∃ cap : (bank j).K → ℝ,
      (∀ k l, inner ℝ ((bank j).u k) (s l) ^ 2 ≤ cap k) ∧ ∑ k, cap k ≤ Rc)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) (_hα0 : 0 ≤ α) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * α) ≤
      ENNReal.ofReal (xpMass Rc F ε H L m + Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  classical
  obtain ⟨-, -, -, -, hσ⟩ := xp_lam_sStar hε hεL hH
  have hL : 0 < L := hε.trans hεL
  have hH0 : 0 < H := by linarith
  -- the caps: chosen on the fail path, zero elsewhere
  let cap : ∀ j, (bank j).K → ℝ := fun j =>
    if hj : j ∈ S.failSet then Classical.choose (hcap j hj) else fun _ => 0
  have hcapj : ∀ j (hj : j ∈ S.failSet), cap j = Classical.choose (hcap j hj) := by
    intro j hj; simp [cap, hj]
  let E : ι → Set Λ := fun j => xpFootSet (bank j) s (cap j) (xpSStar ε H L)
  have hpassM : ∀ j, MeasurableSet (S.pass j) := by
    intro j
    rw [hpass j]
    refine (bank j).meas.preimage ?_
    have : Continuous (xpCoords (bank j).u) := by
      unfold xpCoords
      exact continuous_pi fun k => continuous_const.inner continuous_id
    exact this.measurable
  have hδ : 0 ≤ xpMass Rc F ε H L m := by
    unfold xpMass
    exact mul_nonneg (mul_nonneg hRc hF) (pow_nonneg (div_nonneg (mul_nonneg hH0.le hL.le)
      (sq_nonneg _)) _)
  refine xpSearch_bound S hpassM μ s E
    (fun j => xp_footSet_measurable _ s hs _ _) (Real.exp_pos _).le (Real.exp_pos _).le hδ
    ?_ ?_ _hα0 hα hπ
  · intro j hj
    have h := Classical.choose_spec (hcap j hj)
    show μ (xpFootSet (bank j) s (cap j) (xpSStar ε H L)) ≤ _
    rw [hcapj j hj, ← xp_mass_eq]
    exact xp_footSet_measure_le μ (bank j) s hs _ h.1 h.2 hF hσ m hmom
  · intro j hj l hl
    have h := Classical.choose_spec (hcap j hj)
    rw [hpass j]
    have hl' : l ∉ xpFootSet (bank j) s (Classical.choose (hcap j hj)) (xpSStar ε H L) := by
      rw [← hcapj j hj]; exact hl
    exact xp_powerTest_footprint_off (bank j) s _ h.1 hε hεL hH hen l hl'

theorem xp_search_powerTests {d : ℕ} {ι : Type*} {Λ : Type*} [MeasurableSpace Λ]
    (S : XpSearch d ι) (bank : ι → XpPowerTest d) (hpass : ∀ j, S.pass j = (bank j).passSet)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s)
    {ε L H Rc F α π : ℝ} (m : ℕ) (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hRc : 0 ≤ Rc)
    (hF : 0 ≤ F) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hcap : ∀ j ∈ S.failSet, ∃ cap : (bank j).K → ℝ,
      (∀ k l, inner ℝ ((bank j).u k) (s l) ^ 2 ≤ cap k) ∧ ∑ k, cap k ≤ Rc)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F)
    (hα0 : 0 ≤ α)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * α) ≤
      ENNReal.ofReal (xpMass Rc F ε H L m + Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  exact xp_search_powerTests_of_nonneg S bank hpass μ s hs m hε hεL hH hRc hF hen hcap hmom hα hπ hα0

end GwExponent.Algebra
