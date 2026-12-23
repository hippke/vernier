-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpSearchPow
import GwExponent.Algebra.XpSegPT
import GwExponent.Algebra.XpSegCap

/-!
# Part Xp: search theorem for segment-power tests, explicit (package `XpSegSearch`)

Source: `TREESHARED.md` Thm TS-thr (any number and lengths of segments, adaptive routing, rare-candidate follow-up),
with `R` (not `R⁴`) from `CROSSCORR.md` sect. 3.

`xp_search_segments`: tests `1{(‖P_{V q} x‖²)_q ∈ B}` (`XpSegTest`) with segment dimensions `≤ R`, a signal family
with `‖s l‖² ≤ H` and a flat envelope: label-independent segment energy caps `‖P_{V q} s l‖² ≤ e_q`, `∑_q e_q ≤ H`
(per fail-path test), pair-response moments `≤ F` of order `m`. Then for all `0 < ε < L`, `2ε ≤ H`:
  `(1 - α)₊ (π - e^{3ε/2} α)₊ ≤ (R H F (H L/ε²)^(m+1) + e^{3ε/2 - L}) · E₀[cost]`.
No dependence on the number of segments or their lengths.

Plan: for every `j` take the power test `P j` of `xp_segTest_powerTest (bank j)` (`Classical.choose`), same pass
event, with `seg`, `u k ∈ V (seg k)` and `#{k | seg k = q} = finrank (V q) ≤ R`. Caps: `cap k := e (seg k)` with
`e` from `henv` (`xp_cap_of_segEnergy`); `e_q ≥ 0` (pick any label: `μ` is a probability measure, so `Λ` is
nonempty; `e_q ≥ ‖P s‖² ≥ 0`); `∑ cap ≤ R H` (`xp_sum_cap_le`). Apply `xp_search_powerTests` with `Rc = R H`
(`0 ≤ R H`: `hR`, `H ≥ 2ε > 0`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem xp_search_segments {d : ℕ} {ι : Type*} {Λ : Type*} [MeasurableSpace Λ]
    (S : XpSearch d ι) (bank : ι → XpSegTest d) (hpass : ∀ j, S.pass j = (bank j).passSet)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s)
    {ε L H R F α π : ℝ} (m : ℕ) (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hR : 0 ≤ R)
    (hF : 0 ≤ F) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hdim : ∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R)
    (henv : ∀ j ∈ S.failSet, ∃ e : Fin (bank j).Q → ℝ,
      (∀ q l, ‖((bank j).V q).starProjection (s l)‖ ^ 2 ≤ e q) ∧ ∑ q, e q ≤ H)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F)
    (hα0 : 0 ≤ α)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * α) ≤
      ENNReal.ofReal (xpMass (R * H) F ε H L m + Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  -- every segment test is a power test with the same pass event (`xp_segTest_powerTest`)
  choose P hP seg hseg hcard using fun j => xp_segTest_powerTest (bank j)
  have hpassP : ∀ j, S.pass j = (P j).passSet := fun j => (hpass j).trans (hP j).symm
  -- the segment energy caps `e j` of the fail-path tests
  choose e he hpos using henv
  -- `Λ` is nonempty since `μ` is a probability measure, so the caps are nonnegative
  obtain ⟨l0, -⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
  have hcap : ∀ j ∈ S.failSet, ∃ cap : (P j).K → ℝ,
      (∀ k l, inner ℝ ((P j).u k) (s l) ^ 2 ≤ cap k) ∧ ∑ k, cap k ≤ R * H := by
    intro j hj
    have he0 : ∀ q, 0 ≤ e j hj q := fun q => le_trans (sq_nonneg _) (he j hj q l0)
    refine ⟨fun k => e j hj (seg j k), ?_, ?_⟩
    · intro k l
      exact xp_cap_of_segEnergy (P j) (bank j).V (seg j) (hseg j) s (e j hj) (he j hj) k l
    · exact xp_sum_cap_le (seg j) (e j hj) he0 hR
        (fun q => by rw [hcard j q]; exact hdim j hj q) (hpos j hj)
  have hRH : 0 ≤ R * H := mul_nonneg hR (by linarith)
  exact xp_search_powerTests S P hpassP μ s hs m hε hεL hH hRH hF hen hcap hmom hα0 hα hπ

end GwExponent.Algebra
