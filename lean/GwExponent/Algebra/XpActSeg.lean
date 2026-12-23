-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpAct
import GwExponent.Algebra.XpSegSearch

/-!
# Part Xp: positive-activation searches over segment-power tests, explicit (package `XpActSeg`)

`xp_actSearch_segments`: the analogue of `xp_search_segments` for the paper's search model (`XpActSearch`):
first-stage (unconditional) tests are segment-power tests with dimensions `≤ R` and flat signal envelope; budget
`∑_{uncond} P₀(T_j) ≤ α̂`; alarm-event probability `≤ α`; then
  `(1 - α)₊ (π - e^{3ε/2} α̂)₊ ≤ (R H F (H L/ε²)^(m+1) + e^{3ε/2 - L}) · E₀[cost]`.

Plan: identical to `xp_search_segments` / `xp_search_powerTests` with `xpAct_bound` in place of `xpSearch_bound`:
power tests from `xp_segTest_powerTest`, caps from `xp_cap_of_segEnergy` and `xp_sum_cap_le`, footprint sets
`xpFootSet` with `xp_footSet_measurable`, `xp_footSet_measure_le`, `xp_mass_eq`, per-label bound
`xp_powerTest_footprint_off`, pass events measurable (`XpPowerTest.meas` and continuity of `xpCoords`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem xp_actSearch_segments {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Type*}
    [MeasurableSpace Λ] (S : XpActSearch d ι) (bank : ι → XpSegTest d)
    (hpass : ∀ j, S.pass j = (bank j).passSet)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s)
    {ε L H R F α αh π : ℝ} (m : ℕ) (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hR : 0 ≤ R)
    (hF : 0 ≤ F) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hdim : ∀ j ∈ S.uncond, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R)
    (henv : ∀ j ∈ S.uncond, ∃ e : Fin (bank j).Q → ℝ,
      (∀ q l, ‖((bank j).V q).starProjection (s l)‖ ^ 2 ≤ e q) ∧ ∑ q, e q ≤ H)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F)
    (hαh0 : 0 ≤ αh)
    (hαh : ∑ j ∈ S.uncond, γ d (S.pass j) ≤ ENNReal.ofReal αh)
    (hα : γ d S.alarmSet ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * αh) ≤
      ENNReal.ofReal (xpMass (R * H) F ε H L m + Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  classical
  have hH0 : 0 < H := by linarith
  have hL0 : 0 < L := by linarith
  have hσ : 0 < xpSStar ε H L := div_pos (pow_pos hε 2) (mul_pos hH0 hL0)
  have hδ : 0 ≤ xpMass (R * H) F ε H L m := by
    unfold xpMass
    exact mul_nonneg (mul_nonneg (mul_nonneg hR (by linarith)) hF)
      (pow_nonneg (div_nonneg (mul_nonneg hH0.le hL0.le) (sq_nonneg ε)) _)
  -- one power test per segment test, with the same pass event and the segment map
  have hP : ∀ j, ∃ P : XpPowerTest d, P.passSet = (bank j).passSet ∧
      ∃ seg : P.K → Fin (bank j).Q, (∀ k, P.u k ∈ (bank j).V (seg k)) ∧
        ∀ q, ((Finset.univ.filter fun k => seg k = q).card : ℝ) = Module.finrank ℝ ((bank j).V q) :=
    fun j => xp_segTest_powerTest (bank j)
  choose P hPpass seg hsegU hcard using hP
  -- direction caps from the segment energy caps
  obtain ⟨l0⟩ : Nonempty Λ := Measure.nonempty_of_neZero μ
  have hcapEx : ∀ j, ∃ cap : (P j).K → ℝ, j ∈ S.uncond →
      (∀ k l, inner ℝ ((P j).u k) (s l) ^ 2 ≤ cap k) ∧ ∑ k, cap k ≤ R * H := by
    intro j
    by_cases hj : j ∈ S.uncond
    · obtain ⟨e, he, hsum⟩ := henv j hj
      have he0 : ∀ q, 0 ≤ e q := fun q => (sq_nonneg _).trans (he q l0)
      have hcapj := xp_cap_of_segEnergy (P j) (bank j).V (seg j) (hsegU j) s e he
      have hRq : ∀ q, ((Finset.univ.filter fun k => seg j k = q).card : ℝ) ≤ R := fun q => by
        rw [hcard j q]; exact hdim j hj q
      exact ⟨fun k => e (seg j k), fun _ => ⟨hcapj, xp_sum_cap_le (seg j) e he0 hR hRq hsum⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hj⟩
  choose cap hcap using hcapEx
  -- measurability of the pass events
  have hpassM : ∀ j, MeasurableSet (S.pass j) := by
    intro j
    rw [hpass j, ← hPpass j]
    have hc : ∀ k, Continuous fun x : Sp d => inner ℝ ((P j).u k) x :=
      fun k => continuous_const.inner continuous_id
    have hmeas : Measurable (xpCoords (P j).u) := measurable_pi_iff.mpr fun k => (hc k).measurable
    exact (P j).meas.preimage hmeas
  -- footprint masses of the unconditional tests
  have hmass : ∀ j ∈ S.uncond, μ (xpFootSet (P j) s (cap j) (xpSStar ε H L)) ≤
      ENNReal.ofReal (xpMass (R * H) F ε H L m) := by
    intro j hj
    have h := xp_footSet_measure_le μ (P j) s hs (cap j) (hcap j hj).1 (hcap j hj).2 hF hσ m hmom
    rw [xp_mass_eq (R * H) F ε H L m] at h
    exact h
  have hfoot : ∀ j ∈ S.uncond, ∀ l ∉ xpFootSet (P j) s (cap j) (xpSStar ε H L),
      γ d {x | x + s l ∈ S.pass j} ≤
        ENNReal.ofReal (Real.exp (3 * ε / 2)) * γ d (S.pass j) +
          ENNReal.ofReal (Real.exp (3 * ε / 2 - L)) := by
    intro j hj l hl
    rw [hpass j, ← hPpass j]
    exact xp_powerTest_footprint_off (P j) s (cap j) (hcap j hj).1 hε hεL hH hen l hl
  exact xpAct_bound S hpassM μ s (fun j => xpFootSet (P j) s (cap j) (xpSStar ε H L))
    (fun j => xp_footSet_measurable (P j) s hs (cap j) _)
    (c := Real.exp (3 * ε / 2)) (ξ := Real.exp (3 * ε / 2 - L)) (δ := xpMass (R * H) F ε H L m)
    (Real.exp_pos _).le (Real.exp_pos _).le hδ hmass hfoot hαh0 hαh hα hπ

end GwExponent.Algebra
