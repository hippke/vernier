-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpFoot
import GwExponent.Algebra.XpMass

/-!
# Part Xp: the footprint of a power test, both halves (package `XpFootprint`)

Source: `TREESHARED.md` sect. 4 footprint corollary + `CROSSCORR.md` sect. 3 Lemma STIL (Application 2).

`xp_footprint`: for a power test `T`, a signal family with `‖s l‖² ≤ H`, direction caps with `∑ cap ≤ Rc` and
pair-response moments `≤ F` of order `m`: off the label set `E = xpFootSet T s cap s*` (`s* = ε²/(H L)`) the detection
probability is at most `e^{3ε/2} P₀(T) + e^{3ε/2 - L}`, and `μ(E) ≤ Rc F (H L/ε²)^(m+1)`.

Plan: first half `xp_powerTest_footprint_off`; second half `xp_footSet_measure_le` with `σ = xpSStar ε H L > 0`
(`xp_lam_sStar`) and `xp_mass_eq`.
-/

open MeasureTheory

namespace GwExponent.Algebra

open GwExponent

theorem xp_footprint {d : ℕ} {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (T : XpPowerTest d) (s : Λ → Sp d) (hs : Measurable s)
    (cap : T.K → ℝ) (hcap : ∀ k l, inner ℝ (T.u k) (s l) ^ 2 ≤ cap k) {ε H L Rc F : ℝ} (m : ℕ)
    (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hRc : ∑ k, cap k ≤ Rc) (hF : 0 ≤ F)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F) :
    (∀ l ∉ xpFootSet T s cap (xpSStar ε H L),
      γ d {x | x + s l ∈ T.passSet} ≤
        ENNReal.ofReal (Real.exp (3 * ε / 2)) * γ d T.passSet +
          ENNReal.ofReal (Real.exp (3 * ε / 2 - L))) ∧
      μ (xpFootSet T s cap (xpSStar ε H L)) ≤ ENNReal.ofReal (xpMass Rc F ε H L m) := by
  -- the threshold `s* = xpSStar ε H L` is positive (`xp_lam_sStar`)
  have hσ : 0 < xpSStar ε H L := (xp_lam_sStar hε hεL hH).2.2.2.2
  refine ⟨xp_powerTest_footprint_off T s cap hcap hε hεL hH hen, ?_⟩
  -- Markov and counting bound on the footprint set, then the mass identity
  have hmass := xp_footSet_measure_le μ T s hs cap hcap hRc hF hσ m hmom
  rw [xp_mass_eq] at hmass
  exact hmass

end GwExponent.Algebra
