-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpCoordTIL
import GwExponent.Algebra.XpProj

/-!
# Part Xp: Lemma STIL on the data space (package `XpSTIL`)

Source: `CROSSCORR.md` sect. 3 Lemma STIL; `TREESHARED.md` sect. 4 Lemma TIL with `R_q = 1`.

* `xp_stil`: for an orthonormal family `u`, a measurable `G : (K → ℝ) → [0,1]` of the squares and a signal `s`,
  with `Eₖ = ⟪u k, s⟫²`, `lam > 1`, `lam Eₖ < 1`:
  `∫ G(coords(Z + s)) dγ ≤ (∫ G(coords Z) dγ)^(1-1/lam) · exp(xpTilExp lam E)`.
  Plan: `xp_integral_coords_shift` on the left, `xp_integral_coords_shift` with `s = 0` (or `integral_map` with
  `xp_map_coords`) on the right, then `xp_coord_til` with `m = xpCoords u s` (`xpCoords` unfolds to `inner`).
* `xp_stil_test`: the same for the pass event of a power test, in probabilities:
  `P(Z + s ∈ pass) ≤ P(Z ∈ pass)^(1-1/lam) · exp(xpTilExp lam E)`.
  Plan: `G := T.P.indicator 1` (measurable: `measurable_one.indicator T.meas`; values in `[0,1]`; `XpSqInv` from
  `T.sqInv`); `integral_indicator_one`-type rewriting: `∫ G(coords x) dγ = (γ d).real (coords ⁻¹' T.P)`
  (`integral_indicator`, `Measure.real`, measurability of `xpCoords T.u`: continuous), and
  `{x | x + s ∈ T.passSet} = (fun x => xpCoords T.u (x + s)) ⁻¹' T.P` (`XpPowerTest.passSet`, `Set.preimage`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

open GwExponent

theorem xp_stil {d : ℕ} {K : Type*} [Fintype K] (u : K → Sp d) (hu : Orthonormal ℝ u)
    (G : (K → ℝ) → ℝ) (hG : Measurable G) (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (hsq : XpSqInv G) (s : Sp d) {lam : ℝ} (hlam : 1 < lam)
    (hE : ∀ k, lam * inner ℝ (u k) s ^ 2 < 1) :
    ∫ x, G (xpCoords u (x + s)) ∂(γ d) ≤
      (∫ x, G (xpCoords u x) ∂(γ d)) ^ (1 - 1 / lam) *
        Real.exp (xpTilExp lam fun k => inner ℝ (u k) s ^ 2) := by
  have hc : Continuous (xpCoords u) := by
    unfold xpCoords
    fun_prop
  have hR : ∫ x, G (xpCoords u x) ∂(γ d) = ∫ y, G y ∂(xpStdPi K) := by
    rw [← xp_map_coords u hu, integral_map hc.aemeasurable hG.aestronglyMeasurable]
  rw [xp_integral_coords_shift u hu G hG s, hR]
  exact xp_coord_til G hG hG0 hG1 hsq (xpCoords u s) hlam hE

theorem xp_stil_test {d : ℕ} (T : XpPowerTest d) (s : Sp d) {lam : ℝ} (hlam : 1 < lam)
    (hE : ∀ k, lam * inner ℝ (T.u k) s ^ 2 < 1) :
    (γ d).real {x | x + s ∈ T.passSet} ≤
      ((γ d).real T.passSet) ^ (1 - 1 / lam) *
        Real.exp (xpTilExp lam fun k => inner ℝ (T.u k) s ^ 2) := by
  classical
  set G : (T.K → ℝ) → ℝ := T.P.indicator 1 with hGdef
  have hGm : Measurable G := measurable_one.indicator T.meas
  have hc : Continuous (xpCoords T.u) := by
    unfold xpCoords
    fun_prop
  have hint : ∀ t : Sp d, ∫ x, G (xpCoords T.u (x + t)) ∂(γ d) =
      (γ d).real {x | x + t ∈ T.passSet} := by
    intro t
    have hmeas : MeasurableSet {x | x + t ∈ T.passSet} :=
      (T.meas.preimage hc.measurable).preimage (measurable_id.add_const t)
    have : (fun x => G (xpCoords T.u (x + t))) =
        {x | x + t ∈ T.passSet}.indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases h : x + t ∈ T.passSet
      · have h' : xpCoords T.u (x + t) ∈ T.P := h
        simp [hGdef, h, h']
      · have h' : xpCoords T.u (x + t) ∉ T.P := h
        simp [hGdef, h, h']
    rw [this, integral_indicator hmeas]
    simp [Measure.real]
  have h0 : (γ d).real {x | x + 0 ∈ T.passSet} = (γ d).real T.passSet := by simp
  have key := xp_stil T.u T.orth G hGm
    (fun y => by by_cases h : y ∈ T.P <;> simp [hGdef, h])
    (fun y => by by_cases h : y ∈ T.P <;> simp [hGdef, h])
    (fun y y' h => by
      have := T.sqInv y y' h
      by_cases h1 : y ∈ T.P
      · have h2 : y' ∈ T.P := this.1 h1
        simp [hGdef, h1, h2]
      · have h2 : y' ∉ T.P := fun h2 => h1 (this.2 h2)
        simp [hGdef, h1, h2])
    s hlam hE
  rw [hint s] at key
  have h00 : ∫ x, G (xpCoords T.u x) ∂(γ d) = (γ d).real T.passSet := by
    have := hint 0
    simp only [add_zero] at this
    rw [this]
    simp
  rw [h00] at key
  exact key

end GwExponent.Algebra
