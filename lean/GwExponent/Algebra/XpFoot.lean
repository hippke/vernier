-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpSTIL

/-!
# Part Xp: the footprint corollary of Lemma TIL (package `XpFoot`)

Source: `TREESHARED.md` sect. 4, "Footprint corollary": with `lam := ln(1/p)/ε` and `s* := ε²/(h² ln(1/p))`,
if `max_q E_q ≤ s*` then `P_θ(T) ≤ e^{2ε} p`. Here (deviation, see report): the level `L` is a free parameter that
replaces `ln(1/p)`; no lower bound on the false-alarm probability `p` is needed: tests rarer than `e^{-L}` are charged
the additive floor `e^{-L}`; and the constant is `e^{3ε/2}` (the note's `e^{2ε}` is a weaker rounding).

Statement (`xp_powerTest_footprint_real`): for a power test `T`, a signal `s` with `‖s‖² ≤ H`, parameters
`0 < ε < L`, `2ε ≤ H`, if every direction carries energy `⟪u k, s⟫² ≤ s* = ε²/(H L)` then
  `P(Z + s ∈ pass) ≤ e^{3ε/2} max(P(Z ∈ pass), e^{-L})`.
Plan: `lam := L/ε` (`xp_lam_sStar`: `lam > 1`, `lam s* ≤ 1/2`, `lam s* H/2 = ε/2`, `1 - 1/lam = 1 - ε/L`);
`xp_stil_test` with `lam`, condition `lam Eₖ ≤ lam s* ≤ 1/2 < 1`; `xp_tilExp_le` with `σ = s*` and
`∑ₖ Eₖ ≤ ‖s‖² ≤ H` (Bessel: `Orthonormal.sum_inner_products_le` with `Finset.univ`, `Real.norm_eq_abs`, `sq_abs`)
gives `exp(xpTilExp) ≤ e^{ε/2}`; `xp_rpow_le_max` gives `p^(1-ε/L) ≤ e^ε max(p, e^{-L})`; multiply
(`mul_le_mul`, `Real.exp_add`, `ring_nf` on `ε + ε/2 = 3ε/2`).

`xp_powerTest_footprint`: the same in `ℝ≥0∞` with `max ≤ sum`: `γ{x + s ∈ pass} ≤ e^{3ε/2} γ(pass) + e^{3ε/2 - L}`
(`Measure.real`, `ENNReal.ofReal_toReal` (`measure_ne_top`), `ENNReal.ofReal_add`, `ENNReal.ofReal_mul`).

`xp_powerTest_footprint_off`: label version with caps: off `xpFootSet T s cap s*` every direction carries at most
`s*` (either `cap k ≤ s*` and `Eₖ(l) ≤ cap k`, or directly `Eₖ(l) ≤ s*`), so the previous lemma applies.
-/

open MeasureTheory

namespace GwExponent.Algebra

open GwExponent

/-- Bessel for the energies: the squared coordinates of `s` along an orthonormal family sum to at most `‖s‖²`. -/
private theorem xp_sum_sq_inner_le {d : ℕ} {K : Type*} [Fintype K] (u : K → Sp d) (hu : Orthonormal ℝ u)
    (s : Sp d) : ∑ k, inner ℝ (u k) s ^ 2 ≤ ‖s‖ ^ 2 := by
  have h := hu.sum_inner_products_le (s := Finset.univ) (x := s)
  simpa [Real.norm_eq_abs, sq_abs] using h

theorem xp_powerTest_footprint_real {d : ℕ} (T : XpPowerTest d) (s : Sp d) {ε H L : ℝ}
    (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hs : ‖s‖ ^ 2 ≤ H)
    (hsmall : ∀ k, inner ℝ (T.u k) s ^ 2 ≤ xpSStar ε H L) :
    (γ d).real {x | x + s ∈ T.passSet} ≤
      Real.exp (3 * ε / 2) * max ((γ d).real T.passSet) (Real.exp (-L)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := xp_lam_sStar hε hεL hH
  have hL0 : 0 ≤ L / ε := div_nonneg (by linarith) hε.le
  -- Lemma TIL on the real-valued test with `lam = L / ε`
  have hE : ∀ k, L / ε * inner ℝ (T.u k) s ^ 2 < 1 := fun k => by
    have := mul_le_mul_of_nonneg_left (hsmall k) hL0
    linarith
  have hstil := xp_stil_test T s h4 hE
  rw [h3] at hstil
  -- the energies are small, so the exponent is at most `ε / 2`
  have hsum : ∑ k, inner ℝ (T.u k) s ^ 2 ≤ H := (xp_sum_sq_inner_le T.u T.orth s).trans hs
  have htil : xpTilExp (L / ε) (fun k => inner ℝ (T.u k) s ^ 2) ≤ ε / 2 :=
    (xp_tilExp_le (fun k => inner ℝ (T.u k) s ^ 2) hL0 h5.le (by linarith) (fun k => sq_nonneg _)
      hsmall hsum h1).trans h2.le
  have hexp : Real.exp (xpTilExp (L / ε) (fun k => inner ℝ (T.u k) s ^ 2)) ≤ Real.exp (ε / 2) :=
    Real.exp_le_exp.mpr htil
  -- Lemma `p^(1 - ε/L) ≤ e^ε max(p, e^{-L})`
  have hp : 0 ≤ (γ d).real T.passSet := measureReal_nonneg
  have hpow := xp_rpow_le_max hp hε hεL
  have hmax : 0 ≤ max ((γ d).real T.passSet) (Real.exp (-L)) :=
    le_trans hp (le_max_left _ _)
  have hsplit : Real.exp (3 * ε / 2) = Real.exp ε * Real.exp (ε / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (γ d).real {x | x + s ∈ T.passSet}
      ≤ ((γ d).real T.passSet) ^ (1 - ε / L) *
          Real.exp (xpTilExp (L / ε) (fun k => inner ℝ (T.u k) s ^ 2)) := hstil
    _ ≤ (Real.exp ε * max ((γ d).real T.passSet) (Real.exp (-L))) * Real.exp (ε / 2) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hmax)
    _ = Real.exp (3 * ε / 2) * max ((γ d).real T.passSet) (Real.exp (-L)) := by
        rw [hsplit]; ring

theorem xp_powerTest_footprint {d : ℕ} (T : XpPowerTest d) (s : Sp d) {ε H L : ℝ}
    (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hs : ‖s‖ ^ 2 ≤ H)
    (hsmall : ∀ k, inner ℝ (T.u k) s ^ 2 ≤ xpSStar ε H L) :
    γ d {x | x + s ∈ T.passSet} ≤
      ENNReal.ofReal (Real.exp (3 * ε / 2)) * γ d T.passSet +
        ENNReal.ofReal (Real.exp (3 * ε / 2 - L)) := by
  have hreal := xp_powerTest_footprint_real T s hε hεL hH hs hsmall
  have hp : 0 ≤ (γ d).real T.passSet := measureReal_nonneg
  have hc : 0 ≤ Real.exp (3 * ε / 2) := (Real.exp_pos _).le
  have hcq : Real.exp (3 * ε / 2) * Real.exp (-L) = Real.exp (3 * ε / 2 - L) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  -- `max p q ≤ p + q`, so the real bound splits into a product term and an additive floor
  have hkey : Real.exp (3 * ε / 2) * max ((γ d).real T.passSet) (Real.exp (-L))
      ≤ Real.exp (3 * ε / 2) * (γ d).real T.passSet + Real.exp (3 * ε / 2 - L) := by
    have hmax : max ((γ d).real T.passSet) (Real.exp (-L)) ≤
        (γ d).real T.passSet + Real.exp (-L) :=
      max_le (by linarith [(Real.exp_pos (-L))]) (by linarith [(Real.exp_pos (-L))])
    calc Real.exp (3 * ε / 2) * max ((γ d).real T.passSet) (Real.exp (-L))
        ≤ Real.exp (3 * ε / 2) * ((γ d).real T.passSet + Real.exp (-L)) :=
          mul_le_mul_of_nonneg_left hmax hc
      _ = Real.exp (3 * ε / 2) * (γ d).real T.passSet + Real.exp (3 * ε / 2) * Real.exp (-L) := by
          ring
      _ = Real.exp (3 * ε / 2) * (γ d).real T.passSet + Real.exp (3 * ε / 2 - L) := by
          rw [hcq]
  have hA : γ d {x | x + s ∈ T.passSet} = ENNReal.ofReal ((γ d).real {x | x + s ∈ T.passSet}) :=
    (ofReal_measureReal (measure_ne_top _ _)).symm
  have hpE : γ d T.passSet = ENNReal.ofReal ((γ d).real T.passSet) :=
    (ofReal_measureReal (measure_ne_top _ _)).symm
  calc γ d {x | x + s ∈ T.passSet}
      = ENNReal.ofReal ((γ d).real {x | x + s ∈ T.passSet}) := hA
    _ ≤ ENNReal.ofReal (Real.exp (3 * ε / 2) * max ((γ d).real T.passSet) (Real.exp (-L))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal (Real.exp (3 * ε / 2) * (γ d).real T.passSet + Real.exp (3 * ε / 2 - L)) :=
        ENNReal.ofReal_le_ofReal hkey
    _ = ENNReal.ofReal (Real.exp (3 * ε / 2) * (γ d).real T.passSet) +
          ENNReal.ofReal (Real.exp (3 * ε / 2 - L)) :=
        ENNReal.ofReal_add (mul_nonneg hc hp) (Real.exp_pos _).le
    _ = ENNReal.ofReal (Real.exp (3 * ε / 2)) * γ d T.passSet +
          ENNReal.ofReal (Real.exp (3 * ε / 2 - L)) := by
        rw [ENNReal.ofReal_mul hc, hpE]

theorem xp_powerTest_footprint_off {d : ℕ} {Λ : Type*} (T : XpPowerTest d) (s : Λ → Sp d)
    (cap : T.K → ℝ) (hcap : ∀ k l, inner ℝ (T.u k) (s l) ^ 2 ≤ cap k) {ε H L : ℝ}
    (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hs : ∀ l, ‖s l‖ ^ 2 ≤ H) :
    ∀ l ∉ xpFootSet T s cap (xpSStar ε H L),
      γ d {x | x + s l ∈ T.passSet} ≤
        ENNReal.ofReal (Real.exp (3 * ε / 2)) * γ d T.passSet +
          ENNReal.ofReal (Real.exp (3 * ε / 2 - L)) := by
  intro l hl
  apply xp_powerTest_footprint T (s l) hε hεL hH (hs l)
  -- off the footprint set, every direction carries at most `s*`
  simp only [xpFootSet, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hl
  intro k
  rcases le_or_gt (cap k) (xpSStar ε H L) with hk | hk
  · exact (hcap k l).trans hk
  · exact hl k hk

end GwExponent.Algebra
