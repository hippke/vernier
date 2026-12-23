-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpSTIL
import GwExponent.Algebra.XpSegPT

/-!
# Part Xp: Lemma TIL for segment powers, the note's form (package `XpSegTIL`)

Source: `TREESHARED.md` sect. 4, Lemma TIL: for mutually orthogonal subspaces `V_q` (dimension `R_q`), a test
`T = 1{(‖P_{V_q} X‖²)_q ∈ B}` and `E_q = ‖P_{V_q} s‖²`, for every `lam > 1` with `lam E_q < R_q`:
  `P_s(T) ≤ P_0(T)^(1 - 1/lam) exp(lam ∑_q E_q² / (4 R_q (1 - lam E_q/R_q)))`.
TRUE probabilities, no Chernoff proxy. (The note allows `lam ≥ 1`; at `lam = 1` the bound is trivial up to the
convention `0^0 = 1`, so `lam > 1` loses nothing.)

* `xp_seg_til`. Plan: `u := xpSigmaBasis V s` (balanced for the signal `s`), orthonormal (`xp_sigma_orthonormal`).
  `G y := B.indicator 1 (xpSegSum Sigma.fst y)`: measurable (`measurable_xpSegSum`), values in `[0,1]`, a function of
  the squares (`xpSegSum_congr`). By `xp_segPow_eq`, `{x | xpSegPow V (x + s) ∈ B}` and `{x | xpSegPow V x ∈ B}` are
  the events `G(coords(x + s)) = 1`, `G(coords x) = 1`, so their probabilities are `∫ G(coords(·+s))`, `∫ G(coords ·)`
  (`integral_indicator_one`-style: `Measure.real`, `integral_indicator`, measurability via continuity of
  `xpCoords`). Apply `xp_stil`: `Eₖ = ⟪u k, s⟫² = E_{k.1}/R_{k.1}` (`xp_sigmaBasis_balanced`), so `lam Eₖ < 1` from
  `hE`, and `xpTilExp lam E = ∑_q R_q · lam (E_q/R_q)²/(4(1 - lam E_q/R_q)) = lam ∑_q E_q²/(4 R_q (1 - lam E_q/R_q))`
  (`Fintype.sum_sigma`, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `field_simp`; `R_q > 0` from
  `hE` and `E_q ≥ 0`).
-/

open MeasureTheory

namespace GwExponent.Algebra

open GwExponent

theorem xp_seg_til {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d))
    (horth : Pairwise fun q q' => (V q).IsOrtho (V q')) (B : Set (Fin Q → ℝ))
    (hB : MeasurableSet B) (s : Sp d) {lam : ℝ} (hlam : 1 < lam)
    (hE : ∀ q, lam * ‖(V q).starProjection s‖ ^ 2 < Module.finrank ℝ (V q)) :
    (γ d).real {x | xpSegPow V (x + s) ∈ B} ≤
      ((γ d).real {x | xpSegPow V x ∈ B}) ^ (1 - 1 / lam) *
        Real.exp (lam * ∑ q, (‖(V q).starProjection s‖ ^ 2) ^ 2 /
          (4 * Module.finrank ℝ (V q) *
            (1 - lam * ‖(V q).starProjection s‖ ^ 2 / Module.finrank ℝ (V q)))) := by
  classical
  set u := xpSigmaBasis V s with hu
  set T : XpPowerTest d := XpPowerTest.ofSegments (K := Σ q : Fin Q, Fin (Module.finrank ℝ (V q))) u
    (xp_sigma_orthonormal V horth s) Sigma.fst B hB with hT
  have hpass : ∀ t : Sp d, {x | x + t ∈ T.passSet} = {x | xpSegPow V (x + t) ∈ B} := by
    intro t
    ext x
    simp only [Set.mem_ofPred_eq, xp_segPow_eq V s (x + t)]
    exact Iff.rfl
  have hpass0 : T.passSet = {x | xpSegPow V x ∈ B} := by
    ext x
    simp only [Set.mem_ofPred_eq, xp_segPow_eq V s x]
    exact Iff.rfl
  have hR : ∀ q, (0 : ℝ) < Module.finrank ℝ (V q) := by
    intro q
    have h1 := hE q
    have h2 : (0 : ℝ) ≤ lam * ‖(V q).starProjection s‖ ^ 2 := by positivity
    linarith
  have key := xp_stil_test T s hlam (fun k => by
    have : inner ℝ (T.u k) s ^ 2 = ‖(V k.1).starProjection s‖ ^ 2 / Module.finrank ℝ (V k.1) :=
      xp_sigmaBasis_balanced V s k
    rw [this]
    have h := hE k.1
    have hp := hR k.1
    rw [mul_div_assoc', div_lt_one hp]
    exact h)
  rw [hpass s, hpass0] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  unfold xpTilExp
  congr 1
  refine (Fintype.sum_sigma (fun k : Σ q : Fin Q, Fin (Module.finrank ℝ (V q)) =>
      lam * (inner ℝ (T.u k) s ^ 2) ^ 2 / (4 * (1 - lam * inner ℝ (T.u k) s ^ 2)))).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hb : ∀ i : Fin (Module.finrank ℝ (V q)), inner ℝ (T.u ⟨q, i⟩) s ^ 2 =
      ‖(V q).starProjection s‖ ^ 2 / Module.finrank ℝ (V q) := fun i =>
    xp_sigmaBasis_balanced V s ⟨q, i⟩
  simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp := hR q
  have hne : (Module.finrank ℝ (V q) : ℝ) ≠ 0 := hp.ne'
  have hden : 1 - lam * ‖(V q).starProjection s‖ ^ 2 / Module.finrank ℝ (V q) ≠ 0 := by
    have h := hE q
    rw [ne_eq, sub_eq_zero, eq_comm]
    intro h'
    rw [div_eq_one_iff_eq hne] at h'
    linarith
  field_simp

end GwExponent.Algebra
