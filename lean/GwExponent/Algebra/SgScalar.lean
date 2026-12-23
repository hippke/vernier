-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SgDeriv

/-!
# Sg package 3: biased Hoeffding, scalar form

Source: G2PREC.md sect. 2, Lemma H: for `x ∈ {±1}` with `E x = μ`, `E e^{ux} = cosh u + μ sinh u ≤ exp(μu + u²/2)`.
Numerically checked (log-ratio ≤ 1e-16 on μ ∈ [-1,1] step 0.05, u ∈ [-30,30] step 0.01, including μ = ±1).

Statement `sg_scalar`: `|μ| ≤ 1 → cosh u + μ sinh u ≤ exp (μ u + u^2/2)`.

Proof plan (convexity of `F u := μ u + u^2/2 - log (cosh u + μ sinh u)`, `F 0 = 0`, `F' = G` monotone, `G 0 = 0`).
1. `HasDerivAt F (G u) u`, with `G` the function of `sg_G_hasDerivAt`: combine `((hasDerivAt_id u).const_mul μ)`,
   `(hasDerivAt_pow 2 u).div_const 2`, and `HasDerivAt.log` applied to the derivative of `D` (as in SgDeriv, nonzero by `sg_D_pos`);
   `convert ... using 1; field_simp; ring`.
2. `G 0 = 0`: `simp [Real.sinh_zero, Real.cosh_zero]` (`μ + 0 - (0 + μ*1)/(1 + μ*0) = 0`). Hence by `sg_G_mono`:
   `0 ≤ G v` for `0 ≤ v` and `G v ≤ 0` for `v ≤ 0`.
3. `MonotoneOn F (Set.Ici 0)` by `monotoneOn_of_deriv_nonneg (convex_Ici 0)` (continuity and differentiability from step 1;
   `interior (Set.Ici 0) = Set.Ioi 0` by `interior_Ici`), and `AntitoneOn F (Set.Iic 0)` by `antitoneOn_of_deriv_nonpos (convex_Iic 0)`.
4. `F 0 = 0` (`Real.log_one` after `cosh 0 = 1`, `sinh 0 = 0`), so `0 ≤ F u` by cases on the sign of `u`.
5. Conclude: `Real.log (D u) ≤ μ u + u^2/2`, then `(Real.log_le_iff_le_exp (sg_D_pos μ u hμ)).mp`.
Alternative if 3 is awkward: `Convex`-free route via the mean value theorem `exists_hasDerivAt_eq_slope` on `[0,u]` / `[u,0]`:
`F u - F 0 = G c * (u - 0)` with `c` between `0` and `u`, and `G c * u ≥ 0` by step 2.
-/

namespace GwExponent.Algebra

/-- Derivative of `F v = μ v + v²/2 - log (cosh v + μ sinh v)` is `G` (the function of `sg_G_hasDerivAt`). -/
private theorem sg_F_hasDerivAt (μ u : ℝ) (hμ : |μ| ≤ 1) :
    HasDerivAt (fun v : ℝ => μ * v + v ^ 2 / 2 - Real.log (Real.cosh v + μ * Real.sinh v))
      (μ + u - (Real.sinh u + μ * Real.cosh u) / (Real.cosh u + μ * Real.sinh u)) u := by
  have hD : HasDerivAt (fun v : ℝ => Real.cosh v + μ * Real.sinh v)
      (Real.sinh u + μ * Real.cosh u) u :=
    (Real.hasDerivAt_cosh u).add ((Real.hasDerivAt_sinh u).const_mul μ)
  have hlog := hD.log (sg_D_pos μ u hμ).ne'
  have hpoly : HasDerivAt (fun v : ℝ => μ * v + v ^ 2 / 2) (μ + u) u := by
    have h := ((hasDerivAt_id' u).const_mul μ).add ((hasDerivAt_pow 2 u).div_const 2)
    convert h using 1
    norm_num
  exact hpoly.sub hlog

/-- Mean value argument: if `f 0 = 0`, `f' = g` with `g` monotone and `g 0 = 0`, then `0 ≤ f u`. -/
private theorem sg_nonneg_of_deriv_mono (f g : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ x : ℝ, HasDerivAt f (g x) x) (hg : Monotone g) (hg0 : g 0 = 0) (u : ℝ) :
    0 ≤ f u := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f g hu
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    have hgc : g c ≤ 0 := by
      have := hg hc.2.le
      linarith
    have hne : (0 : ℝ) - u ≠ 0 := by
      intro h
      linarith
    have h2 : f 0 - f u = g c * (0 - u) := by
      rw [hceq]
      field_simp
    nlinarith
  · subst hu
    simp [hf0]
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f g hu
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    have hgc : 0 ≤ g c := by
      have := hg hc.1.le
      linarith
    have hne : u - 0 ≠ 0 := by
      intro h
      linarith
    have h2 : f u - f 0 = g c * (u - 0) := by
      rw [hceq]
      field_simp
    nlinarith

theorem sg_scalar (μ u : ℝ) (hμ : |μ| ≤ 1) :
    Real.cosh u + μ * Real.sinh u ≤ Real.exp (μ * u + u ^ 2 / 2) := by
  have key : 0 ≤ μ * u + u ^ 2 / 2 - Real.log (Real.cosh u + μ * Real.sinh u) :=
    sg_nonneg_of_deriv_mono
      (fun v : ℝ => μ * v + v ^ 2 / 2 - Real.log (Real.cosh v + μ * Real.sinh v))
      (fun v : ℝ => μ + v - (Real.sinh v + μ * Real.cosh v) / (Real.cosh v + μ * Real.sinh v))
      (by simp) (fun x => sg_F_hasDerivAt μ x hμ) (sg_G_mono μ hμ) (by simp) u
  have hlog : Real.log (Real.cosh u + μ * Real.sinh u) ≤ μ * u + u ^ 2 / 2 := by
    linarith
  exact (Real.log_le_iff_le_exp (sg_D_pos μ u hμ)).mp hlog

end GwExponent.Algebra
