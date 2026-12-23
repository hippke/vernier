-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenDefs

/-!
# Scalar lemmas for tensor pieces (package `TenScalar`)

Source: DETQ.md sect. 1, proofs of Thm T (b) (the Cauchy-Schwarz steps, written here without projections) and
Cor T.1 (`1 + e ≤ exp e`). Checked numerically (`ten_numerics/test_ten.py`, `check_scalar`, `check_exp_step`).

* `ten_row_sq`: if `u² ≤ e v`, `0 ≤ e`, `0 ≤ v`, then `(a + u)² ≤ (1 + e)(a² + v)` (row bound in second-moment form:
  `a = E₀ φ`, `u` the response, `v = Var₀ φ`).
* `ten_var_of_moment`: if `(u + t)² ≤ P (v + t²)` for every real `t`, `1 ≤ P`, `0 ≤ v`, then `u² ≤ (P - 1) v`
  (second-moment bound for all shifts `Φ - c` ⟹ variance form).
* `ten_one_le_prod`: `1 ≤ ∏_{r ∈ s} (1 + e r)` for nonnegative `e`.
* `ten_prod_le_exp`: if `0 ≤ e r ≤ L / J` on `s`, `s.card ≤ J`, `0 ≤ L`, then `∏_{r ∈ s} (1 + e r) ≤ exp L`.

Proof plan.
* `ten_row_sq`: `nlinarith` with the hint `e (e a² - 2 a u + v) = (e a - u)² + (e v - u²) ≥ 0`; split `e = 0`
  (then `u² ≤ 0`, so `u = 0`: `pow_eq_zero_iff`/`nlinarith [sq_nonneg u]`) and `e > 0` (then `e a² - 2au + v ≥ 0`
  by dividing the hint by `e`, and `(1 + e)(a² + v) - (a + u)² = (e a² - 2 a u + v) + (e v - u²)`).
* `ten_var_of_moment`: case `P = 1`: if `u ≠ 0` take `t = (v + 1)/(2u) - u/2`; then `(u + t)² - t² = 2ut + u² = v + 1`
  contradicts `≤ v` (`field_simp; ring_nf; linarith`). Case `P > 1`: take `t = u / (P - 1)`; then
  `(u + t)² = u² P²/(P - 1)²`, and the hypothesis gives `P u²/(P - 1) ≤ P v` (multiply out with `field_simp`,
  `div_le_iff₀`), divide by `P > 0`, multiply by `P - 1 > 0`.
* `ten_one_le_prod`: `Finset.one_le_prod''`-style induction or `Finset.prod_le_prod` against `∏ 1 = 1`
  (`Finset.prod_le_prod₀`, `le_add_of_nonneg_right`).
* `ten_prod_le_exp`: `1 + e r ≤ exp (e r)` (`Real.add_one_le_exp`, `Finset.prod_le_prod₀`), `∏ exp = exp ∑`
  (`Real.exp_sum`), `∑_{r ∈ s} e r ≤ s.card · (L / J) ≤ L` (`Finset.sum_le_card_nsmul`; if `J = 0` then `s = ∅` and
  the sum is `0 ≤ L`; else `s.card · L / J ≤ L` from `s.card ≤ J`, `div_le_iff₀`), `Real.exp_le_exp`.
-/

open Finset

namespace GwExponent.Algebra

theorem ten_row_sq {a u v e : ℝ} (he : 0 ≤ e) (hv : 0 ≤ v) (hu : u ^ 2 ≤ e * v) :
    (a + u) ^ 2 ≤ (1 + e) * (a ^ 2 + v) := by
  rcases he.eq_or_lt with h0 | hpos
  · -- e = 0: then u² ≤ 0, so u = 0 and the claim is a² ≤ a² + v
    subst h0
    have hu2 : u ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg u)
    have hu0 : u = 0 := (pow_eq_zero_iff two_ne_zero).mp hu2
    subst hu0
    nlinarith
  · -- e > 0: e (e a² - 2 a u + v) = (e a - u)² + (e v - u²) ≥ 0
    have h1 : 0 ≤ e * a ^ 2 - 2 * a * u + v := by
      nlinarith [sq_nonneg (e * a - u)]
    nlinarith [h1, hu]

theorem ten_var_of_moment {u v P : ℝ} (hP : 1 ≤ P) (hv : 0 ≤ v)
    (h : ∀ t : ℝ, (u + t) ^ 2 ≤ P * (v + t ^ 2)) :
    u ^ 2 ≤ (P - 1) * v := by
  rcases hP.eq_or_lt with h1 | h1
  · -- P = 1: the hypothesis reads u² + 2 u t ≤ v for all t; t = A - u/2 with A·2u = v + 1 gives v + 1 ≤ v
    subst h1
    have hu : u = 0 := by
      by_contra hne
      have hne2 : 2 * u ≠ 0 := mul_ne_zero two_ne_zero hne
      have hA : (v + 1) / (2 * u) * (2 * u) = v + 1 := div_mul_cancel₀ _ hne2
      have key := h ((v + 1) / (2 * u) - u / 2)
      nlinarith [key, hA]
    subst hu
    norm_num
  · -- P > 1: take t = s with s (P - 1) = u; then s² (P - 1) ≤ v and multiply by P - 1
    have hP1 : (0 : ℝ) < P - 1 := by linarith
    have hP0 : (0 : ℝ) < P := by linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (P - 1) = u := ⟨u / (P - 1), div_mul_cancel₀ _ hP1.ne'⟩
    subst hs
    have key := h s
    have h2 : P * (s ^ 2 * (P - 1)) ≤ P * v := by
      nlinarith [key]
    have h3 : s ^ 2 * (P - 1) ≤ v := le_of_mul_le_mul_left h2 hP0
    have h4 := mul_le_mul_of_nonneg_left h3 hP1.le
    nlinarith [h4]

theorem ten_one_le_prod {κ : Type*} (s : Finset κ) (e : κ → ℝ) (he : ∀ r ∈ s, 0 ≤ e r) :
    1 ≤ ∏ r ∈ s, (1 + e r) := by
  have h := Finset.prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (g := fun r => 1 + e r)
    (fun _ _ => zero_le_one) (fun r hr => by linarith [he r hr])
  simpa using h

theorem ten_prod_le_exp {κ : Type*} (s : Finset κ) (e : κ → ℝ) {L : ℝ} {J : ℕ} (hL : 0 ≤ L)
    (hJ : s.card ≤ J) (he0 : ∀ r ∈ s, 0 ≤ e r) (he : ∀ r ∈ s, e r ≤ L / J) :
    ∏ r ∈ s, (1 + e r) ≤ Real.exp L := by
  -- 1 + x ≤ exp x turns the product into exp of the sum, and the sum is at most L
  have hstep : ∏ r ∈ s, (1 + e r) ≤ ∏ r ∈ s, Real.exp (e r) :=
    Finset.prod_le_prod₀ (fun r hr => by linarith [he0 r hr])
      (fun r _ => by linarith [Real.add_one_le_exp (e r)])
  rw [← Real.exp_sum] at hstep
  have hsum : ∑ r ∈ s, e r ≤ L := by
    have h1 : ∑ r ∈ s, e r ≤ s.card • (L / J) := Finset.sum_le_card_nsmul s e (L / J) he
    rw [nsmul_eq_mul] at h1
    have hc : (s.card : ℝ) ≤ J := by exact_mod_cast hJ
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h2 : (s.card : ℝ) * (L / J) ≤ J * (L / J) :=
      mul_le_mul_of_nonneg_right hc (div_nonneg hL hJ0)
    have h3 : (J : ℝ) * (L / J) ≤ L := by
      rcases eq_or_ne (J : ℝ) 0 with h0 | h0
      · rw [h0, zero_mul]
        exact hL
      · have : (J : ℝ) * (L / J) = L := by field_simp
        linarith
    linarith
  exact le_trans hstep (Real.exp_le_exp.mpr hsum)

end GwExponent.Algebra
