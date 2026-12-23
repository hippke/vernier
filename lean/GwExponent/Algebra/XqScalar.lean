-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqDefs

/-!
# Part Xq: scalar inequalities (package `XqScalar`)

Source: `CROSSCORR.md` sect. 7 item 5 and Thm CC Steps 2-4.

* `xq_one_sub_ge`: `4 t |a| ≤ 1`, `t ≥ 0` ⇒ `1/2 ≤ 1 - 2 t a`.
* `xq_frac_le`: `a / (1 - 2 t a) ≤ a + 4 t a²` under the same hypotheses (Step 4 (b)).
* `xq_neg_log_le`: `-x - log(1 - x) ≤ x² / (2 (1 - x))` on `[0, 1)` (chi-square mgf, Step 2).
* `xq_min_exp_le`: `min(1, c e^φ) ≤ e^{max φ 0} min(1, c)` for `c ≥ 0` (Step 1).
* `xq_rpow_le`: `e^{-Λ} ≤ p`, `0 < ε < Λ` ⇒ `p^{1 - 1/(Λ/ε)} ≤ e^ε p` (Hölder exponent, Step 2).
* `xq_card_big`: `#{i : a0 < |aᵢ|} ≤ (∑ aᵢ²) / a0²` (Step 4 (a)).

Proof plan.
* `xq_one_sub_ge`: `2 t a ≤ 2 t |a| ≤ 1/2` (`le_abs_self`, `mul_le_mul_of_nonneg_left`); `linarith`.
* `xq_frac_le`: put `D = 1 - 2 t a ≥ 1/2 > 0`; `rw [div_le_iff₀ hD]`; the goal `a ≤ (a + 4 t a²) D` is
  `0 ≤ 2 t a² (1 - 4 t a)` after `ring_nf`; `1 - 4 t a ≥ 0` from `4 t a ≤ 4 t |a| ≤ 1`; `nlinarith [sq_nonneg a]`.
* `xq_neg_log_le`: the function `f x = x²/(2(1-x)) + x + log(1-x)` has `f 0 = 0` and
  `f' x = x² / (2 (1-x)²) ≥ 0` on `[0,1)`; use `monotoneOn_of_deriv_nonneg` on `Set.Ico 0 1` (convex), as in
  `QuadMGF.quad_log_bound`. Alternative: `Real.add_pow_le_pow_mul_pow_of_sq_le_sq` is NOT needed; a direct route is
  `Real.log_le_sub_one_of_pos` applied to `y = 1/(1-x)`? (gives only `-log(1-x) ≤ x/(1-x)`, i.e. the bound
  `x²/(1-x)`, a factor 2 weaker: NOT enough). Use the derivative route.
* `xq_min_exp_le`: case `φ ≤ 0`: `max φ 0 = 0`, `c e^φ ≤ c` (`Real.exp_le_one_iff`), `min_le_min_left`.
  Case `φ > 0`: `max φ 0 = φ`, `e^φ ≥ 1`; `min 1 (c e^φ) ≤ e^φ * min 1 c` by cases on `c ≤ 1`
  (`min_le_iff`, `le_min_iff`, `nlinarith`). Or: `mul_min_of_nonneg` gives `e^φ min 1 c = min e^φ (e^φ c)`.
* `xq_rpow_le`: `p > 0` from `Real.exp_pos`; `1 - 1/(Λ/ε) = 1 - ε/Λ`; `p ^ (1 - ε/Λ) = p * p ^ (-(ε/Λ))`
  (`Real.rpow_add`, `Real.rpow_one`); `p ^ (-(ε/Λ)) = exp(-(ε/Λ) log p)` (`Real.rpow_def_of_pos`) and
  `-log p ≤ Λ` (from `Real.log_le_log` on `exp(-Λ) ≤ p`, `Real.log_exp`), so `-(ε/Λ) log p ≤ ε`.
* `xq_card_big`: `a0² · #big = ∑_{big} a0² ≤ ∑_{big} aᵢ² ≤ ∑ aᵢ²` (`Finset.card_eq_sum_ones`,
  `sq_lt_sq'`/`pow_lt_pow_left₀` from `a0 < |aᵢ|`, `sq_abs`, `Finset.sum_le_sum_of_subset_of_nonneg`);
  then `le_div_iff₀ (pow_pos ha0 2)`.
-/

open Finset

namespace GwExponent.Algebra

theorem xq_one_sub_ge {a t : ℝ} (ht : 0 ≤ t) (ha : 4 * t * |a| ≤ 1) : 1 / 2 ≤ 1 - 2 * t * a := by
  have h1 : t * a ≤ t * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) ht
  linarith

theorem xq_frac_le {a t : ℝ} (ht : 0 ≤ t) (ha : 4 * t * |a| ≤ 1) :
    a / (1 - 2 * t * a) ≤ a + 4 * t * a ^ 2 := by
  have hD : 0 < 1 - 2 * t * a := by linarith [xq_one_sub_ge ht ha]
  have h1 : t * a ≤ t * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) ht
  have h4 : 0 ≤ 1 - 4 * t * a := by linarith
  rw [div_le_iff₀ hD]
  nlinarith [mul_nonneg (mul_nonneg ht (sq_nonneg a)) h4]

theorem xq_neg_log_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -x - Real.log (1 - x) ≤ x ^ 2 / (2 * (1 - x)) := by
  -- derivative of `f y = y²/(2(1-y)) + y + log(1-y)` on `[0,1)` is `y²/(2(1-y)²) ≥ 0`
  have hderiv : ∀ y ∈ Set.Ico (0:ℝ) 1,
      HasDerivAt (fun z : ℝ => z ^ 2 / (2 * (1 - z)) + z + Real.log (1 - z))
        (y ^ 2 / (2 * (1 - y) ^ 2)) y := by
    intro y hy
    have hpos : 0 < 1 - y := by linarith [hy.2]
    have hA : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
      simpa using (hasDerivAt_id' y).const_sub 1
    have hB : HasDerivAt (fun z : ℝ => 2 * (1 - z)) (2 * (-1)) y := hA.const_mul 2
    have hC : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have hQ := hC.div hB (mul_pos two_pos hpos).ne'
    have hL := hA.log hpos.ne'
    have hS := (hQ.add (hasDerivAt_id' y)).add hL
    convert hS using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun z : ℝ => z ^ 2 / (2 * (1 - z)) + z + Real.log (1 - z))
      (Set.Ico 0 1) :=
    fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (fun z : ℝ => z ^ 2 / (2 * (1 - z)) + z + Real.log (1 - z))
      (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico (0:ℝ) 1) hcont
    · intro y hy
      exact (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hderiv y (interior_subset hy)).deriv]
      have := interior_subset hy
      positivity
  have h0 := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨hx0, hx1⟩ hx0
  norm_num at h0
  linarith

theorem xq_min_exp_le {c φ : ℝ} (hc : 0 ≤ c) :
    min 1 (c * Real.exp φ) ≤ Real.exp (max φ 0) * min 1 c := by
  rcases le_total φ 0 with hφ | hφ
  · -- `φ ≤ 0`: `c e^φ ≤ c`
    rw [max_eq_right hφ, Real.exp_zero, one_mul]
    have h : c * Real.exp φ ≤ c := mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr hφ)
    exact min_le_min_left 1 h
  · -- `φ ≥ 0`: `E = e^φ ≥ 1`
    rw [max_eq_left hφ]
    have hE : 1 ≤ Real.exp φ := Real.one_le_exp hφ
    rcases le_total c 1 with hc1 | hc1
    · rw [min_eq_right hc1]
      exact (min_le_right _ _).trans (le_of_eq (mul_comm _ _))
    · rw [min_eq_left hc1]
      exact min_le_iff.mpr (Or.inl (by linarith))

theorem xq_rpow_le {p ε Λ : ℝ} (hε : 0 < ε) (hεΛ : ε < Λ) (hpΛ : Real.exp (-Λ) ≤ p) :
    p ^ (1 - 1 / (Λ / ε)) ≤ Real.exp ε * p := by
  have hp : 0 < p := lt_of_lt_of_le (Real.exp_pos _) hpΛ
  have hΛ : 0 < Λ := lt_trans hε hεΛ
  have hlog : -Λ ≤ Real.log p := by
    have h := Real.log_le_log (Real.exp_pos _) hpΛ
    rwa [Real.log_exp] at h
  have hq : 1 - 1 / (Λ / ε) = 1 - ε / Λ := by rw [one_div_div]
  have hR : Real.exp ε * p = Real.exp (ε + Real.log p) := by
    rw [Real.exp_add, Real.exp_log hp]
  rw [hq, Real.rpow_def_of_pos hp, hR]
  apply Real.exp_le_exp.mpr
  have hkey : ε / Λ * (-Real.log p) ≤ ε := by
    calc ε / Λ * (-Real.log p) ≤ ε / Λ * Λ :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le hΛ.le)
      _ = ε := div_mul_cancel₀ ε hΛ.ne'
  nlinarith [hkey]

theorem xq_card_big {κ : Type*} [Fintype κ] (a : κ → ℝ) {a0 : ℝ} (ha0 : 0 < a0) :
    ((xqBig a a0).card : ℝ) ≤ (∑ i, a i ^ 2) / a0 ^ 2 := by
  have ha2 : (0:ℝ) < a0 ^ 2 := pow_pos ha0 2
  rw [le_div_iff₀ ha2]
  have h1 : ((xqBig a a0).card : ℝ) * a0 ^ 2 = ∑ _i ∈ xqBig a a0, a0 ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ _i ∈ xqBig a a0, a0 ^ 2 ≤ ∑ i ∈ xqBig a a0, a i ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : a0 < |a i| := by simpa [xqBig] using hi
    have h := pow_le_pow_left₀ ha0.le hi'.le 2
    rwa [sq_abs] at h
  have h3 : ∑ i ∈ xqBig a a0, a i ^ 2 ≤ ∑ i, a i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  rw [h1]
  linarith

end GwExponent.Algebra
