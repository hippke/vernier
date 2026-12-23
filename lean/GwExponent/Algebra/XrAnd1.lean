-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrDefs

/-!
# One-dimensional Anderson inequality for centred intervals (package `XrAnd1`)

Source: G1CORNER.md sect. 3 (d) and G1CLASS_S.md sect. 1 use Anderson's theorem (T. W. Anderson, Proc. AMS 6 (1955) 170)
for the symmetric convex sets `{y : ∑ |aᵢ| yᵢ² ≤ Z}`; Mathlib lacks it. Only the one-dimensional case is needed
(the multi-dimensional statement follows coordinate by coordinate, `XrAnderson`).

* `xr_interval_shift`: for `r ≥ 0` and every `x₀`: `P(x₀ - r ≤ g ≤ x₀ + r) ≤ P(-r ≤ g ≤ r)`, `g ~ N(0,1)`.
* `xr_anderson1`: for `c ≤ 0`, every `s`, `m`: `P(s ≤ c (g + m)²) ≤ P(s ≤ c g²)`.

Proof plan.
* `xr_interval_shift`: `gaussianReal_apply`/`integral_gaussianReal_eq_integral_smul` give
  `P(Icc α β) = ∫_α^β φ` (`intervalIntegral.integral_of_le`, `integral_Icc_eq_integral_Ioc`). By symmetry
  (`φ(-x) = φ(x)`, `gaussianPDFReal` even) assume `x₀ ≥ 0` (else reflect with `gaussianReal_map_neg`).
  `∫_{x₀-r}^{x₀+r} φ - ∫_{-r}^{r} φ = ∫_{r}^{x₀+r} φ - ∫_{-r}^{x₀-r} φ` (`intervalIntegral.integral_add_adjacent_intervals`)
  `= ∫_0^{x₀} (φ(r + x) - φ(x - r)) dx` (`intervalIntegral.integral_comp_add_left`) and `φ(r + x) ≤ φ(x - r)` because
  `(x - r)² ≤ (r + x)²` for `x, r ≥ 0` (`Real.exp_le_exp`, `nlinarith`); `intervalIntegral.integral_nonpos`.
  Alternative: `G(x₀) = ∫_{x₀-r}^{x₀+r} φ` has derivative `φ(x₀+r) - φ(x₀-r)` (`intervalIntegral.integral_hasDerivAt_right`
  and `_left`), `≤ 0` on `[0, ∞)`, `≥ 0` on `(-∞, 0]`; `antitoneOn_of_deriv_nonpos`, `monotoneOn_of_deriv_nonneg`.
* `xr_anderson1`: `c = 0`: both sets are `{y | s ≤ 0}` (equal). `c < 0`: if `s > 0` the left set is empty (`c (·)² ≤ 0`);
  if `s ≤ 0` the left set is `Icc (-m - r) (-m + r)`, the right one `Icc (-r) r`, `r = √(s/c)` (`s/c ≥ 0`;
  `s ≤ c w² ⟺ w² ≤ s/c ⟺ |w| ≤ r`: `div_le_iff_of_neg`, `Real.sqrt_le_sqrt`, `sq_le_sq'`, `abs_le`, `Real.sq_sqrt`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- The standard normal density. -/
private noncomputable abbrev phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

private lemma phi_cont : Continuous phi := by
  unfold phi gaussianPDFReal; fun_prop

private lemma phi_even (x : ℝ) : phi (-x) = phi x := by
  simp [phi, gaussianPDFReal]

private lemma phi_int (a b : ℝ) : IntervalIntegrable phi volume a b :=
  phi_cont.intervalIntegrable a b

/-- For `x, r ≥ 0` the density at `r + x` is at most the density at `x - r`. -/
private lemma phi_add_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) : phi (r + x) ≤ phi (x - r) := by
  simp only [phi, gaussianPDFReal]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have : (x - r) ^ 2 ≤ (r + x) ^ 2 := by nlinarith
  have h2 : -(r + x) ^ 2 / 2 ≤ -(x - r) ^ 2 / 2 := by linarith
  exact h2

private lemma interval_shift_nonneg {r : ℝ} (hr : 0 ≤ r) {x₀ : ℝ} (hx : 0 ≤ x₀) :
    ∫ x in (x₀ - r)..(x₀ + r), phi x ≤ ∫ x in (-r)..r, phi x := by
  have h1 : ∫ x in (x₀ - r)..(x₀ + r), phi x
      = (∫ x in (x₀ - r)..r, phi x) + ∫ x in r..(x₀ + r), phi x :=
    (intervalIntegral.integral_add_adjacent_intervals (phi_int _ _) (phi_int _ _)).symm
  have h2 : ∫ x in (-r)..r, phi x
      = (∫ x in (-r)..(x₀ - r), phi x) + ∫ x in (x₀ - r)..r, phi x :=
    (intervalIntegral.integral_add_adjacent_intervals (phi_int _ _) (phi_int _ _)).symm
  have h3 : ∫ x in r..(x₀ + r), phi x = ∫ x in (0:ℝ)..x₀, phi (r + x) := by
    rw [intervalIntegral.integral_comp_add_left (fun x => phi x) r]
    simp [add_comm]
  have h4 : ∫ x in (-r)..(x₀ - r), phi x = ∫ x in (0:ℝ)..x₀, phi (x - r) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => phi x) r]
    simp
  have h5 : ∫ x in (0:ℝ)..x₀, phi (r + x) ≤ ∫ x in (0:ℝ)..x₀, phi (x - r) :=
    intervalIntegral.integral_mono_on hx
      ((phi_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((phi_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      (fun x hx' => phi_add_le hx'.1 hr)
  linarith

private lemma interval_shift_all {r : ℝ} (hr : 0 ≤ r) (x₀ : ℝ) :
    ∫ x in (x₀ - r)..(x₀ + r), phi x ≤ ∫ x in (-r)..r, phi x := by
  rcases le_total 0 x₀ with h | h
  · exact interval_shift_nonneg hr h
  · have := interval_shift_nonneg hr (x₀ := -x₀) (by linarith)
    have e : ∫ x in (x₀ - r)..(x₀ + r), phi x = ∫ x in (-x₀ - r)..(-x₀ + r), phi x := by
      have := intervalIntegral.integral_comp_neg (a := x₀ - r) (b := x₀ + r) (fun x => phi x)
      simp only [phi_even] at this
      rw [this]; congr 1 <;> ring
    rw [e]; exact this

theorem xr_interval_shift {r : ℝ} (hr : 0 ≤ r) (x₀ : ℝ) :
    gaussianReal 0 1 (Set.Icc (x₀ - r) (x₀ + r)) ≤ gaussianReal 0 1 (Set.Icc (-r) r) := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, gaussianReal_apply_eq_integral 0 one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith)]
  exact interval_shift_all hr x₀

/-- For `c < 0` and `s ≤ 0`, the set `{s ≤ c w²}` is the centred interval of radius `√(s/c)`. -/
private lemma set_eq_Icc {c : ℝ} (hc : c < 0) {s : ℝ} (hs : s ≤ 0) (w : ℝ) :
    s ≤ c * w ^ 2 ↔ w ∈ Set.Icc (-√(s / c)) (√(s / c)) := by
  have h0 : 0 ≤ s / c := div_nonneg_of_nonpos hs hc.le
  rw [Set.mem_Icc, ← Real.sq_le h0, le_div_iff_of_neg hc]
  constructor <;> intro h <;> linarith

theorem xr_anderson1 {c : ℝ} (hc : c ≤ 0) (s m : ℝ) :
    gaussianReal 0 1 {y | s ≤ c * (y + m) ^ 2} ≤ gaussianReal 0 1 {y | s ≤ c * y ^ 2} := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  rcases lt_or_ge 0 s with hs | hs
  · have : {y : ℝ | s ≤ c * (y + m) ^ 2} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg (y + m)]
    rw [this]; simp
  · have hr : 0 ≤ √(s / c) := Real.sqrt_nonneg _
    have e1 : {y : ℝ | s ≤ c * (y + m) ^ 2} = Set.Icc (-m - √(s / c)) (-m + √(s / c)) := by
      ext y
      simp only [Set.mem_ofPred_eq, set_eq_Icc hc hs, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have e2 : {y : ℝ | s ≤ c * y ^ 2} = Set.Icc (-√(s / c)) (√(s / c)) := by
      ext y
      simp only [Set.mem_ofPred_eq, set_eq_Icc hc hs]
    rw [e1, e2]
    exact xr_interval_shift hr (-m)

end GwExponent.Algebra
