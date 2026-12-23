-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrMarginRoute
import GwExponent.Algebra.XrRate

/-!
# Per-test bound, unreachable thresholds (package `XrUnreach`)

Source: G1CLASS_S.md sect. 4, Case U ("REACH failure forces a small stable rank of `A⁺`"), with `t_max = 1/(4a₊)`,
followed by the margin route (`xr_margin_route`, no split needed).

* `xr_unreach_frob`: if `aₖ = a₊ > 0`, `Λ'(T) < η` (`T = 1/(4aₖ)`) and `p > 0` then
  `‖A⁺‖_F² ≤ 16 aₖ² L`, `L = ln(1/p)`.
* `xr_unreachable_case`: under the same hypotheses, `0 < ε ≤ 1`, and the two footprint conditions
  `8 √L d ≤ ε² ‖A⁺‖_F`, `128 L' √L w ≤ ε⁴ ‖(A⁺)²‖_F` (`L' = L + ln(1/ε)`):
  `P_m(η ≤ Y) ≤ e^ε · 9216 e^{80√L} · p`.

Proof plan.
* `xr_unreach_frob`: `2Taᵢ ≤ 1/2 < 1`; `xr_null_chernoff` at `T` (`Λ'(T) ≤ η`): `p ≤ e^{-I(T)}`, so `I(T) ≤ L`;
  `xr_tF2_le`: `T² F2 ≤ I(T) ≤ L`, `T² = 1/(16 aₖ²)` (`field_simp`).
* `xr_unreachable_case`: `F2 ≥ aₖ² > 0` (`Finset.single_le_sum`, `max_eq_left`), so `L > 0` and `√F2 ≤ 4 aₖ √L`
  (`Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`). From the first condition: `d ≤ ε²√F2/(8√L) ≤ ε² aₖ/2`.
  `F4 ≤ aₖ² F2` termwise (`(aᵢ)₊⁴ = (aᵢ)₊² (aᵢ)₊² ≤ aₖ² (aᵢ)₊²`, `htop`), so `√F4 ≤ aₖ √F2 ≤ 4 aₖ² √L`; from the second
  condition `32 L' w ≤ ε⁴ aₖ²` (divide by `4√L > 0`). `xr_margin_route`: `P_m ≤ e^{5ε/2} p`; finally
  `e^{5ε/2} = e^{ε} e^{3ε/2} ≤ e^ε · 9216 ≤ e^ε · 9216 e^{80√L}` (`e^{3/2} ≤ e² ≤ 9216`: `Real.exp_le_exp`,
  `Real.exp_one_lt_d9`).
-/

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

theorem xr_unreach_frob (a : ι → ℝ) {k : ι} (hk : 0 < a k) (htop : ∀ i, a i ≤ a k) {η : ℝ}
    (hη : xrCgfD a (1 / (4 * a k)) < η) (hp : 0 < xrP0 a η) :
    xrF2 a ≤ 16 * a k ^ 2 * Real.log (1 / xrP0 a η) := by
  -- the tilt `T = 1 / (4 a_k)` satisfies `2 T a_i ≤ 1/2 < 1` for all `i`
  set T : ℝ := 1 / (4 * a k) with hTdef
  have hT : 0 < T := by rw [hTdef]; positivity
  have ht : ∀ i, 2 * T * a i < 1 := by
    intro i
    have h1 : 2 * T * a i ≤ 2 * T * a k :=
      mul_le_mul_of_nonneg_left (htop i) (by positivity)
    have h2 : 2 * T * a k = 1 / 2 := by
      rw [hTdef]; field_simp; ring
    linarith
  -- null Chernoff bound at `T`: `p ≤ e^{-I(T)}`, hence `I(T) ≤ L`
  have hC : xrP0 a η ≤ Real.exp (-xrRate a T) := xr_null_chernoff a hT.le ht hη.le
  have hlog : Real.log (xrP0 a η) ≤ -xrRate a T := by
    have := Real.log_le_log hp hC
    rwa [Real.log_exp] at this
  have hI : xrRate a T ≤ Real.log (1 / xrP0 a η) := by
    rw [one_div, Real.log_inv]; linarith
  -- `T² F2 ≤ I(T)` and `16 a_k² T² = 1`
  have h2 : T ^ 2 * xrF2 a ≤ xrRate a T := xr_tF2_le a hT.le ht
  have hT2 : 16 * a k ^ 2 * T ^ 2 = 1 := by
    rw [hTdef]; field_simp; ring
  have hk2 : 0 < 16 * a k ^ 2 := by positivity
  calc xrF2 a = (16 * a k ^ 2) * (T ^ 2 * xrF2 a) := by
        linear_combination (-xrF2 a) * hT2
    _ ≤ (16 * a k ^ 2) * Real.log (1 / xrP0 a η) :=
        mul_le_mul_of_nonneg_left (h2.trans hI) hk2.le
    _ = 16 * a k ^ 2 * Real.log (1 / xrP0 a η) := rfl

theorem xr_unreachable_case (a m : ι → ℝ) {k : ι} (hk : 0 < a k) (htop : ∀ i, a i ≤ a k) {η : ℝ}
    (hη : xrCgfD a (1 / (4 * a k)) < η) {eps : ℝ} (he0 : 0 < eps) (he1 : eps ≤ 1)
    (hp : 0 < xrP0 a η)
    (hG1 : 8 * Real.sqrt (Real.log (1 / xrP0 a η)) * xrD a m ≤ eps ^ 2 * Real.sqrt (xrF2 a))
    (hG2 : 128 * (Real.log (1 / xrP0 a η) + Real.log (1 / eps)) *
        Real.sqrt (Real.log (1 / xrP0 a η)) * xrW a m ≤ eps ^ 4 * Real.sqrt (xrF4 a)) :
    xrPm a m η ≤ Real.exp eps * xrDtrue (Real.log (1 / xrP0 a η)) * xrP0 a η := by
  set L : ℝ := Real.log (1 / xrP0 a η) with hLdef
  -- `‖A⁺‖_F² = ∑ (aᵢ)₊² ≥ a_k²` (the term `i = k`)
  have hmax_k : max (a k) 0 = a k := max_eq_left hk.le
  have hF2_ge : a k ^ 2 ≤ xrF2 a := by
    have h := Finset.single_le_sum (f := fun i => max (a i) 0 ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)
    unfold xrF2
    simpa [hmax_k] using h
  -- Lemma `xr_unreach_frob`: `‖A⁺‖_F² ≤ 16 a_k² L`; hence `L > 0`
  have hfrob : xrF2 a ≤ 16 * a k ^ 2 * L := xr_unreach_frob a hk htop hη hp
  have hL : 0 < L := by
    have h1 : 0 < 16 * a k ^ 2 * L := lt_of_lt_of_le (by linarith [hF2_ge, pow_pos hk 2]) hfrob
    have hk2 : 0 < 16 * a k ^ 2 := by positivity
    exact pos_of_mul_pos_right h1 hk2.le
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  -- `√F2 ≤ 4 a_k √L`
  have hF2sqrt : Real.sqrt (xrF2 a) ≤ 4 * a k * Real.sqrt L := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (4 * a k * Real.sqrt L) ^ 2 = 16 * a k ^ 2 * Real.sqrt L ^ 2 := by ring
    rw [e, hsq]
    exact hfrob
  -- `F4 ≤ a_k² F2` termwise (`(aᵢ)₊ ≤ a_k`)
  have hF4le : xrF4 a ≤ a k ^ 2 * xrF2 a := by
    unfold xrF4 xrF2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hu0 : 0 ≤ max (a i) 0 := le_max_right _ _
    have hua : max (a i) 0 ≤ a k := max_le (htop i) hk.le
    have hu2 : max (a i) 0 ^ 2 ≤ a k ^ 2 := pow_le_pow_left₀ hu0 hua 2
    calc max (a i) 0 ^ 4 = max (a i) 0 ^ 2 * max (a i) 0 ^ 2 := by ring
      _ ≤ a k ^ 2 * max (a i) 0 ^ 2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)
  -- `√F4 ≤ 4 a_k² √L`
  have hF4sqrt : Real.sqrt (xrF4 a) ≤ 4 * a k ^ 2 * Real.sqrt L := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc xrF4 a ≤ a k ^ 2 * xrF2 a := hF4le
      _ ≤ a k ^ 2 * (16 * a k ^ 2 * L) := mul_le_mul_of_nonneg_left hfrob (sq_nonneg _)
      _ = (4 * a k ^ 2 * Real.sqrt L) ^ 2 := by
        rw [show (4 * a k ^ 2 * Real.sqrt L) ^ 2 = 16 * a k ^ 4 * Real.sqrt L ^ 2 by ring, hsq]
        ring
  -- the two margin conditions of `xr_margin_route`
  have hD : xrD a m ≤ eps ^ 2 * a k / 2 := by
    have h1 : 8 * Real.sqrt L * xrD a m ≤ eps ^ 2 * (4 * a k * Real.sqrt L) :=
      hG1.trans (mul_le_mul_of_nonneg_left hF2sqrt (sq_nonneg eps))
    nlinarith [h1, hs]
  have hW : 32 * (L + Real.log (1 / eps)) * xrW a m ≤ eps ^ 4 * a k ^ 2 := by
    have h1 : 128 * (L + Real.log (1 / eps)) * Real.sqrt L * xrW a m ≤
        eps ^ 4 * (4 * a k ^ 2 * Real.sqrt L) :=
      hG2.trans (mul_le_mul_of_nonneg_left hF4sqrt (by positivity))
    have h4s : 0 < 4 * Real.sqrt L := by positivity
    refine le_of_mul_le_mul_left ?_ h4s
    nlinarith [h1]
  have hPm := xr_margin_route a m hk η he0 he1 hp hD hW
  -- `e^{5ε/2} = e^ε e^{3ε/2}` with `e^{3ε/2} ≤ e² < 9216 ≤ 9216 e^{80√L}`
  have hE : Real.exp (5 * eps / 2) ≤ Real.exp eps * (9216 * Real.exp (80 * Real.sqrt L)) := by
    have h1 : Real.exp (5 * eps / 2) = Real.exp eps * Real.exp (3 * eps / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (3 * eps / 2) ≤ 9216 := by
      have h3 : Real.exp (3 * eps / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h5 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos 1]
    have h6 : 1 ≤ Real.exp (80 * Real.sqrt L) := Real.one_le_exp (by positivity)
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith
  unfold xrDtrue
  calc xrPm a m η ≤ Real.exp (5 * eps / 2) * xrP0 a η := hPm
    _ ≤ (Real.exp eps * (9216 * Real.exp (80 * Real.sqrt L))) * xrP0 a η :=
        mul_le_mul_of_nonneg_right hE (xrP0_nonneg a η)
    _ = Real.exp eps * (9216 * Real.exp (80 * Real.sqrt L)) * xrP0 a η := rfl

end GwExponent.Algebra
