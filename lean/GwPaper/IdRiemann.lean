-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# IdRiemann (sub-part Id, group Ik): Riemann sums of a monotone function on `[0,1]`

For `f` monotone on `[0,1]` and `K ≥ 1` nodes:
`(1/K) Σ_{k<K} f(k/K) ≤ ∫_0^1 f ≤ (1/K) Σ_{k<K} f((k+1)/K)`.
(Same content as `GwPaper.NvOrient`/`NvRiemann` in ENNReal/lintegral form; here for the Bochner interval integral,
which is the form of `sigDet`. Independent of Nv.)

## Proof plan
Let `g x := f (x / K)`; `g` is monotone on `Icc 0 K` (`hf` with `x/K ∈ [0,1]`, `div_le_div_of_nonneg_right`).
* Change of variables: `intervalIntegral.integral_comp_div f (hK' : (K:ℝ) ≠ 0)` gives
  `∫ x in 0..K, f (x / K) = K • ∫ x in 0/K..K/K, f x`; simplify `0/K = 0`, `K/K = 1` (`div_self`), `smul_eq_mul`.
* Left sum: `MonotoneOn.sum_le_integral (x₀ := 0) (a := K)` applied to `g` (needs `MonotoneOn g (Icc 0 (0 + K))`,
  `zero_add`): `Σ_{i<K} g (0 + i) ≤ ∫ x in 0..0+K, g x`. Rewrite `g (0 + i) = f (i / K)`; divide by `K > 0`
  (`div_le_iff₀`, `le_div_iff₀`).
* Right sum: `MonotoneOn.integral_le_sum (x₀ := 0) (a := K)`: `∫ x in 0..0+K, g x ≤ Σ_{i<K} g (0 + ↑(i+1))`;
  `push_cast` turns `↑(i+1)` into `(i:ℝ) + 1`.
-/

open MeasureTheory Set Finset

noncomputable section

namespace GwPaper.Ik


private lemma idriem_mono {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) {K : ℕ} (hK : 0 < K) :
    MonotoneOn (fun x : ℝ => f (x / K)) (Icc 0 (0 + (K : ℝ))) := by
  have hKp : (0 : ℝ) < K := by exact_mod_cast hK
  intro x hx y hy hxy
  rw [zero_add] at hx hy
  have hx' : x / K ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hKp.le, (div_le_one hKp).2 hx.2⟩
  have hy' : y / K ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy.1 hKp.le, (div_le_one hKp).2 hy.2⟩
  exact hf hx' hy' (div_le_div_of_nonneg_right hxy hKp.le)

private lemma idriem_int (f : ℝ → ℝ) {K : ℕ} (hK : 0 < K) :
    ∫ x in (0 : ℝ)..(0 + (K : ℝ)), f (x / K) = K * ∫ c in (0 : ℝ)..1, f c := by
  have hKp : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [zero_add, intervalIntegral.integral_comp_div (fun x => f x) hKp, zero_div, div_self hKp,
    smul_eq_mul]

/-- Left Riemann sum of a monotone function is below the integral. -/
theorem id_left_sum_le_integral {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) {K : ℕ} (hK : 0 < K) :
    (∑ k ∈ range K, f ((k : ℝ) / K)) / K ≤ ∫ c in (0 : ℝ)..1, f c := by
  have hKp : (0 : ℝ) < K := by exact_mod_cast hK
  have h := MonotoneOn.sum_le_integral (x₀ := 0) (a := K) (idriem_mono hf hK)
  rw [idriem_int f hK] at h
  rw [div_le_iff₀ hKp, mul_comm]
  simpa using h

/-- Right Riemann sum of a monotone function is above the integral. -/
theorem id_integral_le_right_sum {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) {K : ℕ} (hK : 0 < K) :
    ∫ c in (0 : ℝ)..1, f c ≤ (∑ k ∈ range K, f (((k : ℝ) + 1) / K)) / K := by
  have hKp : (0 : ℝ) < K := by exact_mod_cast hK
  have h := MonotoneOn.integral_le_sum (x₀ := 0) (a := K) (idriem_mono hf hK)
  rw [idriem_int f hK] at h
  rw [le_div_iff₀ hKp, mul_comm]
  simpa using h

end GwPaper.Ik
