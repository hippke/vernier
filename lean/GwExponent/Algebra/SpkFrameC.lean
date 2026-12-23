-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkDefs

/-!
# The frame bound for complex coefficients (package `SpkFrameC`)

`FrameBound μ j K` is stated for real coefficients. For complex coefficients `c` (and real means `μ`):
  `E_θ |∑_w c_w μ_{θ,w}|² ≤ K ∑_w |c_w|²`
(apply the real bound to `Re c` and `Im c` and add).

Source: SPIKE.md Thm 1 step 4 ("arbitrary complex coefficients"); `FrameBound` in `Defs.lean`.

Proof plan.
1. For each `θ`, with `S = ∑_w c_w (∏_t μ_θ(w t) : ℂ)`: `S.re = ∑_w (c w).re * ∏_t μ_θ(w t)` and
   `S.im = ∑_w (c w).im * ∏_t μ_θ(w t)` (`Complex.re_sum`, `Complex.im_sum`, `Complex.mul_re`, `Complex.mul_im`,
   `Complex.ofReal_re`, `Complex.ofReal_im`, `mul_zero`, `sub_zero`, `add_zero`).
2. `‖S‖² = S.re² + S.im²` (`Complex.sq_norm`, `Complex.normSq_apply`, `sq`).
3. `eθ` is additive (unfold `eθ`, `Finset.sum_add_distrib`, `add_div`); `hF (fun w => (c w).re)` and
   `hF (fun w => (c w).im)`; `K ∑ re² + K ∑ im² = K ∑ ‖c‖²` (`mul_add`, `Finset.sum_add_distrib`, step 2 for `c w`).
-/

open Finset

namespace GwExponent.Algebra

/-- `eθ` is additive: the uniform mean of a sum is the sum of the uniform means. -/
private lemma spkC_eθ_add {Θ : Type*} [Fintype Θ] (f g : Θ → ℝ) :
    eθ (fun θ => f θ + g θ) = eθ f + eθ g := by
  unfold eθ
  rw [Finset.sum_add_distrib, add_div]

/-- The squared modulus of a complex combination of real product monomials splits into the squares of
its real and imaginary parts, each a real combination with the real parts/imaginary parts of the
coefficients. -/
private lemma spkC_norm_sq {κ Θ : Type*} [Fintype κ] (μ : Θ → κ → ℝ) {j : ℕ}
    (c : (Fin j → κ) → ℂ) (θ : Θ) :
    ‖∑ w : Fin j → κ, c w * ((∏ t, μ θ (w t) : ℝ) : ℂ)‖ ^ 2 =
      (∑ w : Fin j → κ, (c w).re * ∏ t, μ θ (w t)) ^ 2 +
        (∑ w : Fin j → κ, (c w).im * ∏ t, μ θ (w t)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    zero_add]
  ring

/-- Frame bound for complex coefficients: apply the real frame bound to the real and imaginary parts of
`c` and add. -/
theorem frame_complex {κ Θ : Type*} [Fintype κ] [Fintype Θ] (μ : Θ → κ → ℝ) {j : ℕ} {K : ℝ}
    (hF : FrameBound μ j K) (c : (Fin j → κ) → ℂ) :
    eθ (fun θ => ‖∑ w : Fin j → κ, c w * ((∏ t, μ θ (w t) : ℝ) : ℂ)‖ ^ 2) ≤
      K * ∑ w, ‖c w‖ ^ 2 := by
  have hre : eθ (fun θ => (∑ w : Fin j → κ, (c w).re * ∏ t, μ θ (w t)) ^ 2) ≤
      K * ∑ w, (c w).re ^ 2 := hF (fun w => (c w).re)
  have him : eθ (fun θ => (∑ w : Fin j → κ, (c w).im * ∏ t, μ θ (w t)) ^ 2) ≤
      K * ∑ w, (c w).im ^ 2 := hF (fun w => (c w).im)
  have hn : ∑ w, ‖c w‖ ^ 2 = ∑ w, (c w).re ^ 2 + ∑ w, (c w).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [spkC_norm_sq μ c]
  rw [spkC_eθ_add, hn, mul_add]
  exact add_le_add hre him

end GwExponent.Algebra
