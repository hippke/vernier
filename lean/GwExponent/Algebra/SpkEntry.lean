-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkDilAlg
import GwExponent.Algebra.SpkWords
import GwExponent.Algebra.SpkFrob
import GwExponent.Algebra.SpkFrameC

/-!
# Frame estimate applied entrywise to the eighth power of the dilation (package `SpkEntry`)

With a frame bound `K` at word length 8 (`K ≥ 0`):
  `E_θ ‖dil(M(μ_θ))⁸‖_F² ≤ K ∑_{|w| = 8} ‖rlet A w₀ ⋯ rlet A w₇‖_F²`.

Source: SPIKE.md Thm 1 steps 3-4. Model: `MatrixFrame.lean` (`frob_pow8_frame`, real case).

Proof plan.
1. `dil (liftM A (cmean μ θ)) = ∑_k (μ_θ k : ℂ) • rlet A k` (`dil_liftM_cmean`), so by `pow_sum_smul`
   `dil(..)⁸ = ∑_w (∏_t μ_θ(w t) : ℂ) • wprod (rlet A) w`.
2. Entry `(a, b)`: `(∑_w z_w • W_w) a b = ∑_w (W_w a b) * z_w` (`Matrix.sum_apply`, `Matrix.smul_apply`,
   `smul_eq_mul`, `mul_comm`). Hence `cfrob (dil(..)⁸) = ∑_a ∑_b ‖∑_w (W_w a b) * (∏ μ : ℂ)‖²`.
3. `eθ` of a double finite sum is the double sum of `eθ` (private helper: unfold `eθ`, `Finset.sum_comm`,
   `Finset.sum_div`; as `mf_eθ_sum` in `MatrixFrame.lean`).
4. `frame_complex μ hF (fun w => W_w a b)` for each `(a, b)`; sum over `a, b`; `Finset.mul_sum`, swap sums
   (`Finset.sum_comm`) to get `K * ∑_w cfrob (W_w)`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {L r c : Type*} [Fintype L] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
variable {Θ : Type*} [Fintype Θ]

/-- `eθ` is additive over a finite sum of functions of `θ`. -/
private lemma spkE_eθ_sum {β : Type*} [Fintype β] (f : β → Θ → ℝ) :
    eθ (fun θ => ∑ i, f i θ) = ∑ i, eθ (f i) := by
  simp only [eθ]
  rw [Finset.sum_comm, Finset.sum_div]

/-- The eighth power of the dilated mean vector expands over words of length 8 in the real letters
`rlet A`, with the real coefficient `∏_t μ_θ(w t)`. -/
private lemma spkE_dil_pow8 (A : L → Matrix r c ℂ) (μ : Θ → L × Fin 2 → ℝ) (θ : Θ) :
    dil (liftM A (cmean μ θ)) ^ 8 =
      ∑ w : Fin 8 → L × Fin 2, ((∏ t, μ θ (w t) : ℝ) : ℂ) • wprod (rlet A) w := by
  rw [dil_liftM_cmean]
  exact pow_sum_smul (rlet A) (μ θ) 8

/-- Entrywise form of the eighth power: the `(a, b)` entry of the Frobenius sum is a complex combination of
the entries `wprod (rlet A) w a b` with the real product coefficients. -/
private lemma spkE_cfrob_dil_pow8 (A : L → Matrix r c ℂ) (μ : Θ → L × Fin 2 → ℝ) (θ : Θ) :
    cfrob (dil (liftM A (cmean μ θ)) ^ 8) =
      ∑ a, ∑ b, ‖∑ w : Fin 8 → L × Fin 2, wprod (rlet A) w a b * ((∏ t, μ θ (w t) : ℝ) : ℂ)‖ ^ 2 := by
  rw [spkE_dil_pow8]
  unfold cfrob
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem eθ_cfrob_dil_pow8_le (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hF : FrameBound μ 8 K)
    (A : L → Matrix r c ℂ) :
    eθ (fun θ => cfrob (dil (liftM A (cmean μ θ)) ^ 8)) ≤
      K * ∑ w : Fin 8 → L × Fin 2, cfrob (wprod (rlet A) w) := by
  -- Frame bound applied to each entry `(a, b)`, with complex coefficients `wprod (rlet A) w a b`.
  have hent : ∀ a b : r ⊕ c, eθ (fun θ => ‖∑ w : Fin 8 → L × Fin 2, wprod (rlet A) w a b *
        ((∏ t, μ θ (w t) : ℝ) : ℂ)‖ ^ 2) ≤ K * ∑ w : Fin 8 → L × Fin 2, ‖wprod (rlet A) w a b‖ ^ 2 :=
    fun a b => frame_complex μ hF (fun w => wprod (rlet A) w a b)
  calc eθ (fun θ => cfrob (dil (liftM A (cmean μ θ)) ^ 8))
      = eθ (fun θ => ∑ a, ∑ b, ‖∑ w : Fin 8 → L × Fin 2, wprod (rlet A) w a b *
          ((∏ t, μ θ (w t) : ℝ) : ℂ)‖ ^ 2) := by
        simp only [spkE_cfrob_dil_pow8]
    _ = ∑ a, ∑ b, eθ (fun θ => ‖∑ w : Fin 8 → L × Fin 2, wprod (rlet A) w a b *
          ((∏ t, μ θ (w t) : ℝ) : ℂ)‖ ^ 2) := by
        rw [spkE_eθ_sum]
        exact Finset.sum_congr rfl fun a _ => spkE_eθ_sum _
    _ ≤ ∑ a, ∑ b, K * ∑ w : Fin 8 → L × Fin 2, ‖wprod (rlet A) w a b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b
    _ = K * ∑ a, ∑ b, ∑ w : Fin 8 → L × Fin 2, ‖wprod (rlet A) w a b‖ ^ 2 := by
        simp only [Finset.mul_sum]
    _ = K * ∑ w : Fin 8 → L × Fin 2, cfrob (wprod (rlet A) w) := by
        congr 1
        unfold cfrob
        calc ∑ a, ∑ b, ∑ w : Fin 8 → L × Fin 2, ‖wprod (rlet A) w a b‖ ^ 2
            = ∑ a, ∑ w : Fin 8 → L × Fin 2, ∑ b, ‖wprod (rlet A) w a b‖ ^ 2 :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ w : Fin 8 → L × Fin 2, ∑ a, ∑ b, ‖wprod (rlet A) w a b‖ ^ 2 := Finset.sum_comm

end GwExponent.Algebra
