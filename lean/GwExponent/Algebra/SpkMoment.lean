-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkEntry
import GwExponent.Algebra.SpkDilNorm
import GwExponent.Algebra.SpkWordFrob
import GwExponent.Algebra.SpkContract

/-!
# Theorem 1 of SPIKE.md, generic form (package `SpkMoment`)

For any real mean family `μ : Θ → L × Fin 2 → ℝ` with a frame bound `K ≥ 0` at word length 8, any lift
`A : L → Matrix r c ℂ` and any `s ≥ 0` with `RowColBound A s`:
  `E_θ ‖M(μ_θ)‖¹⁶ ≤ 2⁸ K s⁷ ‖M‖_HS²`.
With `s = σ²` this is `2⁸ K σ¹⁶ d_eff` (package `SpkTail`).

Source: SPIKE.md sect. 2.1, Theorem 1 and its proof (steps 1-6).

Proof plan.
1. Pointwise `2 ‖M(μ_θ)‖¹⁶ ≤ cfrob (dil (M(μ_θ))⁸)` (`specNorm_pow16_le_dil`), so (private `eθ` monotonicity and
   constant factor, as in `MatrixFrame.lean`) `2 E_θ ‖M‖¹⁶ ≤ E_θ cfrob (dil(..)⁸)`.
2. `eθ_cfrob_dil_pow8_le`: `≤ K ∑_{|w|=8} cfrob (wprod (rlet A) w)`.
3. `sum_cfrob_wprod_succ (rlet A) (c := 2 * s) (by positivity) (rlet_contract A hA) 7`:
   `∑_{|w|=8} cfrob (wprod ..) ≤ (2 s)⁷ ∑_k cfrob (rlet A k)`, and `sum_cfrob_rlet`: `= (2 s)⁷ · 4 hsSq A`.
4. `K ≥ 0` (`mul_le_mul_of_nonneg_left`): `2 E ≤ K (2s)⁷ 4 hsSq = 2⁹ K s⁷ hsSq`; divide by 2 (`linarith` after
   `ring_nf`, or `nlinarith`). Note `(2 * s)^7 * 4 = 2^9 * s^7` (`ring`).
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {L r c : Type*} [Fintype L] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
variable {Θ : Type*} [Fintype Θ]

/-- `eθ` is monotone. -/
private lemma spkM_eθ_mono {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) : eθ f ≤ eθ g := by
  unfold eθ
  gcongr with θ
  exact h θ

/-- `eθ` commutes with a constant factor. -/
private lemma spkM_eθ_const_mul (c₀ : ℝ) (f : Θ → ℝ) : eθ (fun θ => c₀ * f θ) = c₀ * eθ f := by
  unfold eθ
  rw [← Finset.mul_sum]
  ring

/-- Theorem 1 of SPIKE.md, generic form: the moment `E_θ ‖M(μ_θ)‖¹⁶` is at most `2⁸ K s⁷ ‖M‖_HS²`.

Proof: `2 ‖M‖¹⁶ ≤ ‖dil M ^ 8‖_F²` pointwise (`specNorm_pow16_le_dil`); the frame bound entrywise
(`eθ_cfrob_dil_pow8_le`); the word sum over length 8 of the real letters is contracted by `(2s)⁷` (step 3,
using `rlet_contract`), and `∑_k ‖rlet A k‖_F² = 4 ‖M‖_HS²` (`sum_cfrob_rlet`). -/
theorem spike_moment_of_bound (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hF : FrameBound μ 8 K) (A : L → Matrix r c ℂ) {s : ℝ} (hs : 0 ≤ s) (hA : RowColBound A s) :
    eθ (fun θ => specNorm (liftM A (cmean μ θ)) ^ 16) ≤ 2 ^ 8 * K * s ^ 7 * hsSq A := by
  -- step 1: `2 ‖M(μ_θ)‖¹⁶ ≤ ‖dil (M(μ_θ))⁸‖_F²`, pointwise in `θ`
  have hstep1 : eθ (fun θ => 2 * specNorm (liftM A (cmean μ θ)) ^ 16) ≤
      eθ (fun θ => cfrob (dil (liftM A (cmean μ θ)) ^ 8)) :=
    spkM_eθ_mono fun θ => specNorm_pow16_le_dil _
  rw [spkM_eθ_const_mul] at hstep1
  -- step 2: frame bound applied entrywise to the eighth power of the dilation
  have hstep2 := eθ_cfrob_dil_pow8_le μ hF A
  -- step 3: word sum of length 8 in the real letters, contracted by `2s`, and `∑_k ‖rlet A k‖_F² = 4 hsSq`
  have hsum : ∑ w : Fin 8 → L × Fin 2, cfrob (wprod (rlet A) w) ≤ (2 * s) ^ 7 * (4 * hsSq A) := by
    have h3 := sum_cfrob_wprod_succ (rlet A) (c := 2 * s) (by linarith) (rlet_contract A hA) 7
    rw [sum_cfrob_rlet] at h3
    exact h3
  -- step 4: combine with `K ≥ 0`, then divide by 2
  have hK2 : K * ∑ w : Fin 8 → L × Fin 2, cfrob (wprod (rlet A) w) ≤
      K * ((2 * s) ^ 7 * (4 * hsSq A)) :=
    mul_le_mul_of_nonneg_left hsum hK
  have e : K * ((2 * s) ^ 7 * (4 * hsSq A)) = 2 * (2 ^ 8 * K * s ^ 7 * hsSq A) := by ring
  have key : 2 * eθ (fun θ => specNorm (liftM A (cmean μ θ)) ^ 16) ≤
      2 * (2 ^ 8 * K * s ^ 7 * hsSq A) := by
    linarith
  linarith

end GwExponent.Algebra
