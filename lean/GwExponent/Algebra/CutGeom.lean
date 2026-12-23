-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutTransfer

/-!
# Lemma 3.1 with geometric frame constants (package `CutGeom`)

If `FrameBound μ k (C0 · H^k / D)` for every `k ≥ 8` and both sides of the cut have `≥ 8` rows, then with
`j = |κ|`: `E_θ |T(μ_θ)| ≤ C0 · √(2^j) · √(R H^j / j!) / D · ‖T‖`.
For the chirp `C0 = 729 Cbox8`, `H = h²`, `D = m⁶ = n²`, so the right side is
`C_0 2^{j/2} √(R λ_j) ‖T‖ / n` (LOWER.md Lemma 3.1 verbatim).

Proof plan.
1. `factorial_le_two_pow_mul`: `Nat.choose_mul_factorial_mul_factorial` (`(a+b)! = C(a+b,a) a! b!`) and
   `Nat.choose_le_two_pow`; cast to `ℝ`.
2. `cut_transfer_geom`: apply `cut_transfer` with `KA := C0 H^{|A|}/D`, `KB := C0 H^{|Aᶜ|}/D` (from `hfr`,
   `8 ≤ |A|`, `8 ≤ |Aᶜ|`; nonnegative by `positivity`). Simplify the radicand:
   `KA/|A|! · KB/|Aᶜ|! · R = C0² / D² · H^j R / (|A|! |Aᶜ|!)` (`pow_add`, `Finset.card_add_card_compl`), and
   `1/(|A|! |Aᶜ|!) ≤ 2^j / j!` by step 1. Then `Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_sq`
   (`C0/D ≥ 0`), `Real.sqrt_mul_self`; `mul_le_mul_of_nonneg_right` with `tNorm T ≥ 0` (`Real.sqrt_nonneg`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `(a+b)! ≤ 2^(a+b) · a! · b!`, from the binomial identity and `C(n,k) ≤ 2^n`. -/
theorem factorial_le_two_pow_mul (a b : ℕ) :
    ((a + b).factorial : ℝ) ≤ 2 ^ (a + b) * (a.factorial : ℝ) * (b.factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hc : ((a + b).choose a : ℝ) ≤ 2 ^ (a + b) := by
    exact_mod_cast Nat.choose_le_two_pow (a + b) a
  have h' : ((a + b).factorial : ℝ) =
      ((a + b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) := by
    exact_mod_cast h.symm
  have hp : (0 : ℝ) ≤ (a.factorial : ℝ) * (b.factorial : ℝ) := by positivity
  rw [h']
  have := mul_le_mul_of_nonneg_right hc hp
  linarith

/-- Algebraic core of `cut_transfer_geom`: the radicand of `cut_transfer` is at most
`(C0/D)² · 2^j · (R H^j / j!)` with `j = a + b`, using `j! ≤ 2^j a! b!`. -/
private lemma geom_radicand_le {C0 H D : ℝ} (hH : 0 ≤ H) (hD : 0 < D) (a b R : ℕ) :
    C0 * H ^ a / D / (a.factorial : ℝ) * (C0 * H ^ b / D / (b.factorial : ℝ)) * (R : ℝ) ≤
      (C0 / D) ^ 2 * (2 ^ (a + b) * ((R : ℝ) * H ^ (a + b) / ((a + b).factorial : ℝ))) := by
  have hp : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hq : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hf : ((a + b).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpos : (0 : ℝ) < (a.factorial : ℝ) * (b.factorial : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos a)) (Nat.cast_pos.mpr (Nat.factorial_pos b))
  have hfpos : (0 : ℝ) < ((a + b).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hM : 0 ≤ (C0 / D) ^ 2 * ((R : ℝ) * H ^ (a + b)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hH _))
  have hLHS : C0 * H ^ a / D / (a.factorial : ℝ) * (C0 * H ^ b / D / (b.factorial : ℝ)) * (R : ℝ) =
      (C0 / D) ^ 2 * ((R : ℝ) * H ^ (a + b)) / ((a.factorial : ℝ) * (b.factorial : ℝ)) := by
    rw [pow_add]
    field_simp
  have hRHS : (C0 / D) ^ 2 * (2 ^ (a + b) * ((R : ℝ) * H ^ (a + b) / ((a + b).factorial : ℝ))) =
      (C0 / D) ^ 2 * ((R : ℝ) * H ^ (a + b)) * 2 ^ (a + b) / ((a + b).factorial : ℝ) := by
    ring
  rw [hLHS, hRHS, div_le_div_iff₀ hpos hfpos]
  have hf2 := factorial_le_two_pow_mul a b
  have := mul_le_mul_of_nonneg_left hf2 hM
  nlinarith [this]

theorem cut_transfer_geom (μ : Θ → ι → ℝ) {C0 H D : ℝ} (hC0 : 0 ≤ C0) (hH : 0 ≤ H) (hD : 0 < D)
    (hfr : ∀ k, 8 ≤ k → FrameBound μ k (C0 * H ^ k / D)) (χ : ι → κ) (A : Finset κ)
    (hA8 : 8 ≤ A.card) (hB8 : 8 ≤ Aᶜ.card) {R : ℕ} (T : (κ → ι) → ℝ) (hT : SetML χ T)
    (hR : CutRankLE A R T) :
    resp μ T ≤
      C0 * Real.sqrt (2 ^ Fintype.card κ) *
        Real.sqrt (R * H ^ Fintype.card κ / ((Fintype.card κ).factorial : ℝ)) / D * tNorm T := by
  have hKA : 0 ≤ C0 * H ^ A.card / D := div_nonneg (mul_nonneg hC0 (pow_nonneg hH _)) hD.le
  have hKB : 0 ≤ C0 * H ^ Aᶜ.card / D := div_nonneg (mul_nonneg hC0 (pow_nonneg hH _)) hD.le
  refine (cut_transfer μ χ A hKA hKB (hfr _ hA8) (hfr _ hB8) T hT hR).trans ?_
  have hj : Fintype.card κ = A.card + Aᶜ.card := (Finset.card_add_card_compl A).symm
  have hnn : 0 ≤ tNorm T := by
    unfold tNorm
    exact Real.sqrt_nonneg _
  rw [hj]
  refine mul_le_mul_of_nonneg_right ?_ hnn
  have hCD : 0 ≤ C0 / D := div_nonneg hC0 hD.le
  have hsplit : C0 * Real.sqrt (2 ^ (A.card + Aᶜ.card)) *
      Real.sqrt ((R : ℝ) * H ^ (A.card + Aᶜ.card) / ((A.card + Aᶜ.card).factorial : ℝ)) / D =
      Real.sqrt ((C0 / D) ^ 2 * (2 ^ (A.card + Aᶜ.card) *
        ((R : ℝ) * H ^ (A.card + Aᶜ.card) / ((A.card + Aᶜ.card).factorial : ℝ)))) := by
    rw [Real.sqrt_mul (sq_nonneg (C0 / D)),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ (A.card + Aᶜ.card)),
      Real.sqrt_sq hCD]
    ring
  refine (Real.sqrt_le_sqrt ?_).trans_eq hsplit.symm
  exact geom_radicand_le hH hD A.card Aᶜ.card R

end GwExponent.Algebra
