-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkCat
import GwExponent.Algebra.SpkAttain

/-!
# The noise scale `σ²`: bound, maximisers, positivity (package `SpkSigma`)

* `σ² ≥ 0`, and `RowColBound A σ²`: `∑_l |A_lᴴ x|² ≤ σ² |x|²`, `∑_l |A_l y|² ≤ σ² |y|²`;
* maximisers: `x` with `|x|² ≤ 1` and `‖∑ A Aᴴ‖ ≤ ∑_l |A_lᴴ x|²`; `y` likewise for `∑ Aᴴ A`
  (the unit vector "attaining σ" in the proof of Lemma 0 (b));
* `σ² > 0` as soon as some `A_l ≠ 0` ("not all zero" in Theorem 1).

Source: SPIKE.md sect. 1 (definitions, Lemma 0 (b) proof, first line).

Proof plan.
1. `sigmaSq_nonneg`: `le_max_of_le_left (specNorm_nonneg _)`.
2. `rowColBound_sigmaSq`: row part: `cnsq_rowCat`, `cnsq_mulVec_le ((rowCat A)ᴴ) x`, `specNorm_sum_AAH`,
   `le_max_left`, `mul_le_mul_of_nonneg_right _ (cnsq_nonneg x)`. Column part: `cnsq_colCat`, `cnsq_mulVec_le`,
   `specNorm_sum_AHA`, `le_max_right`.
3. `exists_row_witness`: `exists_specNorm_attained ((rowCat A)ᴴ)`, `cnsq_rowCat`, `specNorm_sum_AAH`.
   `exists_col_witness`: `exists_specNorm_attained (colCat A)`, `cnsq_colCat`, `specNorm_sum_AHA`.
4. `sigmaSq_pos_of_ne`: from `A l ≠ 0` get `a b` with `A l a b ≠ 0` (`Matrix.ext`/`funext` contrapositive);
   `y = Pi.single b 1`, `cnsq y = 1`; `(A l *ᵥ y) a = A l a b` (`Matrix.mulVec_single_one`), so
   `0 < ‖A l a b‖² ≤ cnsq (A l *ᵥ y) ≤ ∑_l' cnsq (A l' *ᵥ y) ≤ σ² · 1` (`Finset.single_le_sum`, step 2).
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {L r c : Type*} [Fintype L] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]

theorem sigmaSq_nonneg (A : L → Matrix r c ℂ) : 0 ≤ sigmaSq A := by
  unfold sigmaSq
  exact le_max_of_le_left (specNorm_nonneg _)

theorem rowColBound_sigmaSq (A : L → Matrix r c ℂ) : RowColBound A (sigmaSq A) := by
  constructor
  · intro x
    have h1 : ∑ l, cnsq ((A l)ᴴ *ᵥ x) = cnsq ((rowCat A)ᴴ *ᵥ x) := (cnsq_rowCat A x).symm
    have h2 := cnsq_mulVec_le ((rowCat A)ᴴ) x
    have h3 : specNorm ((rowCat A)ᴴ) ^ 2 ≤ sigmaSq A := by
      rw [← specNorm_sum_AAH A]
      unfold sigmaSq
      exact le_max_left _ _
    rw [h1]
    exact le_trans h2 (mul_le_mul_of_nonneg_right h3 (cnsq_nonneg x))
  · intro y
    have h1 : ∑ l, cnsq (A l *ᵥ y) = cnsq (colCat A *ᵥ y) := (cnsq_colCat A y).symm
    have h2 := cnsq_mulVec_le (colCat A) y
    have h3 : specNorm (colCat A) ^ 2 ≤ sigmaSq A := by
      rw [← specNorm_sum_AHA A]
      unfold sigmaSq
      exact le_max_right _ _
    rw [h1]
    exact le_trans h2 (mul_le_mul_of_nonneg_right h3 (cnsq_nonneg y))

theorem exists_row_witness (A : L → Matrix r c ℂ) :
    ∃ x : r → ℂ, cnsq x ≤ 1 ∧ specNorm (∑ l, A l * (A l)ᴴ) ≤ ∑ l, cnsq ((A l)ᴴ *ᵥ x) := by
  obtain ⟨x, hx1, hx2⟩ := exists_specNorm_attained ((rowCat A)ᴴ)
  refine ⟨x, hx1, ?_⟩
  rw [specNorm_sum_AAH, ← cnsq_rowCat A x]
  exact hx2

theorem exists_col_witness (A : L → Matrix r c ℂ) :
    ∃ y : c → ℂ, cnsq y ≤ 1 ∧ specNorm (∑ l, (A l)ᴴ * A l) ≤ ∑ l, cnsq (A l *ᵥ y) := by
  obtain ⟨y, hy1, hy2⟩ := exists_specNorm_attained (colCat A)
  refine ⟨y, hy1, ?_⟩
  rw [specNorm_sum_AHA, ← cnsq_colCat A y]
  exact hy2

theorem sigmaSq_pos_of_ne (A : L → Matrix r c ℂ) (h : ∃ l, A l ≠ 0) : 0 < sigmaSq A := by
  obtain ⟨l, hl⟩ := h
  have hex : ∃ a b, A l a b ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hl (by ext a b; simp [hc a b])
  obtain ⟨a, b, hab⟩ := hex
  have hcy : cnsq (Pi.single b 1 : c → ℂ) = 1 := by
    unfold cnsq
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]
  have hAy : (A l *ᵥ (Pi.single b 1 : c → ℂ)) a = A l a b := by
    simp [Matrix.mulVec_single]
  have hpos : 0 < ‖A l a b‖ ^ 2 := by
    have : 0 < ‖A l a b‖ := norm_pos_iff.mpr hab
    positivity
  have h1 : ‖A l a b‖ ^ 2 ≤ cnsq (A l *ᵥ (Pi.single b 1 : c → ℂ)) := by
    rw [← hAy]
    unfold cnsq
    exact Finset.single_le_sum (f := fun a' => ‖(A l *ᵥ (Pi.single b 1 : c → ℂ)) a'‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ a)
  have h2 : cnsq (A l *ᵥ (Pi.single b 1 : c → ℂ))
      ≤ ∑ l', cnsq (A l' *ᵥ (Pi.single b 1 : c → ℂ)) :=
    Finset.single_le_sum (f := fun l' => cnsq (A l' *ᵥ (Pi.single b 1 : c → ℂ)))
      (fun i _ => cnsq_nonneg _) (Finset.mem_univ l)
  have h3 := (rowColBound_sigmaSq A).2 (Pi.single b 1)
  rw [hcy, mul_one] at h3
  linarith

end GwExponent.Algebra
