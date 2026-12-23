-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Homogeneous parts from an identity on all scalings (package `SpXHomog`)

Source: SPINE2.md Lemma 2.2, proof, last step ("the identity holds on a set with interior, so homogeneous parts agree").
Here in the form used: both sides are finite sums of functions homogeneous of degree `j` under `y ↦ t • y`, and the
sums agree for all `y`; then the parts agree. Plus the homogeneity of `degPart` and of `patLam`.

Proof plan.
1. `homog_parts_eq`: fix `y`; the polynomial `Q(t) = ∑_{j<M} C (F j y - G j y) * X^j` has `Q.eval t = 0` for all `t`
   (`hF`, `hG`, `hsum` at `t • y`). `Polynomial.funext` (or `eq_zero_of_infinite_isRoot`) gives `Q = 0`; read off
   coefficient `j` (`Polynomial.finsetSum_coeff`, `coeff_C_mul_X_pow`).
2. `spx_degPart_smul`: `∏_{i∈S} (t * y i) = t^{|S|} ∏ y i` (`Finset.prod_mul_distrib`, `prod_const`), `|S| = j` on
   `powersetCard j`; `Finset.mul_sum`.
3. `patLam_smul`: `blkF (t • μ) i B e = t^e blkF μ i B e` (`mul_pow`, `Finset.mul_sum`, `ite` with `mul_zero`);
   `patF` is a list product: induction on `P` (`List.map_cons`, `List.prod_cons`, `patDeg` = sum of `e`, `pow_add`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem homog_parts_eq (M : ℕ) (F G : ℕ → (ι → ℝ) → ℝ)
    (hF : ∀ j t y, F j (t • y) = t ^ j * F j y) (hG : ∀ j t y, G j (t • y) = t ^ j * G j y)
    (hsum : ∀ y, ∑ j ∈ range M, F j y = ∑ j ∈ range M, G j y) :
    ∀ j < M, ∀ y, F j y = G j y := by
  intro j hj y
  -- the polynomial Q(t) = ∑_{k<M} (F k y - G k y) t^k vanishes on all of ℝ, hence is zero
  have hQ : ∑ k ∈ range M, Polynomial.C (F k y - G k y) * Polynomial.X ^ k = (0 : Polynomial ℝ) := by
    apply Polynomial.funext
    intro t
    have h' := hsum (t • y)
    simp only [hF, hG] at h'
    have key : ∑ k ∈ range M, (F k y - G k y) * t ^ k
        = ∑ k ∈ range M, t ^ k * F k y - ∑ k ∈ range M, t ^ k * G k y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [key, sub_eq_zero]
    exact h'
  -- read off the coefficient of X^j
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff j) hQ
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hj, ite_true] at hc
  exact sub_eq_zero.mp hc

theorem spx_degPart_smul (f : (ι → Bool) → ℝ) (j : ℕ) (t : ℝ) (y : ι → ℝ) :
    degPart f j (t • y) = t ^ j * degPart f j y := by
  unfold degPart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcard : S.card = j := (mem_powersetCard.mp hS).2
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  ring

/-- A block factor is homogeneous of degree `e` in `μ`: `blkF (t • μ) = t^e blkF μ`. -/
private lemma blkF_smul {D : ℕ} (t : ℝ) (μ : ι → ℝ) (i : Fin D → ι) (B : Finset (Fin D)) (e : ℕ) :
    blkF (t • μ) i B e = t ^ e * blkF μ i B e := by
  unfold blkF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : ∀ a ∈ B, i a = l <;> simp [h, Pi.smul_apply, smul_eq_mul, mul_pow]

/-- Product over a pattern cons-cell splits off its first block factor. -/
private lemma patF_cons {D : ℕ} (μ : ι → ℝ) (i : Fin D → ι) (Be : Finset (Fin D) × ℕ)
    (P : List (Finset (Fin D) × ℕ)) :
    patF μ i (Be :: P) = blkF μ i Be.1 Be.2 * patF μ i P := by
  simp [patF]

/-- A pattern product is homogeneous of degree `patDeg P` in `μ`. -/
private lemma patF_smul {D : ℕ} (t : ℝ) (μ : ι → ℝ) (i : Fin D → ι) (P : List (Finset (Fin D) × ℕ)) :
    patF (t • μ) i P = t ^ patDeg P * patF μ i P := by
  induction P with
  | nil => simp [patF, patDeg]
  | cons Be P ih =>
    have hdeg : patDeg (Be :: P) = Be.2 + patDeg P := by simp [patDeg]
    rw [hdeg, patF_cons, patF_cons, ih, blkF_smul, pow_add]
    ring

theorem patLam_smul {D : ℕ} (P : List (Finset (Fin D) × ℕ)) (T : (Fin D → ι) → ℝ) (t : ℝ) (μ : ι → ℝ) :
    patLam P T (t • μ) = t ^ patDeg P * patLam P T μ := by
  unfold patLam
  simp only [patF_smul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end GwExponent.Algebra
