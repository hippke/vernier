-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineCore

/-!
# The free last block (package `SpineTail`)

If `T(u ++ v) = ∑_k ψ_k(u) R_k(v)` with `ψ` ONZ on words of length `a`, then
`|⟨T, y^{⊗(a+b)}⟩| ≤ ‖b(y)‖ ‖T‖ h^b` whenever `∑ y² ≤ h²` (MLS Lemma 4.1 (iii)).

Proof plan. `z_k(v) := ∑_u ψ_k(u) T(u ++ v)`; `onz_proj_append` gives `T(u ++ v) = ∑_k ψ_k(u) z_k(v)`, so
(`tEval_append`) `tEval T y = ∑_k bvec ψ y k * tEval z_k y`. Cauchy-Schwarz over `k`
(`Finset.sum_mul_sq_le_sq_mul_sq`), `tEval_sq_le` for each `z_k`, `onz_bessel_append` (`∑_k ‖z_k‖² ≤ ‖T‖²`);
then `Real.sqrt` monotonicity, `Real.sqrt_mul_self`, `(h²)^b = (h^b)²` and `0 ≤ h`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matched response along the first block: `T(y) = ∑_k b_k(y) z_k(y)` with `z_k(v) = ∑_u ψ_k(u) T(u ++ v)`. -/
private theorem tail_decomp {a b s : ℕ} {ψ : Fin s → (Fin a → ι) → ℝ} (hψ : IsONZ ψ) (T : (Fin (a + b) → ι) → ℝ)
    (hrep : ∃ R : Fin s → (Fin b → ι) → ℝ, ∀ u v, T (Fin.append u v) = ∑ k, ψ k u * R k v) (y : ι → ℝ) :
    tEval T y = ∑ k, bvec ψ y k * tEval (fun v => ∑ u, ψ k u * T (Fin.append u v)) y := by
  rw [tEval_append]
  calc ∑ u : Fin a → ι, ∑ v : Fin b → ι, T (Fin.append u v) * ((∏ i, y (u i)) * ∏ i, y (v i))
      = ∑ u : Fin a → ι, ∑ v : Fin b → ι, ∑ k, (ψ k u * ∑ u' : Fin a → ι, ψ k u' * T (Fin.append u' v))
          * ((∏ i, y (u i)) * ∏ i, y (v i)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          rw [onz_proj_append hψ T hrep u v, Finset.sum_mul]
    _ = ∑ u : Fin a → ι, ∑ k, ∑ v : Fin b → ι, (ψ k u * ∑ u' : Fin a → ι, ψ k u' * T (Fin.append u' v))
          * ((∏ i, y (u i)) * ∏ i, y (v i)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ k, ∑ u : Fin a → ι, ∑ v : Fin b → ι, (ψ k u * ∑ u' : Fin a → ι, ψ k u' * T (Fin.append u' v))
          * ((∏ i, y (u i)) * ∏ i, y (v i)) := Finset.sum_comm
    _ = ∑ k, bvec ψ y k * tEval (fun v => ∑ u, ψ k u * T (Fin.append u v)) y := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [bvec, tEval]
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem tail_bound {a b s : ℕ} {ψ : Fin s → (Fin a → ι) → ℝ} (hψ : IsONZ ψ) (T : (Fin (a + b) → ι) → ℝ)
    (hrep : ∃ R : Fin s → (Fin b → ι) → ℝ, ∀ u v, T (Fin.append u v) = ∑ k, ψ k u * R k v)
    {y : ι → ℝ} {h : ℝ} (hh : 0 ≤ h) (hy : ∑ i, y i ^ 2 ≤ h ^ 2) :
    |tEval T y| ≤ Real.sqrt (nsq (bvec ψ y)) * Real.sqrt (tNormSq T) * h ^ b := by
  have hdec := tail_decomp hψ T hrep y
  have hcs : (∑ k, bvec ψ y k * tEval (fun v => ∑ u, ψ k u * T (Fin.append u v)) y) ^ 2
      ≤ nsq (bvec ψ y) * ∑ k, tEval (fun v => ∑ u, ψ k u * T (Fin.append u v)) y ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hA : 0 ≤ nsq (bvec ψ y) := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hC : 0 ≤ tNormSq T := Finset.sum_nonneg fun w _ => sq_nonneg _
  have hHb : 0 ≤ h ^ b := pow_nonneg hh b
  have hpow : (h ^ 2) ^ b = (h ^ b) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hB : ∑ k, tNormSq (fun v => ∑ u, ψ k u * T (Fin.append u v)) ≤ tNormSq T :=
    onz_bessel_append hψ T
  have hsum : ∑ k, tEval (fun v => ∑ u, ψ k u * T (Fin.append u v)) y ^ 2
      ≤ tNormSq T * (h ^ b) ^ 2 := by
    calc ∑ k, tEval (fun v => ∑ u, ψ k u * T (Fin.append u v)) y ^ 2
        ≤ ∑ k, tNormSq (fun v => ∑ u, ψ k u * T (Fin.append u v)) * (h ^ 2) ^ b :=
          Finset.sum_le_sum fun k _ => tEval_sq_le _ hy
      _ = (∑ k, tNormSq (fun v => ∑ u, ψ k u * T (Fin.append u v))) * (h ^ 2) ^ b :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ tNormSq T * (h ^ 2) ^ b := mul_le_mul_of_nonneg_right hB (pow_nonneg (sq_nonneg h) b)
      _ = tNormSq T * (h ^ b) ^ 2 := by rw [hpow]
  have hX : (tEval T y) ^ 2 ≤ nsq (bvec ψ y) * (tNormSq T * (h ^ b) ^ 2) := by
    rw [hdec]
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsum hA)
  have hR : 0 ≤ Real.sqrt (nsq (bvec ψ y)) * Real.sqrt (tNormSq T) * h ^ b := by positivity
  have hsq : (Real.sqrt (nsq (bvec ψ y)) * Real.sqrt (tNormSq T) * h ^ b) ^ 2
      = nsq (bvec ψ y) * (tNormSq T * (h ^ b) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]
    ring
  exact abs_le_of_sq_le_sq (hsq ▸ hX) hR

end GwExponent.Algebra
