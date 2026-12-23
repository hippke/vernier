-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevLinear
import GwExponent.Algebra.LevIndep

/-!
# Null moments and response of `T = ∑_r v_r w'_r` with an orthonormal A side

Source: LEVELSET.md Thm A, steps (i) and (ii).

Statements (`A`, `B` disjoint, `v` null-orthonormal in `L²₀(A)`, `w'_r ∈ L²₀(B)`, `T = ∑_r v_r w'_r`):
* `lev_T_mean`: `E₀ T = 0`.
* `lev_T_shift`: `u_T(θ) = ∑_r u_{v_r}(θ) u_{w'_r}(θ)`.
* `lev_T_nullVar`: `σ_T² = nullVar T = ∑_r E₀ w'_r²`.

Plan. Mean: `lev_mlExt_lin` with `c = 1` after writing `T` as a sum of products (or `mlExt` of a sum,
`Finset.sum_comm`), and `lev_mean_mul` per term. Response: linearity of `shift` over the sum (as in
`lev_shift_lin`, coefficients `1`) and `lev_shift_mul` per term. Variance: `lev_nullVar_of_centred` (mean `0`),
expand `T² = ∑_{r,s} (v_r w'_r)(v_s w'_s)`, `lev_nullIp_mul` gives `E₀[v_r v_s] E₀[w'_r w'_s]`, orthonormality
leaves `r = s` (`Finset.sum_ite_eq`), `E₀[w'_r w'_r] = E₀ w'_r²` (`sq`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The null expectation of a finite sum is the sum of the null expectations. This is
`lev_mlExt_lin` with all coefficients `1`. -/
private lemma mlExt_sum_eq {R : ℕ} (f : Fin R → (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => ∑ r, f r x) y = ∑ r, mlExt (f r) y := by
  have h := lev_mlExt_lin (fun _ : Fin R => (1 : ℝ)) f y
  simpa only [one_mul] using h

/-- Double-sum version of `mlExt_sum_eq`, applied twice. -/
private lemma mlExt_sum2_eq {R : ℕ} (g : Fin R → Fin R → (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => ∑ r, ∑ s, g r s x) y = ∑ r, ∑ s, mlExt (g r s) y := by
  rw [mlExt_sum_eq]
  exact Finset.sum_congr rfl fun r _ => mlExt_sum_eq (g r) y

theorem lev_T_mean {A B : Finset ι} (hAB : Disjoint A B) {R : ℕ} {v w' : Fin R → (ι → Bool) → ℝ}
    (hv : ∀ r, InL20 A (v r)) (hw : ∀ r, InL20 B (w' r)) :
    mlExt (fun x => ∑ r, v r x * w' r x) 0 = 0 := by
  rw [mlExt_sum_eq]
  exact Finset.sum_eq_zero fun r _ => lev_mean_mul hAB (hv r) (hw r).1

theorem lev_T_shift (μ : Θ → ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B) {R : ℕ}
    {v w' : Fin R → (ι → Bool) → ℝ} (hv : ∀ r, InL20 A (v r)) (hw : ∀ r, InL20 B (w' r)) (θ : Θ) :
    shift μ (fun x => ∑ r, v r x * w' r x) θ = ∑ r, shift μ (v r) θ * shift μ (w' r) θ := by
  have h := lev_shift_lin μ (fun _ : Fin R => (1 : ℝ)) (fun r x => v r x * w' r x) θ
  simp only [one_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun r _ => lev_shift_mul μ hAB (hv r) (hw r) θ

theorem lev_T_nullVar {A B : Finset ι} (hAB : Disjoint A B) {R : ℕ} {v w' : Fin R → (ι → Bool) → ℝ}
    (hv : ∀ r, InL20 A (v r)) (hvo : NullOrthonormal v) (hw : ∀ r, InL20 B (w' r)) :
    nullVar (fun x => ∑ r, v r x * w' r x) = ∑ r, mlExt (fun x => w' r x ^ 2) 0 := by
  have h0 := lev_T_mean hAB hv hw
  -- Pairwise product: `E₀[(v_r w'_r)(v_s w'_s)] = δ_rs E₀[w'_r w'_s]`.
  have key : ∀ r s, nullIp (fun x => v r x * w' r x) (fun x => v s x * w' s x)
      = (if r = s then 1 else 0) * nullIp (w' r) (w' s) := fun r s => by
    rw [lev_nullIp_mul hAB (hv r).1 (hv s).1 (hw r).1 (hw s).1, hvo r s]
  rw [lev_nullVar_of_centred h0]
  calc mlExt (fun x => (∑ r, v r x * w' r x) ^ 2) 0
      = ∑ r, ∑ s, nullIp (fun x => v r x * w' r x) (fun x => v s x * w' s x) := by
        have hsq : (fun x => (∑ r, v r x * w' r x) ^ 2)
            = fun x => ∑ r, ∑ s, (v r x * w' r x) * (v s x * w' s x) := by
          funext x
          rw [sq, Finset.sum_mul_sum]
        rw [hsq]
        exact mlExt_sum2_eq _ 0
    _ = ∑ r, ∑ s, (if r = s then 1 else 0) * nullIp (w' r) (w' s) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => key r s
    _ = ∑ r, nullIp (w' r) (w' r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ r, mlExt (fun x => w' r x ^ 2) 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [nullIp, sq]

end GwExponent.Algebra
