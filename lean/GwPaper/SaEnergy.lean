-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaRot
import GwPaper.SaSignal

/-!
# SaEnergy: the projection energy of one template as two complex sums

Statements:
* `sa_proj_eq`: `∑_p v_p Wck(θ)_{p i} = (∑_j ∑_a v(j,a) R_j(a,i)) / √mb`, `R_j = rotMat (phase θ j)`.
* `sa_energy`: `∑_i (∑_p v_p Wck(θ)_{p i})² = (|∑_j e^{-iΦ_θ(j)} z¹_j|² + |∑_j e^{-iΦ_θ(j)} z²_j|²) / mb`,
  with `z¹_j = saZ1 (v(j,·))`, `z²_j = saZ2 (v(j,·))` the complex detector samples of `v` at instant `j`.
Source: SaMain `frame_box` docstring (first step of the DFT argument).

## Proof plan
* `sa_proj_eq`: `simp_rw [sa_Wck_eq mb hmb]`; `Fintype.sum_prod_type` (`p = (j, a)`);
  `mul_div_assoc'`, `← Finset.sum_div` (twice). Pure rewriting.
* `sa_energy`: let `X i := ∑_p v_p Wck_{p i}`; `rw [sa_sumsq_four X]`, then show for the first pair
  `((X 0 : ℂ) + (X 1 : ℂ) I) = ((√mb)⁻¹ : ℝ) • ∑_j e^{-iΦ_j} z¹_j`:
  `sa_proj_eq` for `i = 0, 1`, `Complex.ofReal_div`, `Complex.ofReal_sum`, combine the two sums
  (`Finset.sum_add_distrib`, `Finset.sum_mul`) and apply `sa_rot_cpx1 (phase θ j) (fun a => v (j, a))`
  termwise (`Finset.sum_congr rfl`). Same with `sa_rot_cpx2` for `i = 2, 3`.
  Then `Complex.normSq_mul`, `Complex.normSq_ofReal`, `(√mb)⁻¹ * (√mb)⁻¹ = 1/mb`
  (`← mul_inv`, `Real.mul_self_sqrt (Nat.cast_nonneg _)`), `add_div`, `ring`.
  (Equivalently prove `(X 0 : ℂ) + X 1 * I = (∑ j, e^{-iΦ_j} z¹_j) / (√mb : ℂ)` and use
  `Complex.normSq_div`.)
-/

noncomputable section

open Complex Finset

namespace GwPaper.Sg

theorem sa_proj_eq (mb : ℕ) (hmb : 0 < mb) {S : ℕ} (θ : Tmpl S) (v : Coord → ℝ) (i : Fin 4) :
    ∑ p, v p * Wck mb θ p i =
      (∑ j : Fin nInst, ∑ a : Fin 4, v (j, a) * rotMat (phase θ (j : ℕ)) a i) / Real.sqrt mb := by
  simp_rw [sa_Wck_eq mb hmb]
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_div_assoc']

private theorem sa_energy_pair (mb : ℕ) (hmb : 0 < mb) {S : ℕ} (θ : Tmpl S) (v : Coord → ℝ)
    (i i' : Fin 4) (z : Fin nInst → ℂ)
    (hz : ∀ j : Fin nInst,
      ((∑ a : Fin 4, v (j, a) * rotMat (phase θ (j : ℕ)) a i : ℝ) : ℂ) +
        ((∑ a : Fin 4, v (j, a) * rotMat (phase θ (j : ℕ)) a i' : ℝ) : ℂ) * I =
      Complex.exp (-(phase θ (j : ℕ) : ℂ) * I) * z j) :
    Complex.normSq (((∑ p, v p * Wck mb θ p i : ℝ) : ℂ) +
        ((∑ p, v p * Wck mb θ p i' : ℝ) : ℂ) * I) =
      Complex.normSq (∑ j : Fin nInst, Complex.exp (-(phase θ (j : ℕ) : ℂ) * I) * z j) / mb := by
  have hs : (0 : ℝ) < Real.sqrt mb := Real.sqrt_pos.2 (Nat.cast_pos.2 hmb)
  have h : (((∑ p, v p * Wck mb θ p i : ℝ) : ℂ) +
        ((∑ p, v p * Wck mb θ p i' : ℝ) : ℂ) * I) =
      (∑ j : Fin nInst, Complex.exp (-(phase θ (j : ℕ) : ℂ) * I) * z j) / (Real.sqrt mb : ℂ) := by
    rw [sa_proj_eq mb hmb θ v i, sa_proj_eq mb hmb θ v i']
    have hsum : ((∑ j : Fin nInst, ∑ a : Fin 4,
          v (j, a) * rotMat (phase θ (j : ℕ)) a i : ℝ) : ℂ) +
        ((∑ j : Fin nInst, ∑ a : Fin 4,
          v (j, a) * rotMat (phase θ (j : ℕ)) a i' : ℝ) : ℂ) * I =
        ∑ j : Fin nInst, Complex.exp (-(phase θ (j : ℕ) : ℂ) * I) * z j := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hz j
    rw [Complex.ofReal_div, Complex.ofReal_div, div_mul_eq_mul_div, ← add_div, hsum]
  rw [h, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem sa_energy (mb : ℕ) (hmb : 0 < mb) {S : ℕ} (θ : Tmpl S) (v : Coord → ℝ) :
    ∑ i, (∑ p, v p * Wck mb θ p i) ^ 2 =
      (Complex.normSq (∑ j : Fin nInst,
          Complex.exp (-(phase θ (j : ℕ) : ℂ) * I) * saZ1 (fun a => v (j, a))) +
        Complex.normSq (∑ j : Fin nInst,
          Complex.exp (-(phase θ (j : ℕ) : ℂ) * I) * saZ2 (fun a => v (j, a)))) / mb := by
  have h1 := sa_energy_pair mb hmb θ v 0 1 _ fun j => sa_rot_cpx1 (phase θ (j : ℕ)) (fun a => v (j, a))
  have h2 := sa_energy_pair mb hmb θ v 2 3 _ fun j => sa_rot_cpx2 (phase θ (j : ℕ)) (fun a => v (j, a))
  rw [sa_sumsq_four, h1, h2, add_div]

end GwPaper.Sg
