-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaEnergy
import GwPaper.SaPhase
import GwPaper.SaBessel
import GwPaper.SaWeights

/-!
# SaFrameSlice: Bessel bound for one spin-down slice

Statements:
* `sa_dft_form`: for a template `(xy, k)`, `∑_j e^{-iΦ(j)} z_j = saDft nInst (e · z) k` with the
  unimodular slice factor `e_j = e^{-i saPhC S xy j}`.
* `sa_sumsq_coord`: `∑_p v_p² = ∑_j (|z¹_j|² + |z²_j|²)`.
* `sa_frame_slice`: `∑_{k ≥ k₀} ∑_i (∑_p v_p Wck((xy,k))_{p i})² ≤ (nInst / mb) ∑_p v_p²` for every
  slice `xy` and every `k₀` (the slice's frequency range is a set of DFT indices; Bessel).
Source: SaMain `frame_box` docstring; the design notes of part Sg sect. 3 item 4.

## Proof plan
* `sa_dft_form`: `unfold saDft`; `Finset.sum_congr rfl`; `sa_cexp_phase ((xy, k)) j` (here `θ.2 = k`,
  `θ.1 = xy` by `rfl`); `mul_assoc`.
* `sa_sumsq_coord`: `Fintype.sum_prod_type`, then for each `j`: `Fin.sum_univ_four`,
  `saZ1`, `saZ2`, `Complex.normSq_add_mul_I`, `ring` (`Finset.sum_congr rfl`, `Finset.sum_add_distrib`).
* `sa_frame_slice`:
  1. `simp_rw [sa_energy mb hmb]`, `sa_dft_form`; `← Finset.sum_div`, `Finset.sum_add_distrib`.
  2. `sa_bessel nInst sa_nInst_pos k₀ e z¹` and the same for `z²`, `e j = exp(-(saPhC S xy j) I)`,
     `he = fun j => sa_norm_cexp _`.
  3. Add: `≤ nInst (∑_j |z¹_j|² + |z²_j|²) = nInst ∑_p v_p²` (`sa_sumsq_coord`, `mul_add`,
     `Finset.sum_add_distrib`); divide by `mb > 0` (`div_le_div_of_nonneg_right`, `mul_div_right_comm`).
-/

noncomputable section

open Complex Finset

namespace GwPaper.Sg

theorem sa_dft_form {S : ℕ} (xy : Fin S × Fin S) (k : Fin nInst) (z : Fin nInst → ℂ) :
    ∑ j : Fin nInst, Complex.exp (-(phase ((xy, k) : Tmpl S) (j : ℕ) : ℂ) * I) * z j =
      saDft nInst (fun j => Complex.exp (-(saPhC S xy (j : ℕ) : ℂ) * I) * z j) (k : ℕ) := by
  unfold saDft
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sa_cexp_phase ((xy, k) : Tmpl S) (j : ℕ), mul_assoc]


theorem sa_sumsq_coord (v : Coord → ℝ) :
    ∑ p, v p ^ 2 = ∑ j : Fin nInst,
      (Complex.normSq (saZ1 (fun a => v (j, a))) + Complex.normSq (saZ2 (fun a => v (j, a)))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fin.sum_univ_four]
  simp only [saZ1, saZ2, Complex.normSq_add_mul_I]
  ring


theorem sa_frame_slice (mb : ℕ) (hmb : 0 < mb) {S : ℕ} (xy : Fin S × Fin S) (k0 : ℕ)
    (v : Coord → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin nInst => k0 ≤ (k : ℕ)),
        ∑ i, (∑ p, v p * Wck mb ((xy, k) : Tmpl S) p i) ^ 2 ≤
      (nInst : ℝ) / mb * ∑ p, v p ^ 2 := by
  have hN : (0 : ℝ) < nInst := by exact_mod_cast sa_nInst_pos
  have hmbR : (0 : ℝ) < mb := by exact_mod_cast hmb
  have step : ∀ k : Fin nInst,
      ∑ i, (∑ p, v p * Wck mb ((xy, k) : Tmpl S) p i) ^ 2 =
        (Complex.normSq (saDft nInst (fun j => Complex.exp (-(saPhC S xy (j : ℕ) : ℂ) * I) *
            saZ1 (fun a => v (j, a))) (k : ℕ)) +
          Complex.normSq (saDft nInst (fun j => Complex.exp (-(saPhC S xy (j : ℕ) : ℂ) * I) *
            saZ2 (fun a => v (j, a))) (k : ℕ))) / mb := by
    intro k
    rw [sa_energy mb hmb, sa_dft_form xy k, sa_dft_form xy k]
  simp_rw [step]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h1 := sa_bessel nInst sa_nInst_pos k0
    (fun j => Complex.exp (-(saPhC S xy (j : ℕ) : ℂ) * I)) (fun j => saZ1 (fun a => v (j, a)))
    (fun j => sa_norm_cexp _)
  have h2 := sa_bessel nInst sa_nInst_pos k0
    (fun j => Complex.exp (-(saPhC S xy (j : ℕ) : ℂ) * I)) (fun j => saZ2 (fun a => v (j, a)))
    (fun j => sa_norm_cexp _)
  have h3 := sa_sumsq_coord v
  rw [Finset.sum_add_distrib] at h3
  rw [div_le_iff₀ hmbR]
  calc _ ≤ (nInst : ℝ) * ∑ j, Complex.normSq (saZ1 (fun a => v (j, a))) +
        (nInst : ℝ) * ∑ j, Complex.normSq (saZ2 (fun a => v (j, a))) := add_le_add h1 h2
    _ = (nInst : ℝ) * ∑ p, v p ^ 2 := by rw [h3, mul_add]
    _ = _ := by field_simp


end GwPaper.Sg
