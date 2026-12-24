-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmAvgPoly

/-!
# PmGenScale: scaling of the coherent metric with the span, any number `s` of frequency derivatives

Source: paper Sect. 3.1 ("an interval of length ℓ resolves these three local coefficients to widths of order 1/ℓ, 1/ℓ², 1/ℓ³
... each doubling of ℓ multiplies distinguishable templates by 2^(1+2+3) = 64"), Sect. 2.2 (`q = 6`), Sect. 6.2
(`q = (s+1)(s+2)/2`). With 0-based indices, `G_ij(L) = L^(i+j+2) G_ij(1)` (paper's 1-based: `ℓ^(i+j)`), so
`G(L) = D G(1) D`, `D = diag(L^(i+1))`, `det G(L) = L^((s+1)(s+2)) det G(1)` and `√det G(2L) = 2^((s+1)(s+2)/2) √det G(L)`.

Proof plan:
* `Gcoh_entry_scale`: `unfold Gcoh metricOn covOn avg`; substitute `t = L u` in all three integrals
  (`intervalIntegral.integral_comp_mul_left` or `intervalIntegral.smul_integral_comp_mul_left`: `∫_0^L h t = L ∫_0^1 h (L u)`);
  `phaseGrad s 0 i (L u) = L^(i+1) phaseGrad s 0 i u` (`PmPhase.phaseGrad_eq`, `mul_pow`, `ring`); pull out constants
  (`intervalIntegral.integral_const_mul`); `field_simp; ring` (`pow_add`).
* `Gcoh_scale`: `ext i j; simp [Matrix.mul_apply, Matrix.diagonal, Gcoh_entry_scale]` (`Finset.sum_ite_eq`), `ring`.
* `det_Gcoh_scale`: `rw [Gcoh_scale, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]`;
  `∏ i : Fin (s+1), L^(i+1) = L^(Σ (i+1))` (`Finset.prod_pow_eq_pow_sum`), `Σ_{i : Fin (s+1)} (i+1) = (s+1)(s+2)/2`
  (`Fin.sum_univ_eq_sum_range`, `Finset.sum_range_id_mul_two`, `Gauss sum`), so the product squared is `L^((s+1)(s+2))`
  (`← pow_add`, Nat arithmetic: `2 * ((s+1)(s+2)/2) = (s+1)(s+2)` via `Nat.even_mul_succ_self` / `Nat.two_mul_div_two_of_even`).
* `sqrt_det_Gcoh_double`: `det G(2L) = 2^((s+1)(s+2)) det G(L)` from `det_Gcoh_scale` twice (`mul_pow`);
  `2^((s+1)(s+2)) = (2^((s+1)(s+2)/2))^2`; `Real.sqrt_mul'`/`Real.sqrt_mul` (first factor nonneg) and `Real.sqrt_sq`.
* `q_two`: `norm_num`.

Helper lemmas: `private` or prefix `pmScale_`.
-/

open Real MeasureTheory Matrix

noncomputable section

namespace GwPaper.Pm

private theorem pmScale_avg (L : ℝ) (hL : 0 < L) (h : ℝ → ℝ) :
    avg 0 L h = avg 0 1 (fun u => h (L * u)) := by
  unfold avg
  rw [intervalIntegral.integral_comp_mul_left h hL.ne']
  simp only [mul_zero, mul_one, sub_zero, smul_eq_mul]
  field_simp

private theorem pmScale_grad (s : ℕ) (L : ℝ) (i : Fin (s + 1)) (u : ℝ) :
    phaseGrad s 0 i (L * u) = L ^ (i.val + 1) * phaseGrad s 0 i u := by
  rw [phaseGrad_eq, phaseGrad_eq]
  simp only [sub_zero, mul_pow]
  ring

theorem Gcoh_entry_scale (s : ℕ) (L : ℝ) (hL : 0 < L) (i j : Fin (s + 1)) :
    Gcoh s L i j = L ^ (i.val + j.val + 2) * Gcoh s 1 i j := by
  unfold Gcoh metricOn covOn
  rw [pmScale_avg L hL, pmScale_avg L hL (phaseGrad s 0 i), pmScale_avg L hL (phaseGrad s 0 j)]
  have h1 : (fun u => phaseGrad s 0 i (L * u) * phaseGrad s 0 j (L * u)) =
      fun u => L ^ (i.val + j.val + 2) * (phaseGrad s 0 i u * phaseGrad s 0 j u) := by
    funext u
    rw [pmScale_grad, pmScale_grad]
    ring
  have h2 : (fun u => phaseGrad s 0 i (L * u)) = fun u => L ^ (i.val + 1) * phaseGrad s 0 i u :=
    funext (pmScale_grad s L i)
  have h3 : (fun u => phaseGrad s 0 j (L * u)) = fun u => L ^ (j.val + 1) * phaseGrad s 0 j u :=
    funext (pmScale_grad s L j)
  simp only [h1, h2, h3, avg_const_mul]
  ring

theorem Gcoh_scale (s : ℕ) (L : ℝ) (hL : 0 < L) :
    Gcoh s L = Matrix.diagonal (fun i : Fin (s + 1) => L ^ (i.val + 1)) * Gcoh s 1 *
      Matrix.diagonal (fun i : Fin (s + 1) => L ^ (i.val + 1)) := by
  ext i j
  rw [Gcoh_entry_scale s L hL]
  simp [Matrix.mul_apply, Matrix.diagonal]
  ring

private theorem pmScale_sum (s : ℕ) : ∑ i : Fin (s + 1), (i.val + 1) = (s + 1) * (s + 2) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (s + 1)]
  rw [Finset.sum_add_distrib, Finset.sum_range_id]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have : (s + 1) * (s + 1 - 1) / 2 + (s + 1) = (s + 1) * (s + 2) / 2 := by
    have h2 : (s + 1) * (s + 2) = (s + 1) * s + 2 * (s + 1) := by ring
    have h3 : (s + 1) * (s + 1 - 1) = (s + 1) * s := by simp
    rw [h3, h2]
    have : 2 ∣ (s + 1) * s := by
      have := Nat.even_mul_succ_self s
      rw [mul_comm]; exact even_iff_two_dvd.mp this
    omega
  exact this

theorem det_Gcoh_scale (s : ℕ) (L : ℝ) (hL : 0 < L) :
    (Gcoh s L).det = L ^ ((s + 1) * (s + 2)) * (Gcoh s 1).det := by
  rw [Gcoh_scale s L hL, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum, pmScale_sum]
  have e2 : (s + 1) * (s + 2) = 2 * ((s + 1) * (s + 2) / 2) := by
    have := Nat.even_mul_succ_self (s + 1)
    obtain ⟨k, hk⟩ := this
    have e : (s + 1) * (s + 2) = k + k := hk
    omega
  have hL2 : L ^ ((s + 1) * (s + 2)) = (L ^ ((s + 1) * (s + 2) / 2)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  rw [hL2]
  ring

theorem sqrt_det_Gcoh_double (s : ℕ) (L : ℝ) (hL : 0 < L) :
    √((Gcoh s (2 * L)).det) = 2 ^ ((s + 1) * (s + 2) / 2) * √((Gcoh s L).det) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [det_Gcoh_scale s (2 * L) (by positivity), det_Gcoh_scale s L hL]
  have hsq : (2 * L) ^ ((s + 1) * (s + 2)) = (2 ^ ((s + 1) * (s + 2) / 2)) ^ 2 * L ^ ((s + 1) * (s + 2)) := by
    rw [mul_pow, ← pow_mul]
    congr 2
    have := Nat.even_mul_succ_self (s + 1)
    obtain ⟨k, hk⟩ := this
    have e : (s + 1) * (s + 2) = k + k := hk
    omega
  rw [hsq, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem q_two : (2 + 1) * (2 + 2) / 2 = 6 ∧ (2 : ℝ) ^ ((2 + 1) * (2 + 2) / 2) = 2 ^ (1 + 2 + 3) ∧
    (2 : ℝ) ^ (1 + 2 + 3) = 64 := by
  norm_num

end GwPaper.Pm
