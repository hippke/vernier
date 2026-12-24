-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvGaussTail
import GwPaper.NvRiemann

/-!
# Nv: certified brackets of `Φ` and of the normal tail, ready for the evaluator

With `φ = gaussianPDFReal 0 1` (evaluate it with `gaussPdfE`, `eval_gaussPdfE`):
* `0 ≤ z`: `1/2 + h Σ_{k<M} φ((k+1)h) ≤ Φ z ≤ 1/2 + h Σ_{k<M} φ(kh)`, `h = z/M`;
* `0 < z`, `0 ≤ W`: `h Σ_{k<M} φ(z+(k+1)h) ≤ 1 - Φ z ≤ h Σ_{k<M} φ(z+kh) + φ(z+W)/(z+W)`, `h = W/M`.

Proof plan.
* `Phi_ge_riemann`, `Phi_le_riemann`: `Phi_sub (le of 0 ≤ z)` with `Phi_zero`; `φ` antitone on `Icc 0 z`
  (`gaussPdf_antitoneOn.mono`, `Icc_subset_Ici_self`); `right_sum_le_integral_of_antitoneOn` /
  `integral_le_left_sum_of_antitoneOn` with `a = 0`, `b = z` (`sub_zero`, `zero_add`).
* `tail_ge_riemann`: `1 - Φ z = (Φ(z+W) - Φ z) + (1 - Φ(z+W)) ≥ ∫_z^{z+W} φ` (`Phi_sub`, `one_sub_Phi` and
  `setIntegral_nonneg` for the second term), then `right_sum_le_integral_of_antitoneOn` (`a = z`, `b = z+W`).
* `tail_le_riemann`: the same split; `∫_z^{z+W} φ ≤` left sum, and `1 - Φ(z+W) ≤ φ(z+W)/(z+W)`
  (`one_sub_Phi_le_mills`, `z + W > 0`).
-/

open MeasureTheory Set Finset ProbabilityTheory

namespace GwPaper.Nv

theorem Phi_ge_riemann {z : ℝ} (hz : 0 ≤ z) {M : ℕ} (hM : 0 < M) :
    1 / 2 + z / M * ∑ k ∈ range M, gaussianPDFReal 0 1 ((k + 1) * (z / M)) ≤ Phi z := by
  have hI := right_sum_le_integral_of_antitoneOn (f := gaussianPDFReal 0 1) (a := 0) (b := z) hz hM
    (gaussPdf_antitoneOn.mono Icc_subset_Ici_self)
  simp only [sub_zero, zero_add] at hI
  have hS := Phi_sub hz
  rw [Phi_zero] at hS
  linarith

theorem Phi_le_riemann {z : ℝ} (hz : 0 ≤ z) {M : ℕ} (hM : 0 < M) :
    Phi z ≤ 1 / 2 + z / M * ∑ k ∈ range M, gaussianPDFReal 0 1 (k * (z / M)) := by
  have hI := integral_le_left_sum_of_antitoneOn (f := gaussianPDFReal 0 1) (a := 0) (b := z) hz hM
    (gaussPdf_antitoneOn.mono Icc_subset_Ici_self)
  simp only [sub_zero, zero_add] at hI
  have hS := Phi_sub hz
  rw [Phi_zero] at hS
  linarith

theorem tail_ge_riemann {z W : ℝ} (hz : 0 < z) (hW : 0 ≤ W) {M : ℕ} (hM : 0 < M) :
    W / M * ∑ k ∈ range M, gaussianPDFReal 0 1 (z + (k + 1) * (W / M)) ≤ 1 - Phi z := by
  have hsub : Icc z (z + W) ⊆ Ici (0 : ℝ) := fun x hx => le_trans hz.le hx.1
  have hI := right_sum_le_integral_of_antitoneOn (f := gaussianPDFReal 0 1) (a := z) (b := z + W)
    (by linarith) hM (gaussPdf_antitoneOn.mono hsub)
  have e : z + W - z = W := by ring
  simp only [e] at hI
  have hS := Phi_sub (show z ≤ z + W by linarith)
  have h1 : Phi (z + W) ≤ 1 := by unfold Phi; exact cdf_le_one (gaussianReal 0 1) _
  linarith

theorem tail_le_riemann {z W : ℝ} (hz : 0 < z) (hW : 0 ≤ W) {M : ℕ} (hM : 0 < M) :
    1 - Phi z ≤ W / M * ∑ k ∈ range M, gaussianPDFReal 0 1 (z + k * (W / M)) +
      gaussianPDFReal 0 1 (z + W) / (z + W) := by
  have hsub : Icc z (z + W) ⊆ Ici (0 : ℝ) := fun x hx => le_trans hz.le hx.1
  have hI := integral_le_left_sum_of_antitoneOn (f := gaussianPDFReal 0 1) (a := z) (b := z + W)
    (by linarith) hM (gaussPdf_antitoneOn.mono hsub)
  have e : z + W - z = W := by ring
  simp only [e] at hI
  have hS := Phi_sub (show z ≤ z + W by linarith)
  have hm := one_sub_Phi_le_mills (show 0 < z + W by linarith)
  linarith

end GwPaper.Nv
