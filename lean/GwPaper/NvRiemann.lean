-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvDefs

/-!
# Nv: certified Riemann sums for monotone integrands

For `f` antitone (monotone) on `[a, b]`, `M ≥ 1` cells of width `h = (b - a)/M`:
right sum `≤ ∫_a^b f ≤` left sum (antitone), left sum `≤ ∫ ≤` right sum (monotone).

Proof plan.
* Antitone, upper bound: substitute `x = a + h·y` (`intervalIntegral.integral_comp_mul_left`,
  `intervalIntegral.integral_comp_add_left`, or `intervalIntegral.smul_integral_comp_add_mul`):
  `∫_a^b f = h · ∫_0^M g` with `g y = f (a + h y)`, antitone on `[0, M]` (`AntitoneOn.comp_monotoneOn`-style,
  directly from `hf`, `h ≥ 0`). Mathlib `AntitoneOn.integral_le_sum` (unit steps, `x₀ = 0`, `a = M`):
  `∫_0^M g ≤ Σ_{i<M} g i`; multiply by `h ≥ 0`. `hM` ensures `h` is defined as a real division by `M ≠ 0`
  (`b = a + M·h`, `field_simp`).
* Antitone, lower bound: `AntitoneOn.sum_le_integral`: `Σ_{i<M} g (i+1) ≤ ∫_0^M g` (index form
  `0 + (i + 1)`; `push_cast`).
* Monotone: apply the antitone versions to `-f` (`neg_neg`, `intervalIntegral.integral_neg`,
  `Finset.sum_neg_distrib`, `mul_neg`) or use `MonotoneOn.sum_le_integral`, `MonotoneOn.integral_le_sum`.
* Case `a = b` needs no special treatment (`h = 0`).
-/

open MeasureTheory Set Finset

namespace GwPaper.Nv

private lemma nvr_key (f : ℝ → ℝ) {a b : ℝ} {M : ℕ} (hM : 0 < M) :
    ∫ x in a..b, f x = (b - a) / M * ∫ y in (0:ℝ)..(M:ℝ), f ((b - a) / M * y + a) := by
  have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have := intervalIntegral.smul_integral_comp_mul_add (f := f) (a := (0:ℝ)) (b := (M:ℝ))
    ((b - a) / M) a
  rw [smul_eq_mul] at this
  rw [this]
  congr 1
  · simp
  · field_simp; ring

private lemma nvr_mem {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) (0 + (M:ℝ))) : (b - a) / M * y + a ∈ Icc a b := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hy1 : 0 ≤ y := hy.1
  have hy2 : y ≤ M := by simpa using hy.2
  have h0 : 0 ≤ (b - a) / M := div_nonneg (by linarith) hM'.le
  constructor
  · nlinarith
  · have : (b - a) / M * y ≤ (b - a) / M * M := mul_le_mul_of_nonneg_left hy2 h0
    have h2 : (b - a) / M * M = b - a := by field_simp
    linarith

private lemma nvr_mono {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    ∀ {y1 y2 : ℝ}, y1 ∈ Icc (0:ℝ) (0 + (M:ℝ)) → y2 ∈ Icc (0:ℝ) (0 + (M:ℝ)) → y1 ≤ y2 →
      (b - a) / M * y1 + a ≤ (b - a) / M * y2 + a := by
  intro y1 y2 _ _ h
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ (b - a) / M := div_nonneg (by linarith) hM'.le
  nlinarith

theorem integral_le_left_sum_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    (hf : AntitoneOn f (Icc a b)) :
    ∫ x in a..b, f x ≤ (b - a) / M * ∑ k ∈ range M, f (a + k * ((b - a) / M)) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ (b - a) / M := div_nonneg (by linarith) hM'.le
  have hg : AntitoneOn (fun y : ℝ => f ((b - a) / M * y + a)) (Icc (0:ℝ) (0 + (M:ℝ))) :=
    fun y1 hy1 y2 hy2 h => hf (nvr_mem hab hM hy1) (nvr_mem hab hM hy2) (nvr_mono hab hM hy1 hy2 h)
  have := AntitoneOn.integral_le_sum hg
  rw [zero_add] at this
  rw [nvr_key f hM]
  refine mul_le_mul_of_nonneg_left (this.trans (le_of_eq ?_)) h0
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1; ring

theorem right_sum_le_integral_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    (hf : AntitoneOn f (Icc a b)) :
    (b - a) / M * ∑ k ∈ range M, f (a + (k + 1) * ((b - a) / M)) ≤ ∫ x in a..b, f x := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ (b - a) / M := div_nonneg (by linarith) hM'.le
  have hg : AntitoneOn (fun y : ℝ => f ((b - a) / M * y + a)) (Icc (0:ℝ) (0 + (M:ℝ))) :=
    fun y1 hy1 y2 hy2 h => hf (nvr_mem hab hM hy1) (nvr_mem hab hM hy2) (nvr_mono hab hM hy1 hy2 h)
  have := AntitoneOn.sum_le_integral hg
  rw [zero_add] at this
  rw [nvr_key f hM]
  refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans this) h0
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  congr 1; ring

theorem left_sum_le_integral_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    (hf : MonotoneOn f (Icc a b)) :
    (b - a) / M * ∑ k ∈ range M, f (a + k * ((b - a) / M)) ≤ ∫ x in a..b, f x := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ (b - a) / M := div_nonneg (by linarith) hM'.le
  have hg : MonotoneOn (fun y : ℝ => f ((b - a) / M * y + a)) (Icc (0:ℝ) (0 + (M:ℝ))) :=
    fun y1 hy1 y2 hy2 h => hf (nvr_mem hab hM hy1) (nvr_mem hab hM hy2) (nvr_mono hab hM hy1 hy2 h)
  have := MonotoneOn.sum_le_integral hg
  rw [zero_add] at this
  rw [nvr_key f hM]
  refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans this) h0
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1; ring

theorem integral_le_right_sum_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    (hf : MonotoneOn f (Icc a b)) :
    ∫ x in a..b, f x ≤ (b - a) / M * ∑ k ∈ range M, f (a + (k + 1) * ((b - a) / M)) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ (b - a) / M := div_nonneg (by linarith) hM'.le
  have hg : MonotoneOn (fun y : ℝ => f ((b - a) / M * y + a)) (Icc (0:ℝ) (0 + (M:ℝ))) :=
    fun y1 hy1 y2 hy2 h => hf (nvr_mem hab hM hy1) (nvr_mem hab hM hy2) (nvr_mono hab hM hy1 hy2 h)
  have := MonotoneOn.integral_le_sum hg
  rw [zero_add] at this
  rw [nvr_key f hM]
  refine mul_le_mul_of_nonneg_left (this.trans (le_of_eq ?_)) h0
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  congr 1; ring

end GwPaper.Nv
