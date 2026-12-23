-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaMinkowski

/-!
# Part Ya, package YaPieces: Minkowski + Cauchy-Schwarz over pieces (= `ya_sum_pieces`)

Statement: for `1 ≤ q`, if `∫⁻ |G_c|^q ≤ K e_c^{q/2}` for `c ∈ s` and `∑_{c ∈ s} e_c ≤ E`, then
`∫⁻ |∑_c G_c|^q ≤ K (#s)^{q/2} E^{q/2}` (all in `ℝ≥0∞`; `K`, `e_c`, `E` may be `0` or `⊤`).
Source: `EXTENSION.md` sect. B2/C (sum over dyadic classes).

Proof plans.
* `yaPieces_sqrt_sum` (about 12 lines): `ENNReal.rpow_sum_le_const_mul_sum_rpow (s := s) (f := fun c => e c ^ (1/2:ℝ))
  (p := 2) one_le_two` gives `(∑ e^{1/2})^(2:ℝ) ≤ #s^(2-1) * ∑ (e^{1/2})^(2:ℝ)`; simplify `(e^{1/2})^(2:ℝ) = e`
  (`← ENNReal.rpow_mul`, `norm_num`, `ENNReal.rpow_one`) and `#s^(1:ℝ) = #s`; then take `^(1/2)` of both sides
  (`ENNReal.rpow_le_rpow _ (by norm_num)`) and `((∑ ..)^(2:ℝ))^(1/2:ℝ) = ∑ ..` (`← ENNReal.rpow_mul`, `norm_num`).
* `yaPieces_piece_root` (8 lines): `ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1/q)`, then
  `ENNReal.mul_rpow_of_nonneg _ _ (by positivity)` and `(e^{q/2})^{1/q} = e^{1/2}` (`← ENNReal.rpow_mul`, `field_simp`).
* `yaPieces_sum_pieces` (about 30 lines): with `q > 0` from `hq`:
  `(∫⁻ |∑ G_c|^q)^{1/q} ≤ ∑_c (∫⁻|G_c|^q)^{1/q}` (`yaMink_sum_le`) `≤ ∑_c K^{1/q} e_c^{1/2}` (`Finset.sum_le_sum`,
  `yaPieces_piece_root`) `= K^{1/q} ∑_c e_c^{1/2}` (`Finset.mul_sum`) `≤ K^{1/q} (#s · ∑ e_c)^{1/2}` (`yaPieces_sqrt_sum`)
  `≤ K^{1/q} (#s · E)^{1/2}` (`gcongr` with `hE`). Raise to the power `q` (`ENNReal.rpow_le_rpow _ hq0.le`);
  the left side is `((∫⁻ ..)^{1/q})^q = ∫⁻ ..` (`← ENNReal.rpow_mul`, `one_div_mul_cancel`, `ENNReal.rpow_one`),
  the right side `K * (#s)^{q/2} * E^{q/2}` (`ENNReal.mul_rpow_of_nonneg` twice, `← ENNReal.rpow_mul`, `field_simp`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Cauchy-Schwarz for a finite sum of square roots. -/
theorem yaPieces_sqrt_sum {ι : Type*} (s : Finset ι) (e : ι → ℝ≥0∞) :
    ∑ c ∈ s, e c ^ (1 / 2 : ℝ) ≤ ((s.card : ℝ≥0∞) * ∑ c ∈ s, e c) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := s) (f := fun c => e c ^ (1 / 2 : ℝ))
    (p := 2) one_le_two
  have hsq : ∀ c, (e c ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = e c := by
    intro c
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [hsq, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
  calc ∑ c ∈ s, e c ^ (1 / 2 : ℝ)
      = ((∑ c ∈ s, e c ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]
        norm_num
    _ ≤ ((s.card : ℝ≥0∞) * ∑ c ∈ s, e c) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)

/-- Taking the `q`-th root of a piece bound. -/
theorem yaPieces_piece_root (q : ℝ) (hq : 0 < q) (K x e : ℝ≥0∞) (h : x ≤ K * e ^ (q / 2)) :
    x ^ (1 / q) ≤ K ^ (1 / q) * e ^ (1 / 2 : ℝ) := by
  have hq0 : 0 < q := hq
  calc x ^ (1 / q) ≤ (K * e ^ (q / 2)) ^ (1 / q) := ENNReal.rpow_le_rpow h (by positivity)
    _ = K ^ (1 / q) * (e ^ (q / 2)) ^ (1 / q) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = K ^ (1 / q) * e ^ (1 / 2 : ℝ) := by
        congr 1
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp

/-- Minkowski and Cauchy-Schwarz over a finite decomposition into pieces (= `ya_sum_pieces`). -/
theorem yaPieces_sum_pieces {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) {ι : Type*} (s : Finset ι)
    (G : ι → Z → ℂ) (hG : ∀ c, AEMeasurable (G c) ρ) (q : ℝ) (hq : 1 ≤ q) (K : ℝ≥0∞) (e : ι → ℝ≥0∞)
    (hpiece : ∀ c ∈ s, ∫⁻ z, ‖G c z‖ₑ ^ q ∂ρ ≤ K * e c ^ (q / 2)) (E : ℝ≥0∞)
    (hE : ∑ c ∈ s, e c ≤ E) :
    ∫⁻ z, ‖∑ c ∈ s, G c z‖ₑ ^ q ∂ρ ≤ K * (s.card : ℝ≥0∞) ^ (q / 2) * E ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  have hM := yaMink_sum_le ρ s G hG q hq
  have hpc : ∀ c ∈ s, (∫⁻ z, ‖G c z‖ₑ ^ q ∂ρ) ^ (1 / q) ≤ K ^ (1 / q) * e c ^ (1 / 2 : ℝ) :=
    fun c hc => yaPieces_piece_root q hq0 K _ (e c) (hpiece c hc)
  have hsum1 := Finset.sum_le_sum hpc
  rw [← Finset.mul_sum] at hsum1
  have hsq := yaPieces_sqrt_sum s e
  have hsq2 : ((s.card : ℝ≥0∞) * ∑ c ∈ s, e c) ^ (1 / 2 : ℝ) ≤ ((s.card : ℝ≥0∞) * E) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (by gcongr) (by norm_num)
  have hX : (∫⁻ z, ‖∑ c ∈ s, G c z‖ₑ ^ q ∂ρ) ^ (1 / q) ≤ K ^ (1 / q) * ((s.card : ℝ≥0∞) * E) ^ (1 / 2 : ℝ) :=
    calc _ ≤ _ := hM
      _ ≤ _ := hsum1
      _ ≤ _ := by gcongr; exact hsq.trans hsq2
  have hY := ENNReal.rpow_le_rpow hX hq0.le
  have hL : ((∫⁻ z, ‖∑ c ∈ s, G c z‖ₑ ^ q ∂ρ) ^ (1 / q)) ^ q = ∫⁻ z, ‖∑ c ∈ s, G c z‖ₑ ^ q ∂ρ := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hR : (K ^ (1 / q) * ((s.card : ℝ≥0∞) * E) ^ (1 / 2 : ℝ)) ^ q
      = K * (s.card : ℝ≥0∞) ^ (q / 2) * E ^ (q / 2) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, show (1 / 2 : ℝ) * q = q / 2 by ring,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    ring
  rw [hL, hR] at hY
  exact hY

end GwExponent.Algebra
