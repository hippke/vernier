-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: equal cells of the uniform rectangle

Sub-part Tg (group Ct), package `TgRectCells`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Theorem S (16 x 16 equal cells of the uniform offset rectangle), N2 Theorem CS-FDMT ((a, b) uniform on the signed rectangle), N3 Lemma MTF-1.

## Statement
Under the uniform law on `[-d₁/2, d₁/2) × [-d₂/2, d₂/2)` each of the `n₁ n₂` equal sub-rectangles has mass `1/(n₁n₂)`.

## Proof plan
`GwReach.cellUnif` unfolds to `(vol S)⁻¹ • vol.restrict S`; the sub-rectangle `R ⊆ S` (`Set.prod_mono`,
`Set.Ico_subset_Ico`, the bounds from `i < n₁`: `Nat.cast_le`, `div_mul_cancel`), so `restrict_apply` gives `vol R`;
`Measure.volume_eq_prod`, `Measure.prod_prod`, `Real.volume_Ico`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_div_of_pos`;
algebra `(d₁/n₁)(d₂/n₂)/(d₁d₂) = 1/(n₁n₂)` in `ℝ≥0∞` via `ENNReal.toReal` injectivity (`ENNReal.ofReal_inv_of_pos`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

private lemma tg_rect_vol (a b c d : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Ico a b ×ˢ Ico c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]

theorem tg_rect_cells (d1 d2 : ℝ) (h1 : 0 < d1) (h2 : 0 < d2) (n1 n2 : ℕ) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (i : Fin n1) (j : Fin n2) :
    GwReach.cellUnif (volume : Measure (ℝ × ℝ)) (Ico (-(d1 / 2)) (d1 / 2) ×ˢ Ico (-(d2 / 2)) (d2 / 2))
      (Ico (-(d1 / 2) + (i : ℕ) * (d1 / n1)) (-(d1 / 2) + ((i : ℕ) + 1) * (d1 / n1)) ×ˢ
        Ico (-(d2 / 2) + (j : ℕ) * (d2 / n2)) (-(d2 / 2) + ((j : ℕ) + 1) * (d2 / n2))) =
      1 / ((n1 : ℝ≥0∞) * n2) := by
  have hn1' : (0 : ℝ) < n1 := by exact_mod_cast hn1
  have hn2' : (0 : ℝ) < n2 := by exact_mod_cast hn2
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n1 := by exact_mod_cast i.2
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n2 := by exact_mod_cast j.2
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 : (n1 : ℝ) * (d1 / n1) = d1 := by field_simp
  have e2 : (n2 : ℝ) * (d2 / n2) = d2 := by field_simp
  have p1 : 0 < d1 / n1 := div_pos h1 hn1'
  have p2 : 0 < d2 / n2 := div_pos h2 hn2'
  have sub : Ico (-(d1 / 2) + (i : ℕ) * (d1 / n1)) (-(d1 / 2) + ((i : ℕ) + 1) * (d1 / n1)) ×ˢ
        Ico (-(d2 / 2) + (j : ℕ) * (d2 / n2)) (-(d2 / 2) + ((j : ℕ) + 1) * (d2 / n2)) ⊆
      Ico (-(d1 / 2)) (d1 / 2) ×ˢ Ico (-(d2 / 2)) (d2 / 2) := by
    apply Set.prod_mono
    · apply Set.Ico_subset_Ico
      · nlinarith [mul_nonneg hi0 p1.le]
      · nlinarith [mul_le_mul_of_nonneg_right hi p1.le]
    · apply Set.Ico_subset_Ico
      · nlinarith [mul_nonneg hj0 p2.le]
      · nlinarith [mul_le_mul_of_nonneg_right hj p2.le]
  have hS : (volume : Measure (ℝ × ℝ)) (Ico (-(d1 / 2)) (d1 / 2) ×ˢ Ico (-(d2 / 2)) (d2 / 2)) =
      ENNReal.ofReal d1 * ENNReal.ofReal d2 := by
    rw [tg_rect_vol]; congr 2 <;> ring
  have hR : (volume : Measure (ℝ × ℝ)) (Ico (-(d1 / 2) + (i : ℕ) * (d1 / n1)) (-(d1 / 2) + ((i : ℕ) + 1) * (d1 / n1)) ×ˢ
        Ico (-(d2 / 2) + (j : ℕ) * (d2 / n2)) (-(d2 / 2) + ((j : ℕ) + 1) * (d2 / n2))) =
      ENNReal.ofReal d1 / n1 * (ENNReal.ofReal d2 / n2) := by
    rw [tg_rect_vol]
    have a1 : -(d1 / 2) + ((i : ℕ) + 1) * (d1 / n1) - (-(d1 / 2) + (i : ℕ) * (d1 / n1)) = d1 / n1 := by ring
    have a2 : -(d2 / 2) + ((j : ℕ) + 1) * (d2 / n2) - (-(d2 / 2) + (j : ℕ) * (d2 / n2)) = d2 / n2 := by ring
    rw [a1, a2, ENNReal.ofReal_div_of_pos hn1', ENNReal.ofReal_div_of_pos hn2']
    simp
  have hmeas : MeasurableSet (Ico (-(d1 / 2) + (i : ℕ) * (d1 / n1)) (-(d1 / 2) + ((i : ℕ) + 1) * (d1 / n1)) ×ˢ
        Ico (-(d2 / 2) + (j : ℕ) * (d2 / n2)) (-(d2 / 2) + ((j : ℕ) + 1) * (d2 / n2))) :=
    measurableSet_Ico.prod measurableSet_Ico
  unfold GwReach.cellUnif
  rw [smul_apply, Measure.restrict_apply hmeas, Set.inter_eq_left.mpr sub, hS, hR, smul_eq_mul]
  have a0 : ENNReal.ofReal d1 ≠ 0 := by simpa using h1
  have b0 : ENNReal.ofReal d2 ≠ 0 := by simpa using h2
  have m0 : (n1 : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn1.ne'
  have k0 : (n2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn2.ne'
  rw [ENNReal.mul_inv (Or.inl a0) (Or.inl ENNReal.ofReal_ne_top), one_div,
    ENNReal.mul_inv (Or.inl m0) (Or.inl (ENNReal.natCast_ne_top _))]
  simp only [div_eq_mul_inv]
  have c1 : ENNReal.ofReal d1 * (ENNReal.ofReal d1)⁻¹ = 1 := ENNReal.mul_inv_cancel a0 ENNReal.ofReal_ne_top
  have c2 : ENNReal.ofReal d2 * (ENNReal.ofReal d2)⁻¹ = 1 := ENNReal.mul_inv_cancel b0 ENNReal.ofReal_ne_top
  calc (ENNReal.ofReal d1)⁻¹ * (ENNReal.ofReal d2)⁻¹ * (ENNReal.ofReal d1 * (n1 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal d2 * (n2 : ℝ≥0∞)⁻¹))
      = ((ENNReal.ofReal d1 * (ENNReal.ofReal d1)⁻¹) * (ENNReal.ofReal d2 * (ENNReal.ofReal d2)⁻¹)) * ((n1 : ℝ≥0∞)⁻¹ * (n2 : ℝ≥0∞)⁻¹) := by ring
    _ = _ := by rw [c1, c2]; simp

end GwPaper.Ct
