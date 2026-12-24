-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# TcElem: separating-axis slabs and the 1-d rectangular window (package of sub-part Tc, group Ct)

Statements (restated as `tc_slab`, `tc_rect_window` in `TcMain`):
* `tc_slab_aux`: support bounds `|a·x| ≤ hP` on `P` and `|a·y| ≤ hC` on `C` give `|a·(x - y)| ≤ hP + hC` on `P - C`
  (`exact_cell`: every slab `|a·z| ≤ h_P(a) + h_C(a)` contains the Minkowski difference; `children.c` header);
* `tc_rect_window_aux`: rule offsets `a ∈ [-δ₀/2, δ₀/2)`, `b ∈ [-δ₁/2, δ₁/2)` differ by at most `(δ₀ + δ₁)/2`
  (R8 §5.2, `rect_window`).

Proof plans.
* `tc_slab_aux` (5-10 lines): `intro x hx y hy`; rewrite `∑ i, a i * (x i - y i) = ∑ i, a i * x i - ∑ i, a i * y i`
  (`simp only [mul_sub, Finset.sum_sub_distrib]`); then `abs_sub (∑ ..) (∑ ..)` (`|p - q| ≤ |p| + |q|`) and
  `add_le_add (hPa x hx) (hCa y hy)`.
* `tc_rect_window_aux` (3-6 lines): `obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb;
  rw [abs_le]; constructor <;> linarith`.
-/

namespace GwPaper.Ct

theorem tc_slab_aux (P C : Set (Fin 3 → ℝ)) (a : Fin 3 → ℝ) (hP hC : ℝ)
    (hPa : ∀ x ∈ P, |∑ i, a i * x i| ≤ hP) (hCa : ∀ y ∈ C, |∑ i, a i * y i| ≤ hC) :
    ∀ x ∈ P, ∀ y ∈ C, |∑ i, a i * (x i - y i)| ≤ hP + hC := by
  intro x hx y hy
  have h1 : ∑ i, a i * (x i - y i) = ∑ i, a i * x i - ∑ i, a i * y i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1]
  exact (abs_sub _ _).trans (add_le_add (hPa x hx) (hCa y hy))

theorem tc_rect_window_aux (δ0 δ1 a b : ℝ) (ha : a ∈ Set.Ico (-(δ0 / 2)) (δ0 / 2))
    (hb : b ∈ Set.Ico (-(δ1 / 2)) (δ1 / 2)) : |a - b| ≤ (δ0 + δ1) / 2 := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  rw [abs_le]
  constructor <;> linarith

end GwPaper.Ct
