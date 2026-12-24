-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcEllSum
import GwPaper.TbMain

/-!
# TcEllCover: the `minkowski_ellipsoid` window contains `A₀ F - A₁ F` (package of sub-part Tc, group Ct)

Statements (for `TfMain`'s window hypothesis `hW` with the executor's default enclosure):
* `tc_truncOct_ellip`: the covering ellipsoid of `M · truncOct` in support form: for `x ∈ truncOct`,
  `⟨a, M x⟩² ≤ qform ((5/4) • (M * Mᵀ)) a` (`truncOct ⊆` ball of radius `√5/2`, `tb_truncOct_sqn`);
* `tc_minkowski_window`: the window of `children.c` `minkowski_ellipsoid` in the CHILD's c space. With parent and
  child generators `A₀, A₁` (θ-space `= O + A c`), parent covering ellipsoid `Ac` in child c space dominating
  `(5/4) M Mᵀ`, `M = A₁⁻¹ A₀` (hypothesis `hAc`; for Vernier `Ac = gi (μ_p G_p⁻¹) giᵀ`, `gi = A₁⁻¹`, and `hAc` is the
  covering property of the parent lattice, `(5/4) A₀ A₀ᵀ ≼ μ_p G_p⁻¹`), and the child covering ellipsoid `(5/4) I`,
  every `A₀ x - A₁ y` (`x, y ∈ truncOct`) lies, in child c space, in the enclosure
  `E_c = (1 + 1/t) Ac + (1 + t) (5/4) I` (`enclosure_c`, `ci = 1.25` for A3*).
  Since `ruleT_{k+1} - ruleT_k = A_k δ_k - A_{k+1} δ_{k+1}` (`tc_ruleT_eq`), this discharges `TfMain`'s `hW` with
  `W k = {z | ∀ a, ⟨a, A_{k+1}⁻¹ z⟩² ≤ qform E_c a}`.

Proof plans.
* `tc_truncOct_ellip` (15-30 lines): `∑ i, a i * (M *ᵥ x) i = ∑ j, (Mᵀ *ᵥ a) j * x j`
  (`Matrix.mulVec`, `dotProduct`, `Finset.mul_sum`, `Finset.sum_comm`; or `Matrix.dotProduct_mulVec` +
  `Matrix.vecMul_transpose`); Cauchy-Schwarz `Finset.sum_mul_sq_le_sq_mul_sq` gives
  `≤ (∑ (Mᵀ a)_j²) (∑ x_j²)`; `∑ x_j² = sqn x ≤ 5/4` (`tb_truncOct_sqn`); and
  `qform ((5/4) • (M * Mᵀ)) a = 5/4 * ∑ (Mᵀ a)_j²` (`tc_qform_eq_dot`, `Matrix.smul_mulVec_assoc`,
  `Matrix.mulVec_mulVec`, `Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose`).
* `tc_minkowski_window` (20-40 lines): `A₁⁻¹ *ᵥ (A₀ *ᵥ x - A₁ *ᵥ y) = M *ᵥ x + (-y)` (`Matrix.mulVec_sub`,
  `Matrix.mulVec_mulVec`, `Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA1)`, `Matrix.one_mulVec`); apply
  `tc_ellipsoid_sum_aux` with `Q₁ = Ac` (bound `tc_truncOct_ellip` then `hAc`) and `Q₂ = (5/4) • 1`
  (`tc_truncOct_ellip` with `M = 1`, `-y ∈`? use `(∑ a_i (-y_i))² = (∑ a_i y_i)²` (`neg_sq`, `Finset.sum_neg_distrib`)
  and `Matrix.mul_one`, `Matrix.transpose_one`).
-/

open Matrix

namespace GwPaper.Ct

/-- Cauchy-Schwarz in `ℝ³` against the covering bound: `(b·x)² ≤ (5/4) |b|²` when `|x|² ≤ 5/4`. -/
theorem tc_cs3_aux (b0 b1 b2 x0 x1 x2 : ℝ) (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 ≤ 5 / 4) :
    (b0 * x0 + b1 * x1 + b2 * x2) ^ 2 ≤ 5 / 4 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
  have hb : 0 ≤ b0 ^ 2 + b1 ^ 2 + b2 ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hb, sq_nonneg (b0 * x1 - b1 * x0), sq_nonneg (b0 * x2 - b2 * x0),
    sq_nonneg (b1 * x2 - b2 * x1)]

theorem tc_truncOct_ellip (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (hx : x ∈ truncOct) (a : Fin 3 → ℝ) :
    (∑ i, a i * (M *ᵥ x) i) ^ 2 ≤ qform ((5 / 4 : ℝ) • (M * M.transpose)) a := by
  have hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 5 / 4 := by
    have h := tb_truncOct_sqn x hx
    unfold sqn at h
    simpa [Fin.sum_univ_three] using h
  have key : ∑ i, a i * (M *ᵥ x) i =
      (M 0 0 * a 0 + M 1 0 * a 1 + M 2 0 * a 2) * x 0 + (M 0 1 * a 0 + M 1 1 * a 1 + M 2 1 * a 2) * x 1 +
        (M 0 2 * a 0 + M 1 2 * a 1 + M 2 2 * a 2) * x 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hq : qform ((5 / 4 : ℝ) • (M * M.transpose)) a =
      5 / 4 * ((M 0 0 * a 0 + M 1 0 * a 1 + M 2 0 * a 2) ^ 2 + (M 0 1 * a 0 + M 1 1 * a 1 + M 2 1 * a 2) ^ 2 +
        (M 0 2 * a 0 + M 1 2 * a 1 + M 2 2 * a 2) ^ 2) := by
    simp only [qform, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_three]
    ring
  rw [key, hq]
  exact tc_cs3_aux _ _ _ _ _ _ hs

theorem tc_minkowski_window (A0 A1 Ac : Matrix (Fin 3) (Fin 3) ℝ) (hA1 : A1.det ≠ 0)
    (hAc : ∀ a : Fin 3 → ℝ, qform ((5 / 4 : ℝ) • ((A1⁻¹ * A0) * (A1⁻¹ * A0).transpose)) a ≤ qform Ac a)
    (t : ℝ) (ht : 0 < t) (x y : Fin 3 → ℝ) (hx : x ∈ truncOct) (hy : y ∈ truncOct) (a : Fin 3 → ℝ) :
    (∑ i, a i * (A1⁻¹ *ᵥ (A0 *ᵥ x - A1 *ᵥ y)) i) ^ 2 ≤
      qform ((1 + 1 / t) • Ac + (1 + t) • ((5 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) a := by
  have hinv : A1⁻¹ * A1 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA1)
  have h1 : A1⁻¹ *ᵥ (A1 *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have h2 : A1⁻¹ *ᵥ (A0 *ᵥ x) = (A1⁻¹ * A0) *ᵥ x := by
    rw [Matrix.mulVec_mulVec]
  have hrw : A1⁻¹ *ᵥ (A0 *ᵥ x - A1 *ᵥ y) = (A1⁻¹ * A0) *ᵥ x + (-y) := by
    rw [Matrix.mulVec_sub, h1, h2, sub_eq_add_neg]
  have hx' : ∀ b : Fin 3 → ℝ, (∑ i, b i * ((A1⁻¹ * A0) *ᵥ x) i) ^ 2 ≤ qform Ac b := fun b =>
    (tc_truncOct_ellip (A1⁻¹ * A0) x hx b).trans (hAc b)
  have hy' : ∀ b : Fin 3 → ℝ, (∑ i, b i * (-y) i) ^ 2 ≤
      qform ((5 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) b := by
    intro b
    have h := tc_truncOct_ellip 1 y hy b
    rw [Matrix.one_mulVec, Matrix.transpose_one, Matrix.mul_one] at h
    have hneg : ∑ i, b i * (-y) i = -(∑ i, b i * y i) := by
      simp [mul_neg, Finset.sum_neg_distrib]
    rw [hneg, neg_sq]
    exact h
  rw [hrw]
  exact tc_ellipsoid_sum_aux Ac ((5 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) _ (-y) hx' hy' t ht a

end GwPaper.Ct
