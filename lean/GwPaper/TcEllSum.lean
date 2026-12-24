-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# TcEllSum: outer ellipsoid of a Minkowski sum, support form (package of sub-part Tc, group Ct)

Ellipsoids in support form: `z ∈ E(Q)` iff `⟨a, z⟩² ≤ aᵀ Q a = qform Q a` for all `a` (`children.c` represents the
parent covering ellipsoid `μ_p G_p⁻¹` and the child covering ellipsoid `diag(ci)` this way, `enclosure_c`).
Statements:
* `tc_qform_eq_dot`: `qform M x = x ⬝ᵥ (M *ᵥ x)`;
* `tc_qform_add_smul`: `qform (c₁ • Q₁ + c₂ • Q₂) a = c₁ qform Q₁ a + c₂ qform Q₂ a`;
* `tc_sq_add_le`: `(p + q)² ≤ (1 + 1/t) p² + (1 + t) q²` for `t > 0`;
* `tc_ellipsoid_sum_aux` (restated as `tc_ellipsoid_sum` in `TcMain`): `E(Q₁) ⊕ E(Q₂) ⊆ E((1 + 1/t) Q₁ + (1 + t) Q₂)`
  (`minkowski_ellipsoid`; the executor chooses `t` on a grid minimising the determinant, any `t > 0` is valid).

Proof plans.
* `tc_qform_eq_dot` (3-6 lines): `unfold qform; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]`
  (or `Finset.sum_congr` + `ring`).
* `tc_qform_add_smul` (3-6 lines): `unfold qform; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]`;
  `simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]`; `ring_nf` / `Finset.sum_congr rfl; ring`.
* `tc_sq_add_le` (4-8 lines): `(1 + 1/t) p² + (1 + t) q² - (p + q)² = (p - t q)² / t ≥ 0`:
  `have : 0 ≤ (p - t * q) ^ 2 / t := by positivity`; `field_simp`-free route:
  `rw [div_add_div _ _, ...]` or `nlinarith [sq_nonneg (p - t * q), ht, mul_pos ht ht]` after multiplying by `t`
  (`le_div_iff₀`). Suggested: show `t * ((1 + 1/t) p² + (1 + t) q² - (p+q)²) = (p - t q)²` by `field_simp; ring`,
  then conclude with `pos_of_mul_pos...`/`nonneg_of_mul_nonneg_right`.
* `tc_ellipsoid_sum_aux` (8-15 lines): `intro a`; `rw [tc_qform_add_smul]`; set `p = Σ a_i x_i`, `q = Σ a_i y_i`;
  `Σ a_i (x_i + y_i) = p + q` (`mul_add`, `Finset.sum_add_distrib`); then `tc_sq_add_le p q t ht` and
  `mul_le_mul_of_nonneg_left (hx a)` / `(hy a)` with `0 ≤ 1 + 1/t`, `0 ≤ 1 + t` (`positivity`); `linarith`.
-/

open Matrix

namespace GwPaper.Ct

theorem tc_qform_eq_dot (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : qform M x = x ⬝ᵥ (M *ᵥ x) := by
  unfold qform
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem tc_qform_add_smul (Q1 Q2 : Matrix (Fin 3) (Fin 3) ℝ) (c1 c2 : ℝ) (a : Fin 3 → ℝ) :
    qform (c1 • Q1 + c2 • Q2) a = c1 * qform Q1 a + c2 * qform Q2 a := by
  unfold qform
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem tc_sq_add_le (p q t : ℝ) (ht : 0 < t) : (p + q) ^ 2 ≤ (1 + 1 / t) * p ^ 2 + (1 + t) * q ^ 2 := by
  have ht' : t ≠ 0 := ht.ne'
  have key : (1 + 1 / t) * p ^ 2 + (1 + t) * q ^ 2 - (p + q) ^ 2 = (p - t * q) ^ 2 / t := by
    field_simp
    ring
  have hnn : 0 ≤ (p - t * q) ^ 2 / t := by positivity
  linarith

theorem tc_ellipsoid_sum_aux (Q1 Q2 : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ)
    (hx : ∀ a : Fin 3 → ℝ, (∑ i, a i * x i) ^ 2 ≤ qform Q1 a)
    (hy : ∀ a : Fin 3 → ℝ, (∑ i, a i * y i) ^ 2 ≤ qform Q2 a) (t : ℝ) (ht : 0 < t) :
    ∀ a : Fin 3 → ℝ, (∑ i, a i * (x i + y i)) ^ 2 ≤ qform ((1 + 1 / t) • Q1 + (1 + t) • Q2) a := by
  intro a
  rw [tc_qform_add_smul]
  have hsum : ∑ i, a i * (x i + y i) = (∑ i, a i * x i) + ∑ i, a i * y i := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsum]
  have h1 : 0 ≤ 1 + 1 / t := by
    have := one_div_pos.mpr ht
    linarith
  have h2 : 0 ≤ 1 + t := by linarith
  have h3 := mul_le_mul_of_nonneg_left (hx a) h1
  have h4 := mul_le_mul_of_nonneg_left (hy a) h2
  have h5 := tc_sq_add_le (∑ i, a i * x i) (∑ i, a i * y i) t ht
  linarith

end GwPaper.Ct
