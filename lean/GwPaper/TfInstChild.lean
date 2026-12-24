-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfInstDet
import GwPaper.TcMain

/-!
# Tf package `TfInstChild` (instance: the child bound 4290 holds for EVERY shift)

Statement: for every stage-1 shift `s` and every parent position `y`, at most 4290 stage-1 lattice points
`tfO + tfA1 (bccHom j + s)` lie in `y + tfWin`. Hence the executor properties `hchild` (child map ⊇ window points)
and `hcard` (`≤ m_max = 4290`) of `tf_b2500` are jointly satisfiable (the executor that returns exactly the window
points satisfies both): `m_max` IS a for-every-shift bound for this row (packing bound 3612.4; `twins_bank.children_bound`
gives 3618 with the executor's float window), contrary to the worry of the design notes of part Ct sect. 4 item 2.
Not used by `tf_b2500` (vacuity guard).

Proof plan (~100 lines). In c-space `z ↦ tfA1⁻¹ z`: `tfA1⁻¹ *ᵥ (tfO + tfA1 *ᵥ (bccHom j + s) - y) = bccHom j + s - y'`
with `y' = tfA1⁻¹ *ᵥ (y - tfO)` (`Matrix.mulVec_add/sub`, `Matrix.mulVec_mulVec`, `Matrix.nonsing_inv_mul` with
`tf_det_ne 1`). Apply `GwPaper.tc_ellipsoid_count tfE tfR hR tfT2 (by norm_num [tfT2]) hdom y' s S hS'` (file
`GwPaper/TcEllCount.lean`, Tc helper) to get `S.card * 4 ≤ 4π/3 |det tfR|`. `hR`, `|det tfR| = R00 R11 R22`
(`Matrix.det_fin_three`, lower triangular). `hdom` (numeric leaf, the main work): for all `a`,
`(1 + 1/t₂) qform tfE a + (1 + t₂)(5/4) sqn a ≤ qform (tfR tfRᵀ) a`: expand both quadratic forms in `a 0, a 1, a 2`
(`qform`, `Fin.sum_univ_three`, `tfE`, `tfK`, `Matrix.mul_apply`, `Matrix.smul_apply`, `Matrix.one_apply`), the
difference is a quadratic form `d00 a0² + 2 d02 a0 a2 + d11 a1² + d22 a2²` (no `a1` cross terms) with `d00 > 0`,
`d11 > 0`, `d00 d22 > d02²` (exact rationals; positive definiteness checked independently): `nlinarith [sq_nonneg
(d00 * a0 + d02 * a2), sq_nonneg a1, sq_nonneg a2]` after `norm_num`. Finally `π < 3.1416` (`Real.pi_lt_d4` or
`pi_lt_315`-type lemma) gives `4π/3 · 3450.67.. / 4 < 4291`, `Nat.lt_succ_iff`.
-/

open Matrix

namespace GwPaper.Ct

private lemma tfc_K00 : tfK 0 0 = 21294773694560224 / 1411794763352959 := rfl
private lemma tfc_K01 : tfK 0 1 = 0 := rfl
private lemma tfc_K02 : tfK 0 2 = 51932467249941500586286583126656 / 9814344967899520747950975677075 := rfl
private lemma tfc_K10 : tfK 1 0 = 0 := rfl
private lemma tfc_K11 : tfK 1 1 = 87807756076042752 / 8780658489313741 := rfl
private lemma tfc_K12 : tfK 1 2 = 0 := rfl
private lemma tfc_K20 : tfK 2 0 = 0 := rfl
private lemma tfc_K21 : tfK 2 1 = 0 := rfl
private lemma tfc_K22 : tfK 2 2 = 68362027905298408 / 6951679679410925 := rfl
private lemma tfc_R00 : tfR 0 0 = 809214765381 / 40000000000 := rfl
private lemma tfc_R01 : tfR 0 1 = 0 := rfl
private lemma tfc_R02 : tfR 0 2 = 0 := rfl
private lemma tfc_R10 : tfR 1 0 = 0 := rfl
private lemma tfc_R11 : tfR 1 1 = 1678817489063 / 125000000000 := rfl
private lemma tfc_R12 : tfR 1 2 = 0 := rfl
private lemma tfc_R20 : tfR 2 0 = 94647453283 / 25000000000 := rfl
private lemma tfc_R21 : tfR 2 1 = 0 := rfl
private lemma tfc_R22 : tfR 2 2 = 6348092362347 / 500000000000 := rfl

theorem tfc_hdom (a : Fin 3 → ℝ) :
    (1 + 1 / tfT2) * qform tfE a + (1 + tfT2) * (5 / 4 * sqn a) ≤ qform (tfR * tfR.transpose) a := by
  simp only [qform, sqn, Fin.sum_univ_three, tfE, tfT, tfT2, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul, tfc_K00, tfc_K01, tfc_K02, tfc_K10, tfc_K11, tfc_K12,
    tfc_K20, tfc_K21, tfc_K22, tfc_R00, tfc_R01, tfc_R02, tfc_R10, tfc_R11, tfc_R12, tfc_R20, tfc_R21, tfc_R22]
  norm_num
  nlinarith [sq_nonneg (a 0 + a 2 / 5), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 0)]


theorem tf_child_count (s y : Fin 3 → ℝ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ j ∈ S, tfO + tfA1 *ᵥ (bccHom j + s) - y ∈ tfWin) : S.card ≤ 4290 := by
  have hdet : tfA1.det ≠ 0 := tf_det_ne 1
  have hu : IsUnit tfA1.det := hdet.isUnit
  have hinv : tfA1⁻¹ * tfA1 = 1 := Matrix.nonsing_inv_mul _ hu
  have hinv2 : tfA1 * tfA1⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  set y' : Fin 3 → ℝ := tfA1⁻¹ *ᵥ (y - tfO) with hy'
  have hS' : ∀ j ∈ S, ∀ a : Fin 3 → ℝ, (∑ i, a i * (bccHom j + s - y') i) ^ 2 ≤ qform tfE a := by
    intro j hj a
    have h := hS j hj a
    have e : tfA1⁻¹ *ᵥ (tfO + tfA1 *ᵥ (bccHom j + s) - y) = bccHom j + s - y' := by
      rw [hy', Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv,
        Matrix.one_mulVec]
      abel
    rw [e] at h
    exact h
  have hR : tfR.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [tfR]
  have hc := tc_ellipsoid_count tfE tfR hR tfT2 (by norm_num [tfT2]) tfc_hdom y' s S hS'
  have hdetR : |tfR.det| = 809214765381 / 40000000000 * (1678817489063 / 125000000000) *
      (6348092362347 / 500000000000) := by
    rw [Matrix.det_fin_three]
    norm_num [tfR]
  rw [hdetR] at hc
  have hpi := Real.pi_lt_d4
  have : (S.card : ℝ) < 4291 := by nlinarith [Real.pi_pos]
  have : S.card < 4291 := by exact_mod_cast this
  omega

end GwPaper.Ct
