-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcDefs

/-!
# Part Lc: two co-located detectors as an isometric GW embedding (package `LcTwoDet`)

The unconditional theorems of part Za hold for every real-linear embedding `U : (Fin n → ℂ) →ₗ[ℝ] Sp d` with
`‖U z‖² = ∑ |z_j|²` (white Gaussian noise in `Sp d`). Two detectors with the same sample times and fixed amplitude
ratio `a : b` (`a² + b² = 1`; co-located and co-aligned up to a fixed factor) give such an embedding into
`Sp (d + d)`: detector 1 is the first block of coordinates (`Fin.castAdd d`), detector 2 the second (`Fin.natAdd d`).

Statement (`lc_twoDet_exists`): for an isometric `U` and `a² + b² = 1` there is an isometric
`U₂ : (Fin n → ℂ) →ₗ[ℝ] Sp (d + d)` with `U₂ z (castAdd i) = a · U z i` and `U₂ z (natAdd i) = b · U z i`.

Proof plan. Define the linear map `A : Sp d →ₗ[ℝ] Sp (d + d)`, `v ↦ WithLp.toLp 2 (Fin.append (a • ⇑v) (b • ⇑v))`
(`map_add'`: `funext` with `Fin.addCases` and `Fin.append_left`/`Fin.append_right`, `smul_add`; `map_smul'` likewise)
and `U₂ := A ∘ₗ U`. Coordinates: `Fin.append_left`, `Fin.append_right`, `Pi.smul_apply`.
Norm: `EuclideanSpace.norm_sq_eq` (or `EuclideanSpace.norm_eq` and `Real.sq_sqrt`), `Fin.sum_univ_add`,
`‖a x‖² = a² x²` (`Real.norm_eq_abs`, `sq_abs`, `mul_pow`), `Finset.mul_sum`, so
`‖U₂ z‖² = (a² + b²) ‖U z‖² = ‖U z‖² = ∑ |z_j|²`.
-/

open GwExponent

namespace GwPaper.Lc

theorem lc_twoDet_exists {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ U₂ : (Fin n → ℂ) →ₗ[ℝ] Sp (d + d), (∀ z, ‖U₂ z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) ∧
      ∀ z (i : Fin d), U₂ z (Fin.castAdd d i) = a * U z i ∧ U₂ z (Fin.natAdd d i) = b * U z i := by
  let A : Sp d →ₗ[ℝ] Sp (d + d) :=
    { toFun := fun v => WithLp.toLp 2 (Fin.append (a • (v : Fin d → ℝ)) (b • (v : Fin d → ℝ)))
      map_add' := by
        intro v w
        ext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
          simp [-Fin.natAdd_eq_addNat]
      map_smul' := by
        intro c v
        ext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
          simp [-Fin.natAdd_eq_addNat, mul_left_comm] }
  refine ⟨A ∘ₗ U, ?_, ?_⟩
  · intro z
    rw [← hU z, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
    simp only [LinearMap.comp_apply, A, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left,
      Fin.append_right, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← add_mul, hab, one_mul]
  · intro z i
    simp [A, -Fin.natAdd_eq_addNat]

end GwPaper.Lc
