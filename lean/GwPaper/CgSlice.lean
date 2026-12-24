-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgSliceGen
import GwPaper.CgFaceEmb

/-!
# CgSlice: the slicing bound for the face perturbation map `cgW J`; volume of the cube

* `cg_slice`: `vol(Q_ε ∩ (cgW J)⁻¹ S) ≤ (2ε)^{3-k} vol S` (`k` = number of free coordinates of `J`).
* `cg_volume_cube`: `vol(Q_ε) = (2ε)³`.

## Proof plan
* `cg_slice`: apply `cg_slice_generic (fun c => J c = 1) L hε S` with
  `L zN i := Σ_{c : {c // ¬ J c = 1}} faceTan J i c * zN c` (a `LinearMap`: build with `LinearMap.pi` of
  `Σ_c faceTan J i c • LinearMap.proj c`, or `{ toFun, map_add', map_smul' }` with `simp [Finset.sum_add_distrib, mul_add,
  Finset.mul_sum]; ring`). The map agrees with `cgW J`: `cgW J z i = Σ_c z c faceTan J i c`; split the sum over `Fin 3` into
  free and non-free `c` (`Fintype.sum_subtype_add_sum_subtype (fun c => J c = 1)`); on free `c` use `cg_faceTan_free`
  (only `c = i` survives, giving `z i`). So the preimage sets are equal (`congr`/`ext`). Card:
  `Fintype.card {c // ¬ J c = 1} = 3 - Fintype.card (FreeIdx J)` (`Fintype.card_subtype_compl`, `Fintype.card_fin`).
* `cg_volume_cube`: `Real.volume_pi_Icc` / `volume_pi_pi`, `Real.volume_Icc`, `Fin.prod_univ_three` or `Finset.prod_const`,
  `ENNReal.ofReal_mul`, `ENNReal.ofReal_pow`; `ε - (-ε) = 2ε`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- The shear map: non-free coordinates to free coordinates, `y ↦ (i ↦ Σ_c faceTan J i c * y c)`. -/
def cg_sliceL (J : Face) : ({c : Fin 3 // ¬ J c = 1} → ℝ) →ₗ[ℝ] (FreeIdx J → ℝ) where
  toFun y i := ∑ c : {c : Fin 3 // ¬ J c = 1}, faceTan J i.1 c.1 * y c
  map_add' y y' := by
    funext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring

theorem cg_cgW_split (J : Face) (z : Θ) :
    cgW J z = (fun i : FreeIdx J => z i.1) + cg_sliceL J (fun c => z c.1) := by
  funext i
  have hfree : ∀ c : {c : Fin 3 // J c = 1}, z c.1 * faceTan J i.1 c.1 = if c = i then z i.1 else 0 := by
    intro c
    rw [cg_faceTan_free J i c.1 c.2]
    by_cases h : c = i
    · subst h; simp
    · have h' : c.1 ≠ i.1 := fun h'' => h (Subtype.ext h'')
      simp [h', h]
  have hsplit : cgW J z i = ∑ c : Fin 3, z c * faceTan J i.1 c := rfl
  rw [hsplit, ← Fintype.sum_subtype_add_sum_subtype (fun c => J c = 1)
    (fun c : Fin 3 => z c * faceTan J i.1 c)]
  simp only [Pi.add_apply, cg_sliceL, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  · simp only [hfree, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · apply Finset.sum_congr rfl
    intro c _
    ring

theorem cg_slice (J : Face) {ε : ℝ} (hε : 0 ≤ ε) (S : Set (FreeIdx J → ℝ)) :
    volume (cgCube ε ∩ cgW J ⁻¹' S) ≤
      ENNReal.ofReal ((2 * ε) ^ (3 - Fintype.card (FreeIdx J))) * volume S := by
  have h := cg_slice_generic (fun c : Fin 3 => J c = 1) (cg_sliceL J) hε S
  have hc : Fintype.card {c : Fin 3 // ¬ J c = 1} = 3 - Fintype.card (FreeIdx J) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have hcube : cgCube ε = Set.pi univ fun _ : Fin 3 => Icc (-ε) ε := rfl
  have hpre : cgW J = fun z => (fun i : FreeIdx J => z i.1) + cg_sliceL J (fun c => z c.1) :=
    funext (cg_cgW_split J)
  rw [hcube, hpre]
  rw [hc] at h
  exact h

theorem cg_volume_cube {ε : ℝ} (hε : 0 ≤ ε) : volume (cgCube ε) = ENNReal.ofReal ((2 * ε) ^ 3) := by
  unfold cgCube
  rw [volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (show (0 : ℝ) ≤ ε - -ε by linarith)]
  congr 1
  ring

end GwPaper.Cr
