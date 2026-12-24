-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbCapRot`: rotate the cap direction to `e₀`

Statement: `tb_cap_rot`: for a unit vector `a` (`sqn a = 1`) and all `ρ d`,
`volume {x | sqn x ≤ ρ² ∧ d ≤ ⟨a, x⟩} = volume {y | sqn y ≤ ρ² ∧ d ≤ y 0}`.

Proof plan.
1. Work in `E := EuclideanSpace ℝ (Fin 3)`; `v := WithLp.toLp 2 a`, `‖v‖ = 1` (`EuclideanSpace.norm_eq`,
   `Real.sqrt_eq_one`, `sqn`).
2. Extend `{v}` to an orthonormal basis with first vector `v`:
   `Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E) (ι := Fin 3)
     (by simp) (v := fun _ => v) (s := {0}) hv`, where `hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict _)`
   holds because the index type is a singleton (`orthonormal_iff_ite`; the only pair is `(0,0)`, `⟪v,v⟫ = ‖v‖² = 1`,
   `real_inner_self_eq_norm_sq`). Get `b : OrthonormalBasis (Fin 3) ℝ E` with `b 0 = v`.
3. The map `ψ := WithLp.ofLp ∘ b.repr ∘ WithLp.toLp 2 : (Fin 3 → ℝ) → (Fin 3 → ℝ)` is measure preserving:
   `(PiLp.volume_preserving_ofLp (Fin 3)).comp ((b.measurePreserving_repr).comp (PiLp.volume_preserving_toLp (Fin 3)))`
   (names: `PiLp.volume_preserving_toLp`, `PiLp.volume_preserving_ofLp`, `OrthonormalBasis.measurePreserving_repr`).
4. `ψ ⁻¹' {y | sqn y ≤ ρ² ∧ d ≤ y 0} = {x | sqn x ≤ ρ² ∧ d ≤ ⟨a, x⟩}`:
   * `sqn (ψ x) = ‖b.repr (toLp x)‖² = ‖toLp x‖² = sqn x` (`LinearIsometryEquiv.norm_map`,
     `EuclideanSpace.norm_sq_eq` / `EuclideanSpace.real_norm_sq_eq`);
   * `(ψ x) 0 = b.repr (toLp x) 0 = ⟪b 0, toLp x⟫ = ⟪v, toLp x⟫ = Σ a i * x i`
     (`OrthonormalBasis.repr_apply_apply`, `EuclideanSpace.inner_eq_star_dotProduct` or `PiLp.inner_apply`,
     `real_inner_comm`, `RCLike.inner_apply`, `conj_trivial`).
5. Conclude with `MeasurePreserving.measure_preimage hψ hS.nullMeasurableSet`, where `hS` (measurability of the
   target set) is `measurableSet_le` of continuous functions, intersected (`Set.setOf_and`).
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_cap_rot (a : Fin 3 → ℝ) (ha : sqn a = 1) (ρ d : ℝ) :
    volume {x : Fin 3 → ℝ | sqn x ≤ ρ ^ 2 ∧ d ≤ ∑ i, a i * x i} =
      volume {y : Fin 3 → ℝ | sqn y ≤ ρ ^ 2 ∧ d ≤ y 0} := by
  classical
  set E := EuclideanSpace ℝ (Fin 3)
  set v : E := WithLp.toLp 2 a with hvdef
  have hv1 : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ i, ‖v i‖ ^ 2 = 1 := by
      have h := ha
      simp only [sqn] at h
      simpa [hvdef] using h
    rw [this]; simp
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Fin 3) = 0 := i.2
    have hj : (j : Fin 3) = 0 := j.2
    have : i = j := Subtype.ext (hi.trans hj.symm)
    subst this
    simp [Set.domRestrict, hv1]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E)
    (ι := Fin 3) (by simp [E]) (v := fun _ => v) (s := {0}) hv
  have hb0 : b 0 = v := hb 0 (by simp)
  set ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun x => WithLp.ofLp (b.repr (WithLp.toLp 2 x)) with hψ
  have hψm : MeasurePreserving ψ volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).comp
      ((b.measurePreserving_repr).comp (PiLp.volume_preserving_toLp (Fin 3)))
  have hsq : ∀ x, sqn (ψ x) = sqn x := by
    intro x
    have h1 : ‖b.repr (WithLp.toLp 2 x)‖ = ‖(WithLp.toLp 2 x : E)‖ := LinearIsometryEquiv.norm_map _ _
    have h2 := congrArg (fun r => r ^ 2) h1
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h2
    simpa [sqn, hψ] using h2
  have h0 : ∀ x, ψ x 0 = ∑ i, a i * x i := by
    intro x
    have : ψ x 0 = inner ℝ (b 0) (WithLp.toLp 2 x : E) := by
      simp [hψ, OrthonormalBasis.repr_apply_apply]
    rw [this, hb0]
    rw [PiLp.inner_apply]
    simp [hvdef, mul_comm]
  have hpre : ψ ⁻¹' {y : Fin 3 → ℝ | sqn y ≤ ρ ^ 2 ∧ d ≤ y 0} =
      {x : Fin 3 → ℝ | sqn x ≤ ρ ^ 2 ∧ d ≤ ∑ i, a i * x i} := by
    ext x
    simp [hsq, h0]
  have hS : MeasurableSet {y : Fin 3 → ℝ | sqn y ≤ ρ ^ 2 ∧ d ≤ y 0} := by
    have hc : Continuous (fun y : Fin 3 → ℝ => sqn y) := by
      unfold sqn; fun_prop
    exact (measurableSet_le hc.measurable measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply 0))
  rw [← hpre]
  exact (hψm.measure_preimage hS.nullMeasurableSet)

end GwPaper.Ct
