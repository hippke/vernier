-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqDefs
import GwExponent.Stability.QuadMGF

/-!
# Part Xq: rotation to the eigenbasis (package `XqEigen`)

Source: `CROSSCORR.md` Thm CC Step 1 ("under P_θ the yᵢ = ⟨uᵢ, X⟩ are independent
N(mᵢ, 1)"). For a real symmetric `A` with eigenvalues `aᵢ` and orthonormal eigenvectors `uᵢ` (Mathlib's
`hA.eigenvectorBasis`), under `γ d` the coordinates `⟪uᵢ, x⟫` are i.i.d. `N(0,1)` and
`qf A (x + v) = ∑ aᵢ (⟪uᵢ,x⟫ + ⟪uᵢ,v⟫)²`.

Proof plan (`b := hA.eigenvectorBasis`, `lam := hA.eigenvalues`).
* `xq_eigen_qf`: as `hqf` inside `quad_mgf` (Stability/QuadMGF.lean): `v = ∑ ⟪bᵢ,v⟫ • bᵢ` (`b.sum_repr'`),
  `mulVecE A (bᵢ) = lamᵢ • bᵢ` (`hA.mulVec_eigenvectorBasis`), `QuadMGF.mulVecE_sum`, `QuadMGF.inner_eq_qf`,
  `QuadMGF.inner_sum_basis`.
* `xq_eigen_norm`: `‖v‖² = ∑ ⟪bᵢ, v⟫²` (`b.sum_inner_mul_inner` / `OrthonormalBasis.sum_sq_inner_right` or Parseval
  `b.repr` isometry: `EuclideanSpace.norm_eq`, `LinearIsometryEquiv.norm_map`, `b.repr_apply_apply`).
* `xq_eigen_coord_sum`: `⟪bᵢ, ∑ⱼ zⱼ • bⱼ⟫ = zᵢ` (`inner_sum`, `real_inner_smul_right`, `orthonormal_iff_ite`).
* `xq_eigen_prob`: `γ d = (gNull (Fin d)).map (fun z => ∑ zᵢ • bᵢ)` (`stdGaussian_eq_map_pi_orthonormalBasis b`,
  `gNull` unfolds to `Measure.pi`); `Measure.map_apply` (measurable map; closed set
  `{x | η ≤ qf A (x + v)}` via `QuadMGF.continuous_qf`); the preimage is the stated set because
  `∑ zᵢ • bᵢ + v = ∑ (zᵢ + ⟪bᵢ,v⟫) • bᵢ` and `xq_eigen_qf`-style evaluation with `xq_eigen_coord_sum`.
* `xq_eigen_proxy`: the same map with `integral_map` (continuous integrand) and `xq_eigen_coord_sum`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

open QuadMGF in
/-- `A` acts on the eigenbasis by the eigenvalues. -/
private lemma eigen_mulVecE (hA : A.IsHermitian) (i : Fin d) :
    mulVecE A (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
  ext k
  have h := congrFun (hA.mulVec_eigenvectorBasis i) k
  simpa [mulVecE] using h

open QuadMGF in
/-- The quadratic form on a combination of the eigenbasis. -/
private lemma eigen_qf_sum (hA : A.IsHermitian) (y : Fin d → ℝ) :
    qf A (∑ i, y i • hA.eigenvectorBasis i) = ∑ i, hA.eigenvalues i * y i ^ 2 := by
  have hM : mulVecE A (∑ i, y i • hA.eigenvectorBasis i) =
      ∑ i, (y i * hA.eigenvalues i) • hA.eigenvectorBasis i := by
    rw [mulVecE_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eigen_mulVecE hA i, smul_smul]
  rw [← inner_eq_qf, hM, inner_sum_basis]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A vector is the combination of the eigenbasis with its eigen-coordinates. -/
private lemma eigen_repr (hA : A.IsHermitian) (v : Sp d) :
    ∑ i, xqCoord hA v i • hA.eigenvectorBasis i = v :=
  hA.eigenvectorBasis.sum_repr' v

theorem xq_eigen_qf (hA : A.IsHermitian) (v : Sp d) :
    qf A v = ∑ i, hA.eigenvalues i * xqCoord hA v i ^ 2 := by
  conv_lhs => rw [← eigen_repr hA v]
  exact eigen_qf_sum hA _

theorem xq_eigen_norm (hA : A.IsHermitian) (v : Sp d) : ‖v‖ ^ 2 = ∑ i, xqCoord hA v i ^ 2 := by
  exact (hA.eigenvectorBasis.sum_sq_inner_right v).symm

theorem xq_eigen_coord_sum (hA : A.IsHermitian) (z : Fin d → ℝ) (i : Fin d) :
    xqCoord hA (∑ j, z j • hA.eigenvectorBasis j) i = z i := by
  have hb : ∀ i j, inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis j) = if i = j then 1 else 0 :=
    fun i j => orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
  simp [xqCoord, inner_sum, real_inner_smul_right, hb]

/-- The rotation map `z ↦ ∑ zᵢ uᵢ` is continuous. -/
private lemma continuous_rot (hA : A.IsHermitian) :
    Continuous (fun z : Fin d → ℝ => ∑ j, z j • hA.eigenvectorBasis j) := by fun_prop

/-- `γ d` is the image of `gNull` under the rotation to the eigenbasis. -/
private lemma gamma_eq_map (hA : A.IsHermitian) :
    γ d = (gNull (Fin d)).map (fun z => ∑ j, z j • hA.eigenvectorBasis j) :=
  ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis hA.eigenvectorBasis

theorem xq_eigen_prob (hA : A.IsHermitian) (η : ℝ) (v : Sp d) :
    γ d {x | η ≤ qf A (x + v)} =
      gNull (Fin d) {z | η ≤ ∑ i, hA.eigenvalues i * (z i + xqCoord hA v i) ^ 2} := by
  have hclosed : IsClosed {x : Sp d | η ≤ qf A (x + v)} :=
    isClosed_le continuous_const ((QuadMGF.continuous_qf A).comp (continuous_id.add continuous_const))
  rw [gamma_eq_map hA, Measure.map_apply (continuous_rot hA).measurable hclosed.measurableSet]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have : (∑ j, z j • hA.eigenvectorBasis j) + v =
      ∑ j, (z j + xqCoord hA v j) • hA.eigenvectorBasis j := by
    conv_lhs => rw [← eigen_repr hA v]
    simp [add_smul, Finset.sum_add_distrib]
  rw [this, eigen_qf_sum]

theorem xq_eigen_proxy (hA : A.IsHermitian) (a0 t η : ℝ) :
    xqProxy hA a0 t η = xqCProxy hA.eigenvalues a0 t η := by
  unfold xqProxy xqCProxy
  rw [gamma_eq_map hA]
  have hcont : Continuous (fun x : Sp d =>
      xqG (xqMs hA.eigenvalues a0 t) t
        (η - xqTrS hA.eigenvalues a0 - xqYb hA.eigenvalues a0 (xqCoord hA x))) := by
    unfold xqG xqYb xqCoord
    fun_prop
  rw [integral_map (continuous_rot hA).aemeasurable hcont.aestronglyMeasurable]
  have hc : ∀ z : Fin d → ℝ, xqCoord hA (∑ j, z j • hA.eigenvectorBasis j) = z :=
    fun z => funext (xq_eigen_coord_sum hA z)
  simp only [hc]

end GwExponent.Algebra
