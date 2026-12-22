-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Stability.SphereFiber
import GwExponent.Stability.GaussDet
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# The joint small-window estimate

For symmetric `A₁…A_r` and centres `b`, with `gᵢ(x) = Aᵢ x`,
`E[Vol(g₁(X)…g_r(X)) · 1{|Xᵀ Aᵢ X - bᵢ| ≤ h ∀ i}] ≤ C_r hʳ`, uniformly in the dimension `d`, the
matrices (no normalisation, no covariance lower bound) and the centres.

Proof. Draw `X₀…X_r` iid standard Gaussian in `ℝ^d` and put `x(u) = ∑ uⱼ Xⱼ` for
`u ∈ S^r`; for each fixed `u`, `x(u)` and its derivatives along an orthonormal tangent frame
are iid standard Gaussian (rotation invariance), so by `gauss_det_expect` the conditional expected
tangential Jacobian of `Ψ(u) = (Q_i(u))ᵢ = (x(u)ᵀ Aᵢ x(u))ᵢ` is `2ʳ c_r Vol(g(x(u)))`. Integrating
over the sphere: `|S^r| 2ʳ c_r E[Vol · 1] = E ∫_{S^r} J_Ψ 1{Ψ ∈ cube}`. For fixed `Xⱼ`, `Ψ` is the
restriction of the quadratic forms `uᵀ Mᵢ u` with `(Mᵢ)_{jk} = Xⱼᵀ Aᵢ Xₖ`; by the area formula
with multiplicity (TauCeti `MeasureTheory/Function/AreaFormula/Multiplicity.lean`; on the sphere via
the radial extension `u ↦ (Qᵢ(u)/|u|², |u|)` on `ℝ^{r+1} \ 0`, or via the coarea formula
`MeasureTheory/Function/Coarea/Integral.lean`) the integral equals `∫_{cube} #Ψ⁻¹(y) dy`, critical
values are null (Sard, TauCeti `Analysis/Calculus/Sard/`), and regular fibres have at most
`N(r)` points (`sphere_fiber_card`; at a regular point of the restriction, `u, M₁u, …, M_r u` are
independent). So the right side is at most `N(r) (2h)ʳ`, and `C_r = N(r) 2ʳ / (|S^r| 2ʳ c_r)`.

-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace GwExponent
namespace SmallWindow

variable {d r : ℕ}

/-- Coordinates of `A x`. -/
lemma mulVecE_apply (B : Matrix (Fin d) (Fin d) ℝ) (x : Sp d) (j : Fin d) :
    mulVecE B x j = ∑ k, B j k * x k := by
  simp [mulVecE, Matrix.mulVec, dotProduct]

/-- The Euclidean inner product in coordinates. -/
lemma inner_eq_sum (x y : Sp d) : ⟪x, y⟫ = ∑ j, x j * y j := by
  simp [PiLp.inner_apply, mul_comm]

/-- `xᵀ B x = ⟪x, B x⟫`. -/
lemma qf_eq_inner (B : Matrix (Fin d) (Fin d) ℝ) (x : Sp d) : qf B x = ⟪x, mulVecE B x⟫ := by
  simp [qf, inner_eq_sum, mulVecE_apply, Finset.mul_sum, mul_assoc]

/-- A symmetric matrix is self-adjoint for the Euclidean inner product. -/
lemma inner_mulVecE_comm {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) (x y : Sp d) :
    ⟪x, mulVecE B y⟫ = ⟪mulVecE B x, y⟫ := by
  simp only [inner_eq_sum, mulVecE_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB.apply i j]; ring

@[simp] lemma mulVecE_one (x : Sp d) : mulVecE 1 x = x := by
  simp [mulVecE]

/-- `xᵀ I x = ‖x‖²`. -/
lemma qf_one (x : Sp d) : qf 1 x = ‖x‖ ^ 2 := by
  rw [qf_eq_inner, mulVecE_one, real_inner_self_eq_norm_sq]

/-- Quadratic forms are homogeneous of degree two. -/
lemma qf_smul (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : Sp d) :
    qf B (c • x) = c ^ 2 * qf B x := by
  simp only [qf, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `A` commutes with linear combinations. -/
lemma mulVecE_sum {ι : Type*} (B : Matrix (Fin d) (Fin d) ℝ) (s : Finset ι) (c : ι → ℝ)
    (y : ι → Sp d) : mulVecE B (∑ k ∈ s, c k • y k) = ∑ k ∈ s, c k • mulVecE B (y k) := by
  ext j
  simp only [mulVecE_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The point `x(v) = ∑ⱼ vⱼ Xⱼ` of the random linear span. -/
noncomputable def comb (X : Fin (r + 1) → Sp d) (v : Sp (r + 1)) : Sp d := ∑ j, v j • X j

/-- The Gram-type matrix `(Xⱼᵀ B Xₖ)ⱼₖ`: the form `B` restricted to the span of the `Xⱼ`. -/
noncomputable def Mg (B : Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun j k => ⟪X j, mulVecE B (X k)⟫

/-- Coordinates of `M v` for the Gram-type matrix: `(M v)ⱼ = ⟪Xⱼ, B x(v)⟫`. -/
lemma mulVecE_Mg_apply (B : Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d)
    (v : Sp (r + 1)) (j : Fin (r + 1)) :
    mulVecE (Mg B X) v j = ⟪X j, mulVecE B (comb X v)⟫ := by
  rw [mulVecE_apply, comb, mulVecE_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, Mg, Matrix.of_apply, mul_comm]

/-- `vᵀ M v = x(v)ᵀ B x(v)`. -/
lemma qf_Mg (B : Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d) (v : Sp (r + 1)) :
    qf (Mg B X) v = qf B (comb X v) := by
  rw [qf_eq_inner, qf_eq_inner, inner_eq_sum]
  simp_rw [mulVecE_Mg_apply]
  conv_rhs => rw [comb, sum_inner]
  simp_rw [inner_smul_left]
  simp [comb]

/-- The Gram-type matrix of a symmetric form is symmetric. -/
lemma Mg_isSymm {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) (X : Fin (r + 1) → Sp d) :
    (Mg B X).IsSymm := by
  refine Matrix.IsSymm.ext fun j k => ?_
  simp only [Mg, Matrix.of_apply]
  rw [inner_mulVecE_comm hB, real_inner_comm]


/-- The `r + 1` forms of the radial map: `|v|²` followed by the `vᵀ Mᵢ v`. -/
noncomputable def Ms (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d) :
    Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.vecCons 1 fun i => Mg (A i) X

/-- All forms of the radial map are symmetric. -/
lemma Ms_isSymm {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsSymm)
    (X : Fin (r + 1) → Sp d) (k : Fin (r + 1)) : (Ms A X k).IsSymm := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [Ms]
  · simpa [Ms] using Mg_isSymm (hA i) X

/-- The radial map `Φ(v) = (|v|², vᵀ M₁ v, …, vᵀ M_r v)` on `ℝ^{r+1}`. -/
noncomputable def F (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d)
    (v : Sp (r + 1)) : Sp (r + 1) :=
  WithLp.toLp 2 fun k => qf (Ms A X k) v

/-- The Jacobian matrix of `Φ`: row `k` is `2 Mₖ v`. -/
noncomputable def Jm (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d)
    (v : Sp (r + 1)) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun k j => 2 * mulVecE (Ms A X k) v j

/-- The derivative of `Φ` as a continuous linear map. -/
noncomputable def D (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d)
    (v : Sp (r + 1)) : Sp (r + 1) →L[ℝ] Sp (r + 1) :=
  (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun k => (2 : ℝ) • innerSL ℝ (mulVecE (Ms A X k) v)

/-- The derivative of a quadratic form with symmetric matrix. -/
lemma hasFDerivAt_qf {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (v : Sp n) :
    HasFDerivAt (qf B) ((2 : ℝ) • innerSL ℝ (mulVecE B v)) v := by
  have hL : (fun x : Sp n => mulVecE B x) = Matrix.toEuclideanCLM (𝕜 := ℝ) B := by
    funext x; rfl
  have h := (hasFDerivAt_id (𝕜 := ℝ) v).inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) B).hasFDerivAt
  have hq : qf B = fun x => ⟪id x, Matrix.toEuclideanCLM (𝕜 := ℝ) B x⟫ := by
    funext x; rw [qf_eq_inner, ← hL]; rfl
  rw [hq]
  refine h.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, id, ContinuousLinearMap.coe_id',
    smul_eq_mul]
  rw [← hL]
  simp only
  rw [inner_mulVecE_comm hB, real_inner_comm w]
  ring

/-- The derivative of the radial map `Φ`. -/
lemma hasFDerivAt_F {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsSymm)
    (X : Fin (r + 1) → Sp d) (v : Sp (r + 1)) : HasFDerivAt (F A X) (D A X v) v := by
  have h : HasFDerivAt (fun x k => qf (Ms A X k) x)
      (ContinuousLinearMap.pi fun k => (2 : ℝ) • innerSL ℝ (mulVecE (Ms A X k) v)) v :=
    hasFDerivAt_pi.2 fun k => hasFDerivAt_qf (Ms_isSymm hA X k) v
  exact (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp v h

/-- The determinant of `DΦ(v)` is the determinant of the Jacobian matrix `Jm`. -/
lemma det_D (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d) (v : Sp (r + 1)) :
    (D A X v).det = (Jm A X v).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun _ ℝ).toBasis]
  congr 1
  ext k j
  simp [LinearMap.toMatrix_apply, D, Jm, EuclideanSpace.inner_single_right]

/-- `fderiv Φ = D`. -/
lemma fderiv_F {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsSymm)
    (X : Fin (r + 1) → Sp d) (v : Sp (r + 1)) : fderiv ℝ (F A X) v = D A X v :=
  (hasFDerivAt_F hA X v).fderiv


/-! ### Rotating the Gaussian frame -/

/-- Mixing the frame `X` by a linear map `O` of the parameter space:
`(T_O X)ₖ = x(O eₖ)`, so that `x_{T_O X}(v) = x_X(O v)`. -/
noncomputable def T (O : Sp (r + 1) →ₗ[ℝ] Sp (r + 1)) (X : Fin (r + 1) → Sp d) :
    Fin (r + 1) → Sp d :=
  fun k => comb X (O (EuclideanSpace.single k 1))

/-- `x(v)` is linear in `v`. -/
lemma comb_sum {ι : Type*} (X : Fin (r + 1) → Sp d) (s : Finset ι) (c : ι → ℝ)
    (w : ι → Sp (r + 1)) : comb X (∑ k ∈ s, c k • w k) = ∑ k ∈ s, c k • comb X (w k) := by
  simp only [comb, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- Expansion of a vector in the standard basis. -/
lemma eq_sum_single (v : Sp (r + 1)) : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

/-- `x_{T_O X}(v) = x_X(O v)`. -/
lemma comb_T (O : Sp (r + 1) →ₗ[ℝ] Sp (r + 1)) (X : Fin (r + 1) → Sp d) (v : Sp (r + 1)) :
    comb (T O X) v = comb X (O v) := by
  conv_rhs => rw [eq_sum_single v, map_sum]
  simp_rw [map_smul]
  rw [comb_sum]
  rfl

/-- Mixing the frame by an isometry `O` turns `Φ` into `Φ ∘ O`. -/
lemma F_T (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (O : Sp (r + 1) ≃ₗᵢ[ℝ] Sp (r + 1))
    (X : Fin (r + 1) → Sp d) : F A (T O.toLinearEquiv.toLinearMap X) = F A X ∘ O := by
  funext v
  simp only [F, Function.comp_apply]
  congr 1
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [Ms, qf_one]
  · simp only [Ms, Matrix.cons_val_succ, qf_Mg, comb_T]
    rfl

/-- Mixing the frame by an isometry rotates the Jacobian determinant. -/
lemma abs_det_Jm_T {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsSymm)
    (O : Sp (r + 1) ≃ₗᵢ[ℝ] Sp (r + 1)) (X : Fin (r + 1) → Sp d) (v : Sp (r + 1)) :
    |(Jm A (T O.toLinearEquiv.toLinearMap X) v).det| = |(Jm A X (O v)).det| := by
  have h1 : HasFDerivAt (F A X ∘ O) ((D A X (O v)).comp (O : Sp (r + 1) →L[ℝ] Sp (r + 1))) v :=
    (hasFDerivAt_F hA X (O v)).comp v
      (O : Sp (r + 1) →L[ℝ] Sp (r + 1)).hasFDerivAt
  rw [← F_T] at h1
  have h2 := (hasFDerivAt_F hA (T O.toLinearEquiv.toLinearMap X) v).unique h1
  rw [← det_D, ← det_D, h2]
  have hO : |LinearMap.det (O.toLinearIsometry.toLinearMap)| = 1 := by
    have := O.toLinearIsometry.normDet_eq_one
    rwa [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at this
  simp only [ContinuousLinearMap.det]
  rw [show (((D A X (O v)).comp (O : Sp (r + 1) →L[ℝ] Sp (r + 1)) :
      Sp (r + 1) →L[ℝ] Sp (r + 1)) : Sp (r + 1) →ₗ[ℝ] Sp (r + 1)) =
      (D A X (O v) : Sp (r + 1) →ₗ[ℝ] Sp (r + 1)).comp O.toLinearIsometry.toLinearMap from rfl,
    LinearMap.det_comp, abs_mul, hO, mul_one]


/-- Columns of an isometry are orthonormal: `∑ⱼ (O eₖ)ⱼ (O eₗ)ⱼ = δₖₗ`. -/
lemma sum_col_mul_col (O : Sp (r + 1) ≃ₗᵢ[ℝ] Sp (r + 1)) (k l : Fin (r + 1)) :
    ∑ j, O (EuclideanSpace.single k 1) j * O (EuclideanSpace.single l 1) j =
      if k = l then 1 else 0 := by
  rw [← inner_eq_sum, O.inner_map_map, EuclideanSpace.inner_single_left]
  simp

/-- Mixing by the transpose of an isometry preserves the `ℓ²` sum of squared norms. -/
lemma sum_norm_sq_mix (O : Sp (r + 1) ≃ₗᵢ[ℝ] Sp (r + 1)) (t : Fin (r + 1) → Sp d) :
    ∑ j, ‖∑ k, O (EuclideanSpace.single k 1) j • t k‖ ^ 2 = ∑ k, ‖t k‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  calc ∑ j, ∑ k, ∑ l, O (EuclideanSpace.single k 1) j * (O (EuclideanSpace.single l 1) j *
        ⟪t k, t l⟫)
      = ∑ k, ∑ l, (∑ j, O (EuclideanSpace.single k 1) j * O (EuclideanSpace.single l 1) j) *
          ⟪t k, t l⟫ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ k, ⟪t k, t k⟫ := by
        simp_rw [sum_col_mul_col]
        simp

/-- Unfolding `T`. -/
lemma T_apply (O : Sp (r + 1) →ₗ[ℝ] Sp (r + 1)) (X : Fin (r + 1) → Sp d) (k : Fin (r + 1)) :
    T O X k = ∑ j, O (EuclideanSpace.single k 1) j • X j := rfl

/-- Mixing the frame is measurable (it is linear). -/
lemma measurable_T (O : Sp (r + 1) →ₗ[ℝ] Sp (r + 1)) : Measurable (T (d := d) O) := by
  have : Continuous (T (d := d) O) := by
    have h : T (d := d) O = fun X k => ∑ j, O (EuclideanSpace.single k 1) j • X j := rfl
    rw [h]
    fun_prop
  exact this.measurable

/-- **Rotation invariance** of `r + 1` iid standard Gaussian vectors under mixing by an isometry. -/
lemma map_T_gaussian (O : Sp (r + 1) ≃ₗᵢ[ℝ] Sp (r + 1)) :
    (Measure.pi fun _ : Fin (r + 1) => γ d).map (T O.toLinearEquiv.toLinearMap) =
      Measure.pi fun _ : Fin (r + 1) => γ d := by
  have hT := measurable_T (d := d) O.toLinearEquiv.toLinearMap
  refine (charFun_eq_pi_iff).1 fun t => ?_
  let s : PiLp 2 (fun _ : Fin (r + 1) => Sp d) :=
    WithLp.toLp 2 fun j => ∑ k, O (EuclideanSpace.single k 1) j • t k
  have key : ∀ X : Fin (r + 1) → Sp d,
      ⟪WithLp.toLp 2 (T O.toLinearEquiv.toLinearMap X), t⟫ = ⟪WithLp.toLp 2 X, s⟫ := by
    intro X
    simp only [PiLp.inner_apply, s, T_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [Finset.sum_comm]
    rfl
  have hmeas : Measurable (WithLp.toLp 2 : (Fin (r + 1) → Sp d) → PiLp 2 _) :=
    (MeasurableEquiv.toLp 2 _).measurable
  rw [Measure.map_map hmeas hT, charFun_apply, integral_map (hmeas.comp hT).aemeasurable
    (by fun_prop)]
  simp_rw [Function.comp_apply, key]
  have h2 : charFun ((Measure.pi fun _ : Fin (r + 1) => γ d).map (WithLp.toLp 2)) s =
      ∫ X, Complex.exp (⟪WithLp.toLp 2 X, s⟫ * Complex.I) ∂(Measure.pi fun _ => γ d) := by
    rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  rw [← h2, charFun_pi]
  simp only [ProbabilityTheory.charFun_stdGaussian, s]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  apply congrArg Complex.exp
  have h := sum_norm_sq_mix O (fun k => t k)
  have hc : (∑ j, (‖∑ k, O (EuclideanSpace.single k 1) j • t k‖ : ℂ) ^ 2) =
      ∑ k, (‖t k‖ : ℂ) ^ 2 := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, h]
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_neg_distrib, hc]


/-! ### The integrand and its value on the first axis -/

/-- The target window: `z₀ ∈ [1, 2]` and `|zᵢ₊₁ - z₀ bᵢ| ≤ z₀ h`. -/
def Sset (b : Fin r → ℝ) (h : ℝ) : Set (Sp (r + 1)) :=
  {z | 1 ≤ z 0 ∧ z 0 ≤ 2 ∧ ∀ i, |z i.succ - z 0 * b i| ≤ z 0 * h}

/-- The integrand `|det DΦ_X(v)| · 1{Φ_X(v) ∈ window}`. -/
noncomputable def G (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (b : Fin r → ℝ) (h : ℝ)
    (X : Fin (r + 1) → Sp d) (v : Sp (r + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal |(Jm A X v).det| * (Sset b h).indicator 1 (F A X v)

lemma G_T {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsSymm) (b : Fin r → ℝ)
    (h : ℝ) (O : Sp (r + 1) ≃ₗᵢ[ℝ] Sp (r + 1)) (X : Fin (r + 1) → Sp d) (v : Sp (r + 1)) :
    G A b h (T O.toLinearEquiv.toLinearMap X) v = G A b h X (O v) := by
  rw [G, G, abs_det_Jm_T hA, F_T]
  rfl

/-- The target window is closed. -/
lemma isClosed_Sset (b : Fin r → ℝ) (h : ℝ) : IsClosed (Sset b h) := by
  have h0 : Continuous fun z : Sp (r + 1) => z 0 := by fun_prop
  show IsClosed ({z : Sp (r + 1) | 1 ≤ z 0} ∩ ({z | z 0 ≤ 2} ∩
    {z | ∀ i, |z i.succ - z 0 * b i| ≤ z 0 * h}))
  refine (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter ?_)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)

/-- `(X, v) ↦ x(v)` is continuous. -/
lemma continuous_comb : Continuous fun p : (Fin (r + 1) → Sp d) × Sp (r + 1) => comb p.1 p.2 := by
  unfold comb
  fun_prop

/-- `x ↦ A x` is continuous. -/
lemma continuous_mulVecE (B : Matrix (Fin d) (Fin d) ℝ) : Continuous (mulVecE B) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) B).continuous

/-- Quadratic forms are continuous. -/
lemma continuous_qf (B : Matrix (Fin d) (Fin d) ℝ) : Continuous (qf B) := by
  have : qf B = fun x => ⟪x, mulVecE B x⟫ := funext (qf_eq_inner B)
  rw [this]
  have := continuous_mulVecE B
  fun_prop

/-- The Jacobian matrix is jointly continuous in the frame and the parameter. -/
lemma continuous_Jm (A : Fin r → Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun p : (Fin (r + 1) → Sp d) × Sp (r + 1) => Jm A p.1 p.2 := by
  refine continuous_pi fun k => continuous_pi fun j => ?_
  simp only [Jm, Matrix.of_apply]
  refine Continuous.mul continuous_const ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [Ms, Matrix.cons_val_zero, mulVecE_one]
    fun_prop
  · simp only [Ms, Matrix.cons_val_succ, mulVecE_Mg_apply]
    have h1 := (continuous_mulVecE (A i)).comp (continuous_comb (r := r) (d := d))
    have h2 : Continuous fun p : (Fin (r + 1) → Sp d) × Sp (r + 1) => p.1 j := by fun_prop
    exact h2.inner h1

/-- The radial map is jointly continuous in the frame and the parameter. -/
lemma continuous_F (A : Fin r → Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun p : (Fin (r + 1) → Sp d) × Sp (r + 1) => F A p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [Ms, Matrix.cons_val_zero]
    exact (continuous_qf 1).comp continuous_snd
  · simp only [Ms, Matrix.cons_val_succ, qf_Mg]
    exact (continuous_qf (A i)).comp (continuous_comb (r := r) (d := d))

/-- Joint measurability of the integrand. -/
lemma measurable_G (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (b : Fin r → ℝ) (h : ℝ) :
    Measurable fun p : (Fin (r + 1) → Sp d) × Sp (r + 1) => G A b h p.1 p.2 := by
  refine Measurable.mul ?_ ?_
  · exact ENNReal.measurable_ofReal.comp
      ((continuous_Jm A).matrix_det.abs.measurable)
  · exact (measurable_one.indicator (isClosed_Sset b h).measurableSet).comp
      (continuous_F A).measurable


/-- Measurability of the integrand in the Gaussian frame for a fixed parameter. -/
lemma measurable_G_left (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (b : Fin r → ℝ) (h : ℝ)
    (v : Sp (r + 1)) : Measurable fun X : Fin (r + 1) → Sp d => G A b h X v := by
  have h1 : Continuous fun X : Fin (r + 1) → Sp d => (X, v) :=
    continuous_id.prodMk continuous_const
  refine Measurable.mul ?_ ?_
  · exact ENNReal.measurable_ofReal.comp
      (((continuous_Jm A).comp h1).matrix_det.abs.measurable)
  · exact (measurable_one.indicator (isClosed_Sset b h).measurableSet).comp
      ((continuous_F A).comp h1).measurable

/-- The expectation of the integrand is invariant under rotating the parameter. -/
lemma lintegral_G_rot {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsSymm)
    (b : Fin r → ℝ) (h : ℝ) (O : Sp (r + 1) ≃ₗᵢ[ℝ] Sp (r + 1)) (v : Sp (r + 1)) :
    ∫⁻ X, G A b h X v ∂(Measure.pi fun _ : Fin (r + 1) => γ d) =
      ∫⁻ X, G A b h X (O v) ∂(Measure.pi fun _ : Fin (r + 1) => γ d) := by
  have hm := measurable_G_left A b h v
  have hfun : (fun X => G A b h X (O v)) = fun X => G A b h (T O.toLinearEquiv.toLinearMap X) v :=
    funext fun X => (G_T hA b h O X v).symm
  rw [hfun, ← lintegral_map hm (measurable_T _), map_T_gaussian]

/-- The unit vector `e₀`. -/
noncomputable abbrev e0 : Sp (r + 1) := EuclideanSpace.single 0 1

/-- Every vector is rotated onto the first axis by some isometry. -/
lemma exists_iso_to_axis (v : Sp (r + 1)) :
    ∃ O : Sp (r + 1) ≃ₗᵢ[ℝ] Sp (r + 1), O v = ‖v‖ • (e0 : Sp (r + 1)) := by
  refine ⟨(ℝ ∙ (v - ‖v‖ • (e0 : Sp (r + 1))))ᗮ.reflection, Submodule.reflection_sub ?_⟩
  simp [norm_smul]

/-- `A (c x) = c A x`. -/
lemma mulVecE_smul (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : Sp d) :
    mulVecE B (c • x) = c • mulVecE B x := by
  ext j
  simp only [mulVecE_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- On the first axis, `x(ρ e₀) = ρ X₀`. -/
lemma comb_axis (X : Fin (r + 1) → Sp d) (ρ : ℝ) : comb X (ρ • e0) = ρ • X 0 := by
  simp [comb]

/-- `x(e₀) = X₀`. -/
lemma comb_e0 (X : Fin (r + 1) → Sp d) : comb X e0 = X 0 := by
  simpa using comb_axis X 1

/-- The test matrix `(⟪Aᵢ X₀, Xₖ₊₁⟫)ᵢₖ` of `gauss_det_expect`. -/
noncomputable def N (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i k => ⟪mulVecE (A i) (X 0), X k.succ⟫

/-- On the first axis, `|det DΦ(ρ e₀)| = (2ρ)^{r+1} |det N|`. -/
lemma abs_det_Jm_axis (A : Fin r → Matrix (Fin d) (Fin d) ℝ)
    (X : Fin (r + 1) → Sp d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |(Jm A X (ρ • e0)).det| = (2 * ρ) ^ (r + 1) * |(N A X).det| := by
  have hsub : (Jm A X (ρ • e0)).submatrix Fin.succ (Fin.succAbove 0) = (2 * ρ) • N A X := by
    ext i k
    simp only [Fin.succAbove_zero, Matrix.submatrix_apply, Jm, Matrix.of_apply, Ms,
      Matrix.cons_val_succ, mulVecE_smul, PiLp.smul_apply, mulVecE_Mg_apply, comb_e0, N,
      Matrix.smul_apply, smul_eq_mul]
    rw [real_inner_comm (X k.succ)]
    ring
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : ∀ j : Fin r, Jm A X (ρ • e0) 0 j.succ = 0 := by
    intro j
    simp [Jm, Ms, Fin.succ_ne_zero]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hsub, Matrix.det_smul,
    Fintype.card_fin]
  simp [Jm, Ms, abs_mul, abs_of_nonneg hρ, pow_succ]
  ring


/-- The window of the statement. -/
def Wset (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (b : Fin r → ℝ) (h : ℝ) : Set (Sp d) :=
  {x | ∀ i, |qf (A i) x - b i| ≤ h}

/-- The window of the statement is closed. -/
lemma isClosed_Wset (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (b : Fin r → ℝ) (h : ℝ) :
    IsClosed (Wset A b h) := by
  simp only [Wset, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le
    ((continuous_qf (A i)).sub continuous_const).abs continuous_const

/-- First coordinate of `Φ(ρ e₀)`. -/
lemma F_axis_zero (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d) (ρ : ℝ) :
    F A X (ρ • e0) 0 = ρ ^ 2 := by
  simp [F, Ms, qf_one, norm_smul, sq_abs]

/-- Other coordinates of `Φ(ρ e₀)`. -/
lemma F_axis_succ (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d) (ρ : ℝ)
    (i : Fin r) : F A X (ρ • e0) i.succ = ρ ^ 2 * qf (A i) (X 0) := by
  simp [F, Ms, qf_Mg, qf_smul, comb_e0]

/-- On the first axis, at radius `ρ ∈ [1, √2]`, the window of `Φ` is the window of the
statement at `X₀`. -/
lemma indicator_F_axis (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (b : Fin r → ℝ) (h : ℝ)
    (X : Fin (r + 1) → Sp d) {ρ : ℝ} (h1 : 1 ≤ ρ ^ 2) (h2 : ρ ^ 2 ≤ 2) :
    (Sset b h).indicator (1 : Sp (r + 1) → ℝ≥0∞) (F A X (ρ • e0)) =
      (Wset A b h).indicator 1 (X 0) := by
  have hpos : 0 < ρ ^ 2 := by linarith
  have hiff : F A X (ρ • e0) ∈ Sset b h ↔ X 0 ∈ Wset A b h := by
    simp only [Sset, Wset, Set.mem_ofPred_eq, F_axis_zero, F_axis_succ]
    refine ⟨fun ⟨_, _, H⟩ i => ?_, fun H => ⟨h1, h2, fun i => ?_⟩⟩
    · have := H i
      rw [← mul_sub, abs_mul, abs_of_pos hpos] at this
      exact le_of_mul_le_mul_left this hpos
    · rw [← mul_sub, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left (H i) hpos.le
  by_cases hm : X 0 ∈ Wset A b h
  · rw [Set.indicator_of_mem (hiff.2 hm), Set.indicator_of_mem hm]
    rfl
  · rw [Set.indicator_of_notMem (fun h' => hm (hiff.1 h')), Set.indicator_of_notMem hm]

/-- The integrand on the first axis dominates `|det N| · 1{X₀ ∈ window}`. -/
lemma G_axis_ge (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (b : Fin r → ℝ) (h : ℝ)
    (X : Fin (r + 1) → Sp d) {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : 1 ≤ ρ ^ 2) (h2 : ρ ^ 2 ≤ 2) :
    ENNReal.ofReal |(N A X).det| * (Wset A b h).indicator 1 (X 0) ≤ G A b h X (ρ • e0) := by
  rw [G, indicator_F_axis A b h X h1 h2, abs_det_Jm_axis A X hρ]
  gcongr
  have hρ1 : 1 ≤ ρ := by nlinarith
  have : (1 : ℝ) ≤ (2 * ρ) ^ (r + 1) := one_le_pow₀ (by linarith)
  calc |(N A X).det| = 1 * |(N A X).det| := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right this (abs_nonneg _)


/-- The Gaussian expectation over the frame `X₁…X_r` of `|det N|` (with `gauss_det_expect`). -/
lemma lintegral_N_ge {c : ℝ} (hc : 0 < c)
    (hcd : ∀ (d : ℕ) (g : Fin r → Sp d), ∫ ξ, |Matrix.det (Matrix.of fun i k => ⟪g i, ξ k⟫)|
      ∂(Measure.pi fun _ : Fin r => γ d) = c * gramVol g)
    (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (b : Fin r → ℝ) (h : ℝ) :
    ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (gramVol fun i => mulVecE (A i) x) *
        (Wset A b h).indicator 1 x ∂(γ d) ≤
      ∫⁻ X, ENNReal.ofReal |(N A X).det| * (Wset A b h).indicator 1 (X 0)
        ∂(Measure.pi fun _ : Fin (r + 1) => γ d) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Sp d) 0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => γ d) 0
  let M : Sp d × (Fin r → Sp d) → Matrix (Fin r) (Fin r) ℝ :=
    fun p => Matrix.of fun i k => ⟪mulVecE (A i) p.1, p.2 k⟫
  let f : Sp d × (Fin r → Sp d) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal |(M p).det| * (Wset A b h).indicator 1 p.1
  have hMc : Continuous M := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    exact ((continuous_mulVecE (A i)).comp continuous_fst).inner
      ((continuous_apply k).comp continuous_snd)
  have hWm : Measurable ((Wset A b h).indicator (1 : Sp d → ℝ≥0∞)) :=
    measurable_one.indicator (isClosed_Wset A b h).measurableSet
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp hMc.matrix_det.abs.measurable).mul (hWm.comp measurable_fst)
  have hfe : ∀ X, f (e X) = ENNReal.ofReal |(N A X).det| * (Wset A b h).indicator 1 (X 0) := by
    intro X
    simp [f, M, e, N, Fin.tail]
  simp_rw [← hfe]
  rw [hmp.lintegral_comp_emb e.measurableEmbedding f, lintegral_prod _ hf.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  simp only [f]
  have hm : Measurable fun y : Fin r → Sp d => ENNReal.ofReal |(M (x, y)).det| :=
    ENNReal.measurable_ofReal.comp
      (hMc.comp (continuous_const.prodMk continuous_id)).matrix_det.abs.measurable
  rw [lintegral_mul_const _ hm, ← mul_assoc]
  gcongr
  rw [← ENNReal.ofReal_mul hc.le, ← hcd d (fun i => mulVecE (A i) x)]
  calc ENNReal.ofReal (∫ ξ, |Matrix.det (Matrix.of fun i k => ⟪mulVecE (A i) x, ξ k⟫)|
          ∂(Measure.pi fun _ : Fin r => γ d))
      ≤ ‖∫ ξ, |Matrix.det (Matrix.of fun i k => ⟪mulVecE (A i) x, ξ k⟫)|
          ∂(Measure.pi fun _ : Fin r => γ d)‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ _ := eNorm_integral_le_lintegral_eNorm _
    _ = _ := by
        refine lintegral_congr fun ξ => ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_abs]


/-! ### The area formula for a fixed frame -/

/-- The family `(u, M₁ u, …, M_r u)` of `sphere_fiber_card` is `(Mₖ u)ₖ`. -/
lemma vecCons_eq_Ms (A : Fin r → Matrix (Fin d) (Fin d) ℝ) (X : Fin (r + 1) → Sp d)
    (u : Sp (r + 1)) :
    Matrix.vecCons u (fun i => mulVecE (Mg (A i) X) u) = fun k => mulVecE (Ms A X k) u := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [Ms]

/-- **Fibre count.** Over a point `z` with `z₀ > 0`, the regular points of `Φ` are at most `N(r)`:
scaling by `z₀^{-1/2}` maps them injectively to nonsingular solutions on the unit sphere. -/
lemma encard_fiber_le {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsSymm) {Nn : ℕ}
    (hN : ∀ M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, (∀ i, (M i).IsSymm) →
      ∀ y : Fin r → ℝ, {u : Sp (r + 1) | ‖u‖ = 1 ∧ (∀ i, qf (M i) u = y i) ∧
        LinearIndependent ℝ (Matrix.vecCons u (fun i => mulVecE (M i) u))}.encard ≤ Nn)
    (X : Fin (r + 1) → Sp d) {z : Sp (r + 1)} (hz : 0 < z 0) :
    ({v | (Jm A X v).det ≠ 0} ∩ F A X ⁻¹' {z}).encard ≤ Nn := by
  set a := Real.sqrt (z 0)
  have ha : 0 < a := Real.sqrt_pos.2 hz
  have ha2 : a ^ 2 = z 0 := Real.sq_sqrt hz.le
  refine le_trans ?_ (hN (fun i => Mg (A i) X) (fun i => Mg_isSymm (hA i) X)
    (fun i => z i.succ / z 0))
  have hinj : Set.InjOn (fun v : Sp (r + 1) => a⁻¹ • v)
      ({v | (Jm A X v).det ≠ 0} ∩ F A X ⁻¹' {z}) :=
    fun v _ w _ hvw => smul_right_injective _ (inv_ne_zero ha.ne') hvw
  rw [← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨v, ⟨hdet, hv⟩, rfl⟩
  have hFv : ∀ k, qf (Ms A X k) v = z k := fun k => by
    have hv' : F A X v = z := hv
    rw [← hv']
    rfl
  have hnorm : ‖v‖ = a := by
    have h0 := hFv 0
    simp only [Ms, Matrix.cons_val_zero, qf_one] at h0
    simp only [a, ← h0, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ha, hnorm, inv_mul_cancel₀ ha.ne']
  · have hi := hFv i.succ
    simp only [Ms, Matrix.cons_val_succ] at hi
    rw [qf_smul, hi, inv_pow, ha2]
    field_simp
  · have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
    have hli2 := (hli.map' (WithLp.linearEquiv 2 ℝ (Fin (r + 1) → ℝ)).symm.toLinearMap
      (LinearEquiv.ker _)).units_smul (fun _ => Units.mk0 ((2 * a)⁻¹) (by positivity))
    rw [vecCons_eq_Ms]
    convert hli2 using 1
    funext k
    show mulVecE (Ms A X k) (a⁻¹ • v) = ((2 * a)⁻¹ : ℝ) • WithLp.toLp 2 ((Jm A X v).row k)
    ext j
    simp only [mulVecE_smul, PiLp.smul_apply, smul_eq_mul, Matrix.row, Jm, Matrix.of_apply,
]
    field_simp


/-- **Area formula for a fixed frame.** `∫ |det DΦ| 1{Φ ∈ window} dv ≤ N(r) · |window|`. -/
lemma lintegral_G_le {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsSymm) {Nn : ℕ}
    (hN : ∀ M : Fin r → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, (∀ i, (M i).IsSymm) →
      ∀ y : Fin r → ℝ, {u : Sp (r + 1) | ‖u‖ = 1 ∧ (∀ i, qf (M i) u = y i) ∧
        LinearIndependent ℝ (Matrix.vecCons u (fun i => mulVecE (M i) u))}.encard ≤ Nn)
    (X : Fin (r + 1) → Sp d) (b : Fin r → ℝ) (h : ℝ) :
    ∫⁻ v, G A b h X v ≤ Nn * ∫⁻ z, (Sset b h).indicator 1 z := by
  obtain ⟨s, hs_def⟩ : ∃ s : Set (Sp (r + 1)), s = {v | (Jm A X v).det ≠ 0} := ⟨_, rfl⟩
  have h1 : Continuous fun v : Sp (r + 1) => (X, v) := by fun_prop
  have hJc' := (continuous_Jm A).comp h1
  have hJc : Continuous fun v => Jm A X v := hJc'
  have hs : MeasurableSet s := by
    rw [hs_def]
    exact (isOpen_compl_singleton.preimage hJc.matrix_det).measurableSet
  have hfc' := (continuous_F A).comp h1
  have hfc : Continuous (F A X) := hfc'
  have hφ : Measurable ((Sset b h).indicator (1 : Sp (r + 1) → ℝ≥0∞)) :=
    measurable_one.indicator (isClosed_Sset b h).measurableSet
  have hdm : Measurable fun v => ENNReal.ofReal |(Jm A X v).det| :=
    ENNReal.measurable_ofReal.comp hJc.matrix_det.abs.measurable
  have hdens : (fun v => ENNReal.ofReal |(fderiv ℝ (F A X) v).det|) =
      fun v => ENNReal.ofReal |(Jm A X v).det| := by
    funext v
    rw [fderiv_F hA, det_D]
  have hsupp : Function.support (fun v => G A b h X v) ⊆ s := by
    intro v hv
    by_contra hvs
    apply hv
    simp only [hs_def, Set.mem_ofPred_eq, not_not] at hvs
    simp [G, hvs]
  calc ∫⁻ v, G A b h X v = ∫⁻ v in s, G A b h X v := (setLIntegral_eq_of_support_subset hsupp).symm
    _ = ∫⁻ v, (Sset b h).indicator 1 (F A X v) ∂((volume.restrict s).withDensity
          fun v => ENNReal.ofReal |(fderiv ℝ (F A X) v).det|) := by
        have hm2 : Measurable fun v => (Sset b h).indicator 1 (F A X v) :=
          hφ.comp hfc.measurable
        rw [hdens, lintegral_withDensity_eq_lintegral_mul _ hdm hm2]
        rfl
    _ = ∫⁻ z, (Sset b h).indicator 1 z ∂(((volume.restrict s).withDensity
          fun v => ENNReal.ofReal |(fderiv ℝ (F A X) v).det|).map (F A X)) :=
        (lintegral_map hφ hfc.measurable).symm
    _ = ∫⁻ z, (Sset b h).indicator 1 z ∂(volume.withDensity
          fun y => ((s ∩ F A X ⁻¹' {y}).encard : ℝ≥0∞)) := by
        rw [TauCeti.map_withDensity_abs_det_fderiv_eq_withDensity_encard hs hfc.measurable
          (fun x _ => (hasFDerivAt_F hA X x).differentiableAt)
          (fun x hx => by rw [fderiv_F hA, det_D]; rw [hs_def] at hx; exact hx)]
    _ = ∫⁻ z, ((s ∩ F A X ⁻¹' {z}).encard : ℝ≥0∞) * (Sset b h).indicator 1 z :=
        lintegral_withDensity_eq_lintegral_mul _
          (TauCeti.measurable_encard_inter_preimage_singleton hs
            (fun x _ => (hasFDerivAt_F hA X x).differentiableAt)
            (fun x hx => by rw [fderiv_F hA, det_D]; rw [hs_def] at hx; exact hx)) hφ
    _ ≤ ∫⁻ z, (Nn : ℝ≥0∞) * (Sset b h).indicator 1 z := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ Sset b h
        · gcongr
          have h1 := encard_fiber_le hA hN X (lt_of_lt_of_le one_pos hz.1)
          rw [← hs_def] at h1
          rw [← ENat.toENNReal_coe]
          exact ENat.toENNReal_le.2 h1
        · simp [Set.indicator_of_notMem hz]
    _ = Nn * ∫⁻ z, (Sset b h).indicator 1 z := lintegral_const_mul _ hφ


/-- The window `{z₀ ∈ [1, 2], |zᵢ₊₁ - z₀ bᵢ| ≤ z₀ h}` has volume at most `(4h)ʳ`. -/
lemma volume_Sset_le (b : Fin r → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    volume (Sset b h) ≤ ENNReal.ofReal ((4 * h) ^ r) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0
  let P : Set (ℝ × (Fin r → ℝ)) := {p | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ ∀ i, |p.2 i - p.1 * b i| ≤ p.1 * h}
  have hPc : IsClosed P := by
    simp only [P, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)))
  have hpre : (WithLp.toLp 2 : (Fin (r + 1) → ℝ) → Sp (r + 1)) ⁻¹' Sset b h = e ⁻¹' P := by
    ext z
    simp [Sset, P, e, Fin.tail]
  have hS : MeasurableSet (Sset b h) := (isClosed_Sset b h).measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin (r + 1))).measure_preimage hS.nullMeasurableSet, hpre,
    (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).measure_preimage
      hPc.measurableSet.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_apply hPc.measurableSet]
  calc ∫⁻ x, volume (Prod.mk x ⁻¹' P)
      ≤ ∫⁻ x, (Set.Icc (1 : ℝ) 2).indicator (fun _ => ENNReal.ofReal ((4 * h) ^ r)) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
        · rw [Set.indicator_of_mem hx]
          calc volume (Prod.mk x ⁻¹' P)
              ≤ volume (Set.univ.pi fun i => Set.Icc (x * b i - 2 * h) (x * b i + 2 * h)) := by
                refine measure_mono fun y hy => ?_
                simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
                intro i
                have hy' := (hy.2.2 i)
                have hxh : x * h ≤ 2 * h := by nlinarith [hx.2]
                constructor <;> linarith [abs_le.1 hy']
            _ = ENNReal.ofReal ((4 * h) ^ r) := by
                rw [volume_pi_pi]
                simp only [Real.volume_Icc]
                have : ∀ i : Fin r, x * b i + 2 * h - (x * b i - 2 * h) = 4 * h := fun i => by ring
                simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                rw [ENNReal.ofReal_pow (by linarith)]
        · rw [Set.indicator_of_notMem hx]
          have : Prod.mk x ⁻¹' P = ∅ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            exact fun hy => hx ⟨hy.1, hy.2.1⟩
          rw [this, measure_empty]
    _ = ENNReal.ofReal ((4 * h) ^ r) := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
        norm_num


/-- The shell `1 < |v|² < 2` in the parameter space. -/
def shell (r : ℕ) : Set (Sp (r + 1)) := {v | 1 < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 < 2}

/-- The shell is open. -/
lemma isOpen_shell (r : ℕ) : IsOpen (shell r) := by
  show IsOpen ({v : Sp (r + 1) | 1 < ‖v‖ ^ 2} ∩ {v | ‖v‖ ^ 2 < 2})
  exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)

/-- The shell has positive volume. -/
lemma volume_shell_pos (r : ℕ) : 0 < volume (shell r) := by
  refine (isOpen_shell r).measure_pos volume ⟨(6 / 5 : ℝ) • e0, ?_⟩
  simp only [shell, Set.mem_ofPred_eq, norm_smul]
  simp
  norm_num

/-- The shell has finite volume. -/
lemma volume_shell_lt_top (r : ℕ) : volume (shell r) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono fun v hv => ?_) (measure_closedBall_lt_top (x := 0) (r := 2))
  simp only [Metric.mem_closedBall, dist_zero_right]
  nlinarith [hv.2, norm_nonneg v]

/-- **Lower bound.** On the shell, the frame expectation of the integrand dominates
`c · E[Vol · 1{window}]`. -/
lemma lintegral_G_shell_ge {A : Fin r → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsSymm)
    {c : ℝ} (hc : 0 < c)
    (hcd : ∀ (d : ℕ) (g : Fin r → Sp d), ∫ ξ, |Matrix.det (Matrix.of fun i k => ⟪g i, ξ k⟫)|
      ∂(Measure.pi fun _ : Fin r => γ d) = c * gramVol g)
    (b : Fin r → ℝ) (h : ℝ) {v : Sp (r + 1)} (hv : v ∈ shell r) :
    ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (gramVol fun i => mulVecE (A i) x) *
        (Wset A b h).indicator 1 x ∂(γ d) ≤
      ∫⁻ X, G A b h X v ∂(Measure.pi fun _ : Fin (r + 1) => γ d) := by
  obtain ⟨O, hO⟩ := exists_iso_to_axis v
  rw [lintegral_G_rot hA b h O v, hO]
  refine (lintegral_N_ge hc hcd A b h).trans (lintegral_mono fun X => ?_)
  exact G_axis_ge A b h X (norm_nonneg v) hv.1.le hv.2.le

end SmallWindow

open SmallWindow

theorem small_window (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (A : Fin r → Matrix (Fin d) (Fin d) ℝ),
    (∀ i, (A i).IsSymm) → ∀ (b : Fin r → ℝ) {h : ℝ}, 0 < h →
      ∫⁻ x, ENNReal.ofReal (gramVol (fun i => mulVecE (A i) x)) *
          Set.indicator {x : Sp d | ∀ i, |qf (A i) x - b i| ≤ h} 1 x ∂(γ d) ≤
        ENNReal.ofReal (C * h ^ r) := by
  obtain ⟨Nn, hN⟩ := sphere_fiber_card r
  obtain ⟨c, hc, hcd⟩ := gauss_det_expect r
  set κ := (volume (shell r)).toReal with hκ_def
  have hκ : 0 < κ := ENNReal.toReal_pos (volume_shell_pos r).ne' (volume_shell_lt_top r).ne
  have hK : 0 < κ * c := mul_pos hκ hc
  refine ⟨Nn * 4 ^ r / (κ * c), by positivity, fun d A hA b h hh => ?_⟩
  set E := ∫⁻ x, ENNReal.ofReal (gramVol (fun i => mulVecE (A i) x)) *
    Set.indicator {x : Sp d | ∀ i, |qf (A i) x - b i| ≤ h} 1 x ∂(γ d) with hE
  let μ := Measure.pi fun _ : Fin (r + 1) => γ d
  have hmeas := (measurable_G A b h).comp measurable_swap
  have key : ENNReal.ofReal (κ * c) * E ≤ ENNReal.ofReal (Nn * (4 * h) ^ r) := by
    calc ENNReal.ofReal (κ * c) * E
        = ∫⁻ v, (shell r).indicator (fun _ => ENNReal.ofReal c * E) v := by
          rw [lintegral_indicator_const (isOpen_shell r).measurableSet, ENNReal.ofReal_mul hκ.le,
            hκ_def, ENNReal.ofReal_toReal (volume_shell_lt_top r).ne]
          ring
      _ ≤ ∫⁻ v, ∫⁻ X, G A b h X v ∂μ := by
          refine lintegral_mono fun v => ?_
          by_cases hv : v ∈ shell r
          · rw [Set.indicator_of_mem hv]
            exact lintegral_G_shell_ge hA hc hcd b h hv
          · rw [Set.indicator_of_notMem hv]
            exact zero_le
      _ = ∫⁻ X, (∫⁻ v, G A b h X v) ∂μ := lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ X, ((Nn : ℝ≥0∞) * ∫⁻ z, (Sset b h).indicator 1 z) ∂μ :=
          lintegral_mono fun X => lintegral_G_le hA hN X b h
      _ = (Nn : ℝ≥0∞) * volume (Sset b h) := by
          rw [lintegral_const, measure_univ, mul_one,
            lintegral_indicator_one (isClosed_Sset b h).measurableSet]
      _ ≤ (Nn : ℝ≥0∞) * ENNReal.ofReal ((4 * h) ^ r) := by
          gcongr
          exact volume_Sset_le b hh.le
      _ = ENNReal.ofReal (Nn * (4 * h) ^ r) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hdiv : E ≤ ENNReal.ofReal (Nn * (4 * h) ^ r) / ENNReal.ofReal (κ * c) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hK).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact key
  rw [← ENNReal.ofReal_div_of_pos hK] at hdiv
  refine hdiv.trans (le_of_eq ?_)
  congr 1
  rw [mul_pow]
  ring

end GwExponent
