-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# Expected absolute determinant of Gaussian test directions

For fixed `g₁…g_r ∈ ℝ^d` and iid standard Gaussian `ξ₁…ξ_r ∈ ℝ^d`,
`E |det (⟪gᵢ, ξₖ⟫)| = c_r · Vol(g₁…g_r)` with `c_r = E|det Z| > 0` for an `r × r` standard
Gaussian matrix `Z`, independent of `d`.

Proof. Let `S = (⟪gᵢ, gⱼ⟫)` be the Gram matrix and `K = S^{1/2}` its positive square root, so
`K K = S` and `|det K| = √(det S) = Vol`. The projection `x ↦ (⟪gᵢ, x⟫)ᵢ` pushes the standard Gaussian
to the centred Gaussian with covariance `S` (characteristic functions), hence `ξ ↦ (⟪gᵢ, ξₖ⟫)ₖ`
has law `(N(0,S))^{⊗r}`, which is the image of `Z` (iid standard Gaussian columns) under the map
`z ↦ K z`. Thus `M` and `K Z` have the same law, `|det (K Z)| = |det K| |det Z|`, and the
constant is `c_r = E |det Z|`, which is positive because `det Z ≠ 0` on a nonempty open set that
the Gaussian charges. No orthogonalisation is needed: degenerate `g` give `K` singular and both
sides vanish.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace GwExponent

namespace GaussDet

/-- The projection `x ↦ (⟪gᵢ, x⟫)ᵢ` from the data space to `ℝ^r`. -/
noncomputable def proj {d r : ℕ} (g : Fin r → Sp d) : Sp d → Sp r :=
  fun x => WithLp.toLp 2 (fun i => inner ℝ (g i) x)

lemma continuous_proj {d r : ℕ} (g : Fin r → Sp d) : Continuous (proj g) := by
  unfold proj
  fun_prop

/-- The square matrix whose `k`-th column is the vector `z k`. -/
noncomputable def colMat {r : ℕ} (z : Fin r → Sp r) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i k => z k i

/-- The law of `(⟪gᵢ, ξ⟫)ᵢ` for standard Gaussian `ξ` is the centred Gaussian with covariance
the Gram matrix of `g`. -/
lemma map_proj_stdGaussian {d r : ℕ} (g : Fin r → Sp d) :
    (γ d).map (proj g) = multivariateGaussian 0 (Matrix.gram ℝ g) := by
  apply Measure.ext_of_charFun
  funext t
  set w : Sp d := ∑ i, t i • g i with hw
  have key : ∀ x : Sp d, inner ℝ (proj g x) t = inner ℝ x w := by
    intro x
    simp only [proj, hw, PiLp.inner_apply, inner_sum, RCLike.inner_apply, conj_trivial,
      inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hL : charFun ((γ d).map (proj g)) t = charFun (γ d) w := by
    rw [charFun_apply, integral_map (continuous_proj g).aemeasurable, charFun_apply]
    · simp only [key]
    · apply Continuous.aestronglyMeasurable
      fun_prop
  have hq : ‖w‖ ^ 2 = t ⬝ᵥ (Matrix.gram ℝ g) *ᵥ t := by
    rw [← real_inner_self_eq_norm_sq, hw]
    simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, dotProduct,
      mulVec, Matrix.gram_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (g i) (g j)]
    ring
  rw [hL, charFun_stdGaussian, charFun_multivariateGaussian (Matrix.posSemidef_gram ℝ g)]
  congr 1
  rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← hq]
  push_cast
  ring

/-- The determinant of the column matrix of `Κ z` is the determinant of `K` times that of `z`. -/
lemma colMat_sqrt {r : ℕ} (K : Matrix (Fin r) (Fin r) ℝ) (z : Fin r → Sp r) :
    colMat (fun k => toEuclideanCLM (𝕜 := ℝ) K (z k)) = K * colMat z := by
  ext i k
  simp [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, ofLp_toEuclideanCLM]

/-- Change of variables: the expectation factorises through the square root of the Gram matrix. -/
lemma integral_proj_det {d r : ℕ} (g : Fin r → Sp d) :
    ∫ ξ, |Matrix.det (Matrix.of fun i k => inner ℝ (g i) (ξ k))| ∂(Measure.pi fun _ : Fin r => γ d)
      = |Matrix.det (CFC.sqrt (Matrix.gram ℝ g))| *
        ∫ z, |Matrix.det (colMat z)| ∂(Measure.pi fun _ : Fin r => γ r) := by
  set K := CFC.sqrt (Matrix.gram ℝ g) with hK
  set κ : Sp r → Sp r := fun x => toEuclideanCLM (𝕜 := ℝ) K x with hκ
  set Ψ : (Fin r → Sp d) → (Fin r → Sp r) := fun ξ k => proj g (ξ k) with hΨ
  set Κ : (Fin r → Sp r) → (Fin r → Sp r) := fun z k => κ (z k) with hΚ
  have hκc : Continuous κ := (toEuclideanCLM (𝕜 := ℝ) K).continuous
  have hΨc : Continuous Ψ := continuous_pi fun k => (continuous_proj g).comp (continuous_apply k)
  have hΚc : Continuous Κ := continuous_pi fun k => hκc.comp (continuous_apply k)
  have hDc : Continuous fun y : Fin r → Sp r => |Matrix.det (colMat y)| := by
    unfold colMat
    fun_prop
  have h1 : (Measure.pi fun _ : Fin r => γ d).map Ψ
      = Measure.pi fun _ : Fin r => (γ d).map (proj g) :=
    Measure.pi_map_pi fun _ => (continuous_proj g).aemeasurable
  have h2 : Measure.pi (fun _ : Fin r => (γ d).map (proj g))
      = (Measure.pi fun _ : Fin r => γ r).map Κ := by
    rw [map_proj_stdGaussian, multivariateGaussian]
    simp only [zero_add]
    exact (Measure.pi_map_pi fun _ => hκc.aemeasurable).symm
  have hcol : ∀ z : Fin r → Sp r,
      |Matrix.det (colMat (Κ z))| = |Matrix.det K| * |Matrix.det (colMat z)| := by
    intro z
    rw [hΚ, colMat_sqrt, Matrix.det_mul, abs_mul]
  calc ∫ ξ, |Matrix.det (Matrix.of fun i k => inner ℝ (g i) (ξ k))| ∂(Measure.pi fun _ : Fin r => γ d)
      = ∫ ξ, |Matrix.det (colMat (Ψ ξ))| ∂(Measure.pi fun _ : Fin r => γ d) := by
        rfl
    _ = ∫ y, |Matrix.det (colMat y)| ∂((Measure.pi fun _ : Fin r => γ d).map Ψ) :=
        (integral_map hΨc.aemeasurable hDc.aestronglyMeasurable).symm
    _ = ∫ y, |Matrix.det (colMat y)| ∂((Measure.pi fun _ : Fin r => γ r).map Κ) := by
        rw [h1, h2]
    _ = ∫ z, |Matrix.det (colMat (Κ z))| ∂(Measure.pi fun _ : Fin r => γ r) :=
        integral_map hΚc.aemeasurable hDc.aestronglyMeasurable
    _ = ∫ z, |Matrix.det K| * |Matrix.det (colMat z)| ∂(Measure.pi fun _ : Fin r => γ r) := by
        congr 1
        funext z
        exact hcol z
    _ = |Matrix.det K| * ∫ z, |Matrix.det (colMat z)| ∂(Measure.pi fun _ : Fin r => γ r) :=
        integral_const_mul _ _

/-- The one-dimensional Gaussian charges every nonempty open set (it dominates Lebesgue measure). -/
lemma isOpenPosMeasure_gaussianReal : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

/-- The standard Gaussian on `ℝ^r` charges every nonempty open set. -/
lemma isOpenPosMeasure_stdGaussian (r : ℕ) : Measure.IsOpenPosMeasure (γ r) := by
  have h := map_pi_eq_stdGaussian (ι := Fin r)
  change Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin r)))
  rw [← h]
  have := isOpenPosMeasure_gaussianReal
  refine Continuous.isOpenPosMeasure_map (PiLp.continuous_toLp 2 _) ?_
  intro x
  exact ⟨WithLp.ofLp x, by simp⟩

/-- Integrability of the determinant of the column matrix of a standard Gaussian family. -/
lemma integrable_colMat_det (r : ℕ) :
    Integrable (fun z : Fin r → Sp r => Matrix.det (colMat z)) (Measure.pi fun _ : Fin r => γ r) := by
  have hcoord : ∀ j : Fin r, Integrable (fun x : Sp r => (x : Sp r) j) (γ r) := by
    intro j
    exact (EuclideanSpace.proj j : Sp r →L[ℝ] ℝ).integrable_comp IsGaussian.integrable_id
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      Integrable (fun z : Fin r → Sp r => (Equiv.Perm.sign σ : ℝ) * ∏ i, (z i) (σ i))
        (Measure.pi fun _ : Fin r => γ r) :=
    fun σ => (Integrable.fintype_prod (fun i => hcoord (σ i))).const_mul _
  have hdet : (fun z : Fin r → Sp r => Matrix.det (colMat z))
      = fun z => ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℝ) * ∏ i, (z i) (σ i) := by
    funext z
    rw [Matrix.det_apply']
    rfl
  rw [hdet]
  exact integrable_finsetSum _ fun σ _ => hterm σ

/-- The expected absolute determinant of a standard Gaussian `r × r` matrix is positive. -/
lemma integral_colMat_det_pos' (r : ℕ) :
    0 < ∫ z, |Matrix.det (colMat z)| ∂(Measure.pi fun _ : Fin r => γ r) := by
  have hpi : Measure.IsOpenPosMeasure (Measure.pi fun _ : Fin r => γ r) := by
    exact @Measure.pi.isOpenPosMeasure (Fin r) (fun _ => Sp r) _ _ (fun _ => γ r) _ _
      (fun _ => isOpenPosMeasure_stdGaussian r)
  have hcont : Continuous fun z : Fin r → Sp r => Matrix.det (colMat z) := by
    unfold colMat
    fun_prop
  have hopen : IsOpen {z : Fin r → Sp r | Matrix.det (colMat z) ≠ 0} :=
    isOpen_ne_fun hcont continuous_const
  have hne : ({z : Fin r → Sp r | Matrix.det (colMat z) ≠ 0}).Nonempty := by
    refine ⟨fun k => EuclideanSpace.single k 1, ?_⟩
    have h1 : colMat (fun k : Fin r => (EuclideanSpace.single k (1 : ℝ) : Sp r)) = 1 := by
      ext i k
      simp [colMat, Matrix.one_apply, PiLp.single_apply]
    simp [h1]
  rw [integral_pos_iff_support_of_nonneg (fun z => abs_nonneg _) (integrable_colMat_det r).abs]
  refine lt_of_lt_of_le (hopen.measure_pos (Measure.pi fun _ : Fin r => γ r) hne) (measure_mono ?_)
  intro z hz
  exact abs_ne_zero.2 hz

end GaussDet

theorem gauss_det_expect (r : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (g : Fin r → Sp d),
    ∫ ξ, |Matrix.det (Matrix.of fun i k => inner ℝ (g i) (ξ k))|
      ∂(Measure.pi fun _ : Fin r => γ d) = c * gramVol g := by
  refine ⟨∫ z, |Matrix.det (GaussDet.colMat z)| ∂(Measure.pi fun _ : Fin r => γ r),
    GaussDet.integral_colMat_det_pos' r, fun d g => ?_⟩
  rw [GaussDet.integral_proj_det g, mul_comm]
  congr 1
  unfold gramVol
  have hKK : CFC.sqrt (Matrix.gram ℝ g) * CFC.sqrt (Matrix.gram ℝ g) = Matrix.gram ℝ g :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_gram ℝ g))
  rw [← Real.sqrt_sq_eq_abs, sq, ← Matrix.det_mul, hKK]
  rfl

end GwExponent
