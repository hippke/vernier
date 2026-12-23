-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrBasic
import GwExponent.Stability.QuadMGF

/-!
# From the data space to the eigenbasis (package `XrTransfer`)

Source: CROSSCORR.md sect. 2, Step 1 ("orthonormal coordinates of a `N(μ, I)` vector"); rotation invariance of `γ d`.
For a real symmetric `A` with eigenvalues `λ = hA.eigenvalues` and orthonormal eigenvectors `b = hA.eigenvectorBasis`,
and a signal `s : Sp d` with eigen-coordinates `mᵢ = ⟨bᵢ, s⟩`:

* `xr_transfer`: `P_{γ d}(η ≤ (x+s)ᵀA(x+s) - tr A) = xrPm λ m η`.
* `xr_transfer0`: `P_{γ d}(η ≤ xᵀAx - tr A) = xrP0 λ η`.

Proof plan. `ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b`: `γ d = (gNull (Fin d)).map (y ↦ ∑ yᵢ • bᵢ)`
(the map is continuous, `fun_prop`). `Measure.map_apply` (measurable preimage: `xrY_measurableSet` after rewriting, or
continuity of `qf`, `Stability/QuadMGF.lean` `continuous_qf`). Pointwise identity, as in `quad_mgf`:
`mulVecE A (bᵢ) = λᵢ • bᵢ` (`hA.mulVec_eigenvectorBasis`), `s = ∑ mᵢ • bᵢ` (`b.sum_repr'` / `OrthonormalBasis.sum_repr`),
`∑ yᵢ • bᵢ + s = ∑ (yᵢ + mᵢ) • bᵢ`, `qf A (∑ wᵢ • bᵢ) = ∑ λᵢ wᵢ²` (`QuadMGF.inner_eq_qf`, `QuadMGF.inner_sum_basis`,
`QuadMGF.mulVecE_sum`), `A.trace = ∑ λᵢ` (`hA.trace_eq_sum_eigenvalues`, `RCLike.ofReal_real_eq_id`); so the preimage is
`{y | η ≤ xrY λ (y + m)}`. Right side: `xrPm_eq`. For `xr_transfer0` take `s = 0` (`m = 0`, `xrPm_zero`), or repeat.
(Import `GwExponent.Stability.QuadMGF` for the helper lemmas if convenient.)
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

variable {d : ℕ}

/-- The eigen-decomposition of the quadratic form: for `s = ∑ mᵢ bᵢ`,
`qf A (∑ yᵢ bᵢ + s) - tr A = Y(y + m)`. -/
private lemma xr_qf_eigen (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (s : Sp d)
    (y : Fin d → ℝ) :
    qf A (∑ i, y i • hA.eigenvectorBasis i + s) - A.trace =
      xrY hA.eigenvalues (y + fun i => inner ℝ (hA.eigenvectorBasis i) s) := by
  set b := hA.eigenvectorBasis with hb
  set lam := hA.eigenvalues with hlam
  set m : Fin d → ℝ := fun i => inner ℝ (b i) s with hm
  have hbeig : ∀ i, mulVecE A (b i) = lam i • b i := by
    intro i
    ext k
    have h := congrFun (hA.mulVec_eigenvectorBasis i) k
    simpa [mulVecE, hb, hlam] using h
  have hs : s = ∑ i, m i • b i := by
    rw [hm]
    exact (b.sum_repr' s).symm
  have hsum : ∑ i, y i • b i + s = ∑ i, (y i + m i) • b i := by
    conv_lhs => rw [hs]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  have hM : ∀ w : Fin d → ℝ, mulVecE A (∑ i, w i • b i) = ∑ i, (w i * lam i) • b i := by
    intro w
    rw [QuadMGF.mulVecE_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbeig i, smul_smul]
  have hqf : ∀ w : Fin d → ℝ, qf A (∑ i, w i • b i) = ∑ i, lam i * w i ^ 2 := by
    intro w
    rw [← QuadMGF.inner_eq_qf, hM w, QuadMGF.inner_sum_basis]
    exact Finset.sum_congr rfl fun i _ => by ring
  have htr : A.trace = ∑ i, lam i := by
    have h := hA.trace_eq_sum_eigenvalues
    rw [hlam]
    simpa using h
  rw [hsum, hqf, htr, xrY, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

/-- The tail probability in the eigen-coordinates (`γ d` is the image of the product Gaussian). -/
theorem xr_transfer (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (η : ℝ) (s : Sp d) :
    xrSigTailM A η s = xrPm hA.eigenvalues (fun i => inner ℝ (hA.eigenvectorBasis i) s) η := by
  set b := hA.eigenvectorBasis with hb
  set m : Fin d → ℝ := fun i => inner ℝ (b i) s with hm
  have hset : MeasurableSet {x : Sp d | η ≤ qf A (x + s) - A.trace} :=
    measurableSet_le measurable_const
      (((QuadMGF.continuous_qf A).comp (continuous_id.add continuous_const)).sub
        continuous_const).measurable
  have hf : Measurable (fun y : Fin d → ℝ => ∑ i, y i • b i) :=
    Continuous.measurable (by fun_prop)
  rw [xrPm_eq, xrSigTailM, show γ d = ProbabilityTheory.stdGaussian (Sp d) from rfl,
    ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_apply hf hset]
  congr 2
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [xr_qf_eigen A hA s y]

theorem xr_transfer0 (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (η : ℝ) :
    xrNullTailM A η = xrP0 hA.eigenvalues η := by
  have h := xr_transfer A hA η 0
  have h0 : (fun i => inner ℝ (hA.eigenvectorBasis i) (0 : Sp d)) = 0 := by
    funext i; simp
  rw [h0, xrPm_zero] at h
  rw [← h, xrNullTailM, xrSigTailM]
  simp only [add_zero]

end GwExponent.Algebra
