-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Lemmas

/-!
# A penalised moment generating function of a PSD quadratic form

For `Q ⪰ 0` with `‖Q‖_op ≤ 1` and `‖Q‖_F² ≥ 1/r`, and `t ≥ 0`:
`E exp(t (XᵀQX - tr Q) - 2t² ‖QX‖²) = exp(-∑ⱼ f(t λⱼ)) ≤ exp(-t² / (r (1 + 2t)))`,
`f(u) = u + ½ log(1 - 2u + 4u²) ≥ u²/(1+2u)` for `u ≥ 0` (integrate `f'(u) ≥ 2u/(1+2u)`).
Diagonalise (spectral theorem + rotation invariance of `γ d`), then a product of one-dimensional
Gaussian integrals `E exp(c Z²) = (1-2c)^{-1/2}` (`c = tλ - 2t²λ² < 1/2` always).
-/

open MeasureTheory

namespace GwExponent

namespace QuadMGF

variable {d : ℕ}

/-- One-dimensional penalised Gaussian moment: for `c < 1/2`,
`E exp(c Z² - a) = exp(-(a + ½ log(1 - 2c)))` with `Z ∼ N(0,1)`. -/
lemma gauss_mgf1 (c a : ℝ) (hc : c < 1 / 2) :
    ∫ z, Real.exp (c * z ^ 2 - a) ∂(ProbabilityTheory.gaussianReal 0 1) =
      Real.exp (-(a + (1 / 2) * Real.log (1 - 2 * c))) := by
  have hy : 0 < 1 - 2 * c := by linarith
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num)]
  have key : ∀ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 z • Real.exp (c * z ^ 2 - a) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-a) * Real.exp (-((1 - 2 * c) / 2) * z ^ 2)) := by
    intro z
    simp only [ProbabilityTheory.gaussianPDFReal, smul_eq_mul]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp_rw [key]
  rw [integral_const_mul, integral_const_mul, integral_gaussian]
  have hexp : Real.exp (-((1 / 2) * Real.log (1 - 2 * c))) = Real.sqrt (1 / (1 - 2 * c)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    congr 1
    rw [Real.log_div one_ne_zero hy.ne', Real.log_one]
    ring
  have hs : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ((1 - 2 * c) / 2)) =
      Real.exp (-((1 / 2) * Real.log (1 - 2 * c))) := by
    rw [hexp, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [show -(a + (1 / 2) * Real.log (1 - 2 * c)) = -a + -((1 / 2) * Real.log (1 - 2 * c)) by ring,
    Real.exp_add, mul_left_comm, hs]

/-- The elementary inequality `u²/(1+2u) ≤ u + ½ log(1 - 2u + 4u²)` for `u ≥ 0`.
Proof: the difference `g` vanishes at `0` and has derivative
`2u (7u + 10u² + 4u³) / ((1 - 2u + 4u²)(1 + 2u)²) ≥ 0`. -/
lemma quad_log_bound {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (1 + 2 * u) ≤ u + (1 / 2) * Real.log (1 - 2 * u + 4 * u ^ 2) := by
  have hx : ∀ v : ℝ, 0 ≤ v → 0 < 1 - 2 * v + 4 * v ^ 2 := fun v _ => by
    nlinarith [sq_nonneg (v - 1 / 4)]
  have hd : ∀ v : ℝ, 0 ≤ v → 0 < 1 + 2 * v := fun v hv => by linarith
  have h1 : ∀ v : ℝ, HasDerivAt (fun w : ℝ => 1 - 2 * w + 4 * w ^ 2) (-2 + 8 * v) v := by
    intro v
    have := (((hasDerivAt_id v).const_mul 2).const_sub 1).add ((hasDerivAt_pow 2 v).const_mul 4)
    convert this using 1
    · ext w; simp
    · simp; ring
  have h2 : ∀ v : ℝ, 0 ≤ v → HasDerivAt (fun w : ℝ => w ^ 2 / (1 + 2 * w))
      (((2 * v) * (1 + 2 * v) - v ^ 2 * 2) / (1 + 2 * v) ^ 2) v := by
    intro v hv
    have hdv : (1 + 2 * v) ≠ 0 := (hd v hv).ne'
    have := (hasDerivAt_pow 2 v).div (((hasDerivAt_id v).const_mul 2).const_add 1) hdv
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat]
    norm_num

  have hder : ∀ v : ℝ, 0 ≤ v → HasDerivAt
      (fun w : ℝ => w + (1 / 2) * Real.log (1 - 2 * w + 4 * w ^ 2) - w ^ 2 / (1 + 2 * w))
      (1 + (1 / 2) * ((-2 + 8 * v) / (1 - 2 * v + 4 * v ^ 2)) -
        ((2 * v) * (1 + 2 * v) - v ^ 2 * 2) / (1 + 2 * v) ^ 2) v := by
    intro v hv
    have hl := (h1 v).log (hx v hv).ne'
    exact (((hasDerivAt_id v).add (hl.const_mul (1 / 2))).sub (h2 v hv))
  have hnn : ∀ v : ℝ, 0 < v →
      0 ≤ 1 + (1 / 2) * ((-2 + 8 * v) / (1 - 2 * v + 4 * v ^ 2)) -
        ((2 * v) * (1 + 2 * v) - v ^ 2 * 2) / (1 + 2 * v) ^ 2 := by
    intro v hv
    have hx0 := hx v hv.le
    have hd0 := hd v hv.le
    have hinv : (1 - 2 * v + 4 * v ^ 2) * (1 - 2 * v + 4 * v ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ hx0.ne'
    have heq : 1 + (1 / 2) * ((-2 + 8 * v) / (1 - 2 * v + 4 * v ^ 2)) -
        ((2 * v) * (1 + 2 * v) - v ^ 2 * 2) / (1 + 2 * v) ^ 2 =
        (2 * v + 4 * v ^ 2) / (1 - 2 * v + 4 * v ^ 2) - (2 * v + 2 * v ^ 2) / (1 + 2 * v) ^ 2 := by
      simp only [div_eq_mul_inv]
      linear_combination (-1 : ℝ) * hinv
    rw [heq, sub_nonneg, div_le_div_iff₀ (pow_pos hd0 2) hx0]
    nlinarith [mul_nonneg hv.le (sq_nonneg v), mul_nonneg (mul_nonneg hv.le hv.le) hv.le]

  have hmono : MonotoneOn
      (fun w : ℝ => w + (1 / 2) * Real.log (1 - 2 * w + 4 * w ^ 2) - w ^ 2 / (1 + 2 * w))
      (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun v : ℝ =>
      1 + (1 / 2) * ((-2 + 8 * v) / (1 - 2 * v + 4 * v ^ 2)) -
        ((2 * v) * (1 + 2 * v) - v ^ 2 * 2) / (1 + 2 * v) ^ 2) ?_ ?_ ?_
    · intro v hv
      exact (hder v hv).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      exact (hder v (le_of_lt hv)).hasDerivWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      exact hnn v hv
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  norm_num at this
  linarith


/-- Inner products of two combinations of an orthonormal basis are dot products of coefficients. -/
lemma inner_sum_basis {b : OrthonormalBasis (Fin d) ℝ (Sp d)} (c e : Fin d → ℝ) :
    inner ℝ (∑ i, c i • b i) (∑ i, e i • b i) = ∑ i, c i * e i := by
  have hb : ∀ i j, inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
    fun i j => orthonormal_iff_ite.mp b.orthonormal i j
  simp [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hb, mul_comm]

/-- The quadratic form is the inner product `⟪x, A x⟫`. -/
lemma inner_eq_qf (Q : Matrix (Fin d) (Fin d) ℝ) (x : Sp d) :
    inner ℝ x (mulVecE Q x) = qf Q x := by
  simp [mulVecE, qf, PiLp.inner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm,
    mul_left_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `A` acts linearly on `ℝ^d`. -/
noncomputable def mulVecLM (Q : Matrix (Fin d) (Fin d) ℝ) : Sp d →ₗ[ℝ] Sp d where
  toFun := mulVecE Q
  map_add' x y := by
    ext i
    simp [mulVecE, Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [mulVecE, Matrix.mulVec_smul]

/-- Continuity of the quadratic form and of `x ↦ A x`. -/
lemma continuous_qf (Q : Matrix (Fin d) (Fin d) ℝ) : Continuous (qf Q) := by
  unfold qf
  fun_prop

lemma continuous_mulVecE (Q : Matrix (Fin d) (Fin d) ℝ) : Continuous (mulVecE Q) := by
  unfold mulVecE
  fun_prop

/-- Trace of the square of a symmetric matrix equals its Frobenius norm squared. -/
lemma frob2_eq_trace_sq (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.IsHermitian) :
    frob2 Q = Matrix.trace (Q * Q) := by
  have hsym : ∀ i j, Q j i = Q i j := fun i j => by
    have := congrFun (congrFun hQ.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  simp only [frob2, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym i j, sq]

/-- The Frobenius norm of a symmetric matrix is the sum of squares of its eigenvalues. -/
lemma frob2_eq_sum_eigenvalues (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.IsHermitian) :
    frob2 Q = ∑ i, hQ.eigenvalues i ^ 2 := by
  classical
  rw [frob2_eq_trace_sq Q hQ]
  set U : Matrix (Fin d) (Fin d) ℝ := (hQ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) with hU
  have hspec : Q = U * Matrix.diagonal (fun i => hQ.eigenvalues i) * star U := by
    conv_lhs => rw [hQ.spectral_theorem]
    simp [hU]
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hQ.eigenvectorUnitary.2
  have hQQ : Q * Q = U * (Matrix.diagonal (fun i => hQ.eigenvalues i) *
      (star U * U) * Matrix.diagonal (fun i => hQ.eigenvalues i)) * star U := by
    conv_lhs => rw [hspec]
    noncomm_ring
  rw [hQQ, hUU, Matrix.mul_one]
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag, sq]

/-- `A` applied to a combination of vectors is the combination of the images. -/
lemma mulVecE_sum (Q : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (v : Fin d → Sp d) :
    mulVecE Q (∑ i, c i • v i) = ∑ i, c i • mulVecE Q (v i) := by
  have h := map_sum (mulVecLM Q) (fun i => c i • v i) Finset.univ
  simp only [map_smul] at h
  exact h

end QuadMGF

open QuadMGF

theorem quad_mgf (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef)
    (hop : ∀ x : Sp d, ‖mulVecE Q x‖ ≤ ‖x‖) {r : ℝ} (hr : 0 < r) (hF : 1 ≤ r * frob2 Q) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ x, Real.exp (t * (qf Q x - Q.trace) - 2 * t ^ 2 * ‖mulVecE Q x‖ ^ 2) ∂(γ d) ≤
      Real.exp (-(t ^ 2) / (r * (1 + 2 * t))) := by
  obtain ⟨lam, hlam⟩ : ∃ f : Fin d → ℝ, f = hQ.1.eigenvalues := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ e : OrthonormalBasis (Fin d) ℝ (Sp d), e = hQ.1.eigenvectorBasis :=
    ⟨_, rfl⟩
  have hbeig : ∀ i, mulVecE Q (b i) = lam i • b i := by
    intro i
    ext k
    have h := congrFun (hQ.1.mulVec_eigenvectorBasis i) k
    simpa [mulVecE, hb, hlam] using h
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => by
    rw [hlam]
    exact hQ.eigenvalues_nonneg i
  have hlam1 : ∀ i, lam i ≤ 1 := by
    intro i
    have h := hop (b i)
    have hn : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hbeig i, norm_smul, hn, mul_one, Real.norm_eq_abs] at h
    exact le_trans (le_abs_self _) h
  have htr : Q.trace = ∑ i, lam i := by
    have h := hQ.1.trace_eq_sum_eigenvalues
    rw [hlam]
    simpa using h
  have hfrob : frob2 Q = ∑ i, lam i ^ 2 := by
    rw [hlam]
    exact frob2_eq_sum_eigenvalues Q hQ.1
  have hM : ∀ y : Fin d → ℝ, mulVecE Q (∑ i, y i • b i) = ∑ i, (y i * lam i) • b i := by
    intro y
    rw [mulVecE_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbeig i, smul_smul]
  have hqf : ∀ y : Fin d → ℝ, qf Q (∑ i, y i • b i) = ∑ i, lam i * y i ^ 2 := by
    intro y
    rw [← inner_eq_qf, hM y, inner_sum_basis]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnorm : ∀ y : Fin d → ℝ, ‖mulVecE Q (∑ i, y i • b i)‖ ^ 2 = ∑ i, (lam i * y i) ^ 2 := by
    intro y
    rw [hM y, ← real_inner_self_eq_norm_sq, inner_sum_basis]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint : ∀ y : Fin d → ℝ,
      Real.exp (t * (qf Q (∑ i, y i • b i) - Q.trace) -
        2 * t ^ 2 * ‖mulVecE Q (∑ i, y i • b i)‖ ^ 2) =
        ∏ i, Real.exp ((t * lam i - 2 * (t * lam i) ^ 2) * y i ^ 2 - t * lam i) := by
    intro y
    rw [← Real.exp_sum]
    congr 1
    rw [hqf y, htr, hnorm y]
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc : ∀ i, t * lam i - 2 * (t * lam i) ^ 2 < 1 / 2 := fun i => by
    nlinarith [sq_nonneg (t * lam i - 1 / 4)]
  have hcont : Continuous (fun x : Sp d =>
      Real.exp (t * (qf Q x - Q.trace) - 2 * t ^ 2 * ‖mulVecE Q x‖ ^ 2)) := by
    have h1 := continuous_qf Q
    have h2 := continuous_mulVecE Q
    fun_prop
  have hmeas : AEMeasurable (fun y : Fin d → ℝ => ∑ i, y i • b i)
      (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) :=
    (Continuous.measurable (by fun_prop)).aemeasurable
  have hI : ∫ y, Real.exp (t * (qf Q (∑ i, y i • b i) - Q.trace) -
        2 * t ^ 2 * ‖mulVecE Q (∑ i, y i • b i)‖ ^ 2)
        ∂(Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) =
      ∏ i, ∫ z, Real.exp ((t * lam i - 2 * (t * lam i) ^ 2) * z ^ 2 - t * lam i)
        ∂(ProbabilityTheory.gaussianReal 0 1) := by
    calc _ = ∫ y, ∏ i, Real.exp ((t * lam i - 2 * (t * lam i) ^ 2) * y i ^ 2 - t * lam i)
          ∂(Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) :=
          integral_congr_ae (ae_of_all _ fun y => hint y)
      _ = _ := integral_fintype_prod_eq_prod
        (fun i z => Real.exp ((t * lam i - 2 * (t * lam i) ^ 2) * z ^ 2 - t * lam i))
  rw [show γ d = ProbabilityTheory.stdGaussian (Sp d) from rfl,
    ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b,
    integral_map hmeas hcont.aestronglyMeasurable, hI]
  rw [Finset.prod_congr rfl (fun i _ => gauss_mgf1 _ _ (hc i)), ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hterm : ∀ i, (t * lam i) ^ 2 / (1 + 2 * t) ≤
      t * lam i + (1 / 2) * Real.log (1 - 2 * (t * lam i - 2 * (t * lam i) ^ 2)) := by
    intro i
    have ha0 : 0 ≤ t * lam i := mul_nonneg ht (hlam0 i)
    have ha1 : t * lam i ≤ t := mul_le_of_le_one_right ht (hlam1 i)
    have h1 := quad_log_bound ha0
    have h2 : 1 - 2 * (t * lam i - 2 * (t * lam i) ^ 2) =
        1 - 2 * (t * lam i) + 4 * (t * lam i) ^ 2 := by ring
    rw [h2]
    have h3 : (t * lam i) ^ 2 / (1 + 2 * t) ≤ (t * lam i) ^ 2 / (1 + 2 * (t * lam i)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  have hsum_eq : ∑ i, (t * lam i) ^ 2 / (1 + 2 * t) = t ^ 2 / (1 + 2 * t) * frob2 Q := by
    rw [hfrob, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfrob_ge : 1 / r ≤ frob2 Q := by
    rw [div_le_iff₀ hr, mul_comm]
    exact hF
  have hS : t ^ 2 / (r * (1 + 2 * t)) ≤ t ^ 2 / (1 + 2 * t) * frob2 Q := by
    have hp : 0 ≤ t ^ 2 / (1 + 2 * t) := div_nonneg (sq_nonneg _) (by linarith)
    calc t ^ 2 / (r * (1 + 2 * t)) = t ^ 2 / (1 + 2 * t) * (1 / r) := by
          field_simp
      _ ≤ t ^ 2 / (1 + 2 * t) * frob2 Q := mul_le_mul_of_nonneg_left hfrob_ge hp
  rw [Finset.sum_neg_distrib]
  have hneg : -(t ^ 2) / (r * (1 + 2 * t)) = -(t ^ 2 / (r * (1 + 2 * t))) := by ring
  rw [hneg]
  linarith

end GwExponent
