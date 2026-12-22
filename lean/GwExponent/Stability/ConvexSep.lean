-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Stability.QuadMGF

/-!
# Convex combinations of near-passing gradients stay away from zero

Fix a support `S` (`≤ (N+1)ʳ` choices) and a point `α'` of the grid
`{k/M : ∑ k = M}` on its simplex, `M = ⌈r L³⌉` (`≤ (r L³ + 2)ʳ` points); every `α` in the simplex
is within `ℓ¹` distance `L⁻³` of a grid point. With `‖gᵢ‖ ≤ L`, a bad `α` yields a grid point with
`Σ α'ᵢ Fᵢ ≥ -h` and `‖Q' X‖ ≤ 2 L⁻²` where `Q' = ∑ α'ᵢ Aᵢ` (`F` is linear in `A`). For a fixed
`Q'`: `‖Q'‖_op ≤ 1`, `‖Q'‖_F² ≥ 1/|S| ≥ 1/r` (`tr(AᵢAⱼ) ≥ 0` for PSD matrices), so by `quad_mgf`
with `t = L²` and Markov on `exp(t F - 2t²‖Q'X‖²)`:
`P ≤ exp(L² h + 8 - L⁴/(r(1+2L²))) ≤ exp(L² h + 8 - L²/(3r))`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent

variable {d : ℕ}

namespace ConvexSep

open Matrix Finset
open scoped MatrixOrder

/-! ### Gaussian integrability -/

/-- The one-dimensional Gaussian integrates `exp (c y²)` for `c < 1/2`. -/
lemma gauss1_exp_sq_int {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun y : ℝ => Real.exp (c * y ^ 2)) (gaussianReal 0 1) := by
  simp only [gaussianReal, one_ne_zero, ↓reduceIte]
  rw [integrable_withDensity_iff (f := gaussianPDF 0 1) (by fun_prop)
    (Filter.Eventually.of_forall fun y => gaussianPDF_lt_top)]
  have key : ∀ y : ℝ, Real.exp (c * y ^ 2) * (gaussianPDF 0 1 y).toReal
      = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * y ^ 2) := by
    intro y
    have hnn : 0 ≤ gaussianPDFReal 0 1 y := gaussianPDFReal_nonneg _ _ _
    unfold gaussianPDF
    rw [ENNReal.toReal_ofReal hnn]
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have : Real.exp (c * y ^ 2) * Real.exp (-y ^ 2 / 2) = Real.exp (-(1 / 2 - c) * y ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← this]
    ring
  simp_rw [key]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

/-- Standard Gaussian integrability of `exp (c ‖x‖²)` for `c < 1/2`. -/
lemma stdGauss_exp_sq_int {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x : E => Real.exp (c * ‖x‖ ^ 2)) (stdGaussian E) := by
  set b := stdOrthonormalBasis ℝ E
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integrable_map_measure
      (by fun_prop : Continuous (fun x : E => Real.exp (c * ‖x‖ ^ 2))).aestronglyMeasurable
      (by fun_prop : Measurable (fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • b i)).aemeasurable]
  have hnorm : ∀ x : Fin (Module.finrank ℝ E) → ℝ, ‖∑ i, x i • b i‖ ^ 2 = ∑ i, (x i) ^ 2 := by
    intro x
    have h := b.sum_repr_symm (WithLp.toLp 2 x)
    rw [h, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp
  have hfun : ((fun y : E => Real.exp (c * ‖y‖ ^ 2)) ∘
      (fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • b i))
      = fun x => ∏ i, Real.exp (c * (x i) ^ 2) := by
    funext x
    simp only [Function.comp_apply, hnorm, Finset.mul_sum]
    rw [Real.exp_sum]
  rw [hfun]
  exact Integrable.fintype_prod (f := fun _ (y : ℝ) => Real.exp (c * y ^ 2))
    (μ := fun _ => gaussianReal 0 1) (fun _ => gauss1_exp_sq_int hc)

/-! ### The penalised Gaussian exponential of a PSD quadratic form -/

/-- The quadratic form `x ↦ xᵀQx` is continuous. -/
lemma qf_continuous (Q : Matrix (Fin d) (Fin d) ℝ) : Continuous (fun x : Sp d => qf Q x) := by
  unfold qf
  fun_prop

/-- The map `x ↦ Q x` is continuous. -/
lemma mulVecE_continuous (Q : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun x : Sp d => mulVecE Q x) := by
  unfold mulVecE
  fun_prop

/-- Pointwise bound: `t (xᵀQx - tr Q) - 2t²‖Qx‖² ≤ ‖x‖²/8` for `t ≥ 0`, `Q ⪰ 0`. -/
lemma pen_exponent_le (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (x : Sp d) :
    t * (qf Q x - Q.trace) - 2 * t ^ 2 * ‖mulVecE Q x‖ ^ 2 ≤ (1 / 8) * ‖x‖ ^ 2 := by
  have hCS : qf Q x ≤ ‖x‖ * ‖mulVecE Q x‖ := by
    have h1 : inner ℝ (mulVecE Q x) x = qf Q x := by
      rw [inner_mulVecE]
      rfl
    have h2 := real_inner_le_norm (mulVecE Q x) x
    rw [h1, mul_comm] at h2
    exact h2
  have htr : 0 ≤ Q.trace := hQ.trace_nonneg
  have h3 : t * qf Q x ≤ t * (‖x‖ * ‖mulVecE Q x‖) := mul_le_mul_of_nonneg_left hCS ht
  nlinarith [sq_nonneg (t * ‖mulVecE Q x‖ - ‖x‖ / 4), norm_nonneg (mulVecE Q x)]

/-- The penalised exponential is continuous in `x`. -/
lemma pen_continuous (Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Continuous (fun x : Sp d => Real.exp (t * (qf Q x - Q.trace) - 2 * t ^ 2 * ‖mulVecE Q x‖ ^ 2)) := by
  refine Continuous.rexp ?_
  exact Continuous.sub (continuous_const.mul ((qf_continuous Q).sub continuous_const))
    (continuous_const.mul ((mulVecE_continuous Q).norm.pow 2))

/-- Integrability of the penalised exponential under the standard Gaussian. -/
lemma pen_exp_integrable (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : Sp d => Real.exp (t * (qf Q x - Q.trace) - 2 * t ^ 2 * ‖mulVecE Q x‖ ^ 2))
      (γ d) := by
  have hint : Integrable (fun x : Sp d => Real.exp ((1 / 8) * ‖x‖ ^ 2)) (γ d) :=
    stdGauss_exp_sq_int (by norm_num)
  refine Integrable.mono' hint ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (pen_continuous Q t).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (pen_exponent_le Q hQ ht x)


/-- Markov bound for one fixed PSD matrix: the event `{xᵀQx - tr Q ≥ -h, ‖Qx‖ ≤ 2L⁻²}` has
Gaussian probability at most `exp (L² h + 8 - L²/(3r))`, from `quad_mgf` with `t = L²`. -/
lemma pen_fail_prob (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef)
    (hop : ∀ x : Sp d, ‖mulVecE Q x‖ ≤ ‖x‖) {r : ℕ} (hr : 1 ≤ r) (hF : 1 ≤ (r : ℝ) * frob2 Q)
    {L h : ℝ} (hL : 1 ≤ L) :
    γ d {x | -h ≤ qf Q x - Q.trace ∧ ‖mulVecE Q x‖ ≤ 2 * L⁻¹ ^ 2} ≤
      ENNReal.ofReal (Real.exp (L ^ 2 * h + 8 - L ^ 2 / (3 * r))) := by
  have hL0 : 0 < L := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have ht : 0 ≤ L ^ 2 := sq_nonneg L
  set t := L ^ 2 with ht_def
  set f : Sp d → ℝ := fun x =>
    Real.exp (t * (qf Q x - Q.trace) - 2 * t ^ 2 * ‖mulVecE Q x‖ ^ 2) with hf_def
  have hfint : Integrable f (γ d) := pen_exp_integrable Q hQ ht
  have hfnn : ∀ x, 0 ≤ f x := fun x => (Real.exp_pos _).le
  set c : ℝ := Real.exp (-(t * h + 8)) with hc_def
  have hc : 0 < c := Real.exp_pos _
  have hsub : {x | -h ≤ qf Q x - Q.trace ∧ ‖mulVecE Q x‖ ≤ 2 * L⁻¹ ^ 2} ⊆
      {x | ENNReal.ofReal c ≤ ENNReal.ofReal (f x)} := by
    rintro x ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have e1 : -(t * h) ≤ t * (qf Q x - Q.trace) := by
      have := mul_le_mul_of_nonneg_left h1 ht
      linarith
    have e2 : 2 * t ^ 2 * ‖mulVecE Q x‖ ^ 2 ≤ 8 := by
      have hn : ‖mulVecE Q x‖ ^ 2 ≤ (2 * L⁻¹ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      have hk : t ^ 2 * (2 * L⁻¹ ^ 2) ^ 2 = 4 := by
        rw [ht_def]
        field_simp
        ring
      nlinarith [sq_nonneg t]
    linarith
  have hquad := quad_mgf Q hQ hop hr0 hF ht
  have hmark := meas_ge_le_lintegral_div (μ := γ d)
    (f := fun x => ENNReal.ofReal (f x))
    (ENNReal.measurable_ofReal.comp (pen_continuous Q t).measurable).aemeasurable
    (ε := ENNReal.ofReal c)
    (by simpa using hc) ENNReal.ofReal_ne_top
  have hint_lint : ∫⁻ x, ENNReal.ofReal (f x) ∂(γ d) = ENNReal.ofReal (∫ x, f x ∂(γ d)) :=
    (ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall hfnn)).symm
  have ht1 : 1 ≤ t := by rw [ht_def]; nlinarith
  have hkey : t / (3 * r) ≤ t ^ 2 / (r * (1 + 2 * t)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hr0.le ht) (sub_nonneg.mpr ht1)]
  have hreal : (∫ x, f x ∂(γ d)) / c ≤ Real.exp (t * h + 8 - t / (3 * r)) := by
    calc (∫ x, f x ∂(γ d)) / c
        ≤ Real.exp (-(t ^ 2) / (r * (1 + 2 * t))) / c :=
          div_le_div_of_nonneg_right hquad hc.le
      _ = Real.exp (-(t ^ 2) / (r * (1 + 2 * t)) + (t * h + 8)) := by
          rw [hc_def, ← Real.exp_sub]
          congr 1
          ring
      _ ≤ Real.exp (t * h + 8 - t / (3 * r)) := by
          apply Real.exp_le_exp.mpr
          have : -(t ^ 2) / (r * (1 + 2 * t)) = -(t ^ 2 / (r * (1 + 2 * t))) := neg_div _ _
          linarith
  calc γ d {x | -h ≤ qf Q x - Q.trace ∧ ‖mulVecE Q x‖ ≤ 2 * L⁻¹ ^ 2}
      ≤ γ d {x | ENNReal.ofReal c ≤ ENNReal.ofReal (f x)} := measure_mono hsub
    _ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂(γ d)) / ENNReal.ofReal c := hmark
    _ = ENNReal.ofReal ((∫ x, f x ∂(γ d)) / c) := by
          rw [hint_lint, ENNReal.ofReal_div_of_pos hc]
    _ ≤ ENNReal.ofReal (Real.exp (t * h + 8 - t / (3 * r))) :=
          ENNReal.ofReal_le_ofReal hreal


/-! ### Linear algebra of convex combinations of PSD matrices -/

/-- The Frobenius inner product `∑ᵢⱼ Aᵢⱼ Bᵢⱼ` of two real matrices. -/
def fro (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ a, ∑ b, A a b * B a b

/-- The squared Frobenius norm is the Frobenius inner product with itself. -/
lemma frob2_eq_fro (A : Matrix (Fin d) (Fin d) ℝ) : frob2 A = fro A A := by
  unfold frob2 fro
  simp only [sq]

/-- The Frobenius inner product of a symmetric and a positive semidefinite matrix is `tr (A B)`. -/
lemma fro_eq_trace_mul {A B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = B) :
    fro A B = (A * B).trace := by
  have hsymm : ∀ a b, B b a = B a b := fun a b => by
    have := congrFun (congrFun hB a) b
    simpa [Matrix.transpose_apply] using this
  unfold fro
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hsymm a b]

/-- Positive semidefinite matrices have nonnegative Frobenius inner product. -/
lemma fro_nonneg {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ fro A B := by
  set C := CFC.sqrt B with hC
  have hCC : C * C = B := by
    rw [← sq]
    exact CFC.sq_sqrt B hB.nonneg
  have hCpos : C.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hsym : Bᵀ = B := by
    have h := hB.1.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [fro_eq_trace_mul hsym, ← hCC, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have h1 : (Cᴴ * A * C).PosSemidef := hA.conjTranspose_mul_mul_same C
  rw [hCpos.1.eq] at h1
  exact h1.trace_nonneg

/-- The quadratic form as a sum of coordinates times `Q x`. -/
lemma qf_eq_sum_mulVec (Q : Matrix (Fin d) (Fin d) ℝ) (x : Sp d) :
    qf Q x = ∑ i, x.ofLp i * (Q.mulVec x.ofLp) i := by
  simp [qf, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- The quadratic form is linear in the matrix. -/
lemma qf_sum_smul {κ : Type*} [Fintype κ] (c : κ → ℝ) (A : κ → Matrix (Fin d) (Fin d) ℝ)
    (x : Sp d) : qf (∑ j, c j • A j) x = ∑ j, c j * qf (A j) x := by
  simp only [qf_eq_sum_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The trace is linear in the matrix. -/
lemma trace_sum_smul {κ : Type*} [Fintype κ] (c : κ → ℝ) (A : κ → Matrix (Fin d) (Fin d) ℝ) :
    (∑ j, c j • A j).trace = ∑ j, c j * (A j).trace := by
  simp [Matrix.trace_sum, Matrix.trace_smul]

/-- The map `A ↦ A x` is linear in the matrix. -/
lemma mulVecE_sum_smul {κ : Type*} [Fintype κ] (c : κ → ℝ) (A : κ → Matrix (Fin d) (Fin d) ℝ)
    (x : Sp d) : mulVecE (∑ j, c j • A j) x = ∑ j, c j • mulVecE (A j) x := by
  unfold mulVecE
  ext i
  simp [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply]

/-- Exchange of four nested finite sums. -/
lemma sum_four_perm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ j, ∑ k, F a b j k = ∑ j, ∑ k, ∑ a, ∑ b, F a b j k := by
  calc ∑ a, ∑ b, ∑ j, ∑ k, F a b j k
      = ∑ a, ∑ j, ∑ b, ∑ k, F a b j k := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ b, ∑ k, F a b j k := Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ k, ∑ b, F a b j k :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ a, ∑ b, F a b j k :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- Expansion of the squared Frobenius norm of a linear combination. -/
lemma frob2_sum_smul {κ : Type*} [Fintype κ] (c : κ → ℝ) (A : κ → Matrix (Fin d) (Fin d) ℝ) :
    frob2 (∑ j, c j • A j) = ∑ j, ∑ k, c j * c k * fro (A j) (A k) := by
  unfold frob2 fro
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sq, Finset.sum_mul, Finset.mul_sum]
  refine (sum_four_perm _).trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Diagonal lower bound for the Frobenius norm of a nonnegative combination of PSD matrices. -/
lemma sum_sq_frob_le {κ : Type*} [Fintype κ] (w : κ → ℝ) (A : κ → Matrix (Fin d) (Fin d) ℝ)
    (hw : ∀ j, 0 ≤ w j) (hA : ∀ j, (A j).PosSemidef) :
    ∑ j, w j ^ 2 * frob2 (A j) ≤ frob2 (∑ j, w j • A j) := by
  rw [frob2_sum_smul]
  calc ∑ j, w j ^ 2 * frob2 (A j) = ∑ j, w j * w j * fro (A j) (A j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [frob2_eq_fro]
        ring
    _ ≤ ∑ j, ∑ k, w j * w k * fro (A j) (A k) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact Finset.single_le_sum (f := fun k => w j * w k * fro (A j) (A k))
          (fun k _ => mul_nonneg (mul_nonneg (hw j) (hw k)) (fro_nonneg (hA j) (hA k)))
          (Finset.mem_univ j)


/-! ### Rounding a probability vector to a grid -/

/-- Cumulative rounding of a probability vector on `ℕ` to multiples of `1/M`: the increments of
the floors of `M` times the partial sums give integers summing to `M`, vanishing where `a` does,
with total `ℓ¹` error at most `r/M`. -/
lemma round_exists (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (r M : ℕ) (hM : 0 < M)
    (hsum : ∑ n ∈ range r, a n = 1) :
    ∃ k : ℕ → ℕ, (∑ n ∈ range r, k n = M) ∧ (∀ n, a n = 0 → k n = 0) ∧
      (∑ n ∈ range r, |a n - (k n : ℝ) / M| ≤ r / M) := by
  set A : ℕ → ℝ := fun n => ∑ m ∈ range n, a m with hA_def
  set c : ℕ → ℕ := fun n => ⌊(M : ℝ) * A n⌋₊ with hc_def
  have hA_succ : ∀ n, A (n + 1) = A n + a n := fun n => by
    simp only [hA_def, Finset.sum_range_succ]
  have hAmono : Monotone A := monotone_nat_of_le_succ fun n => by
    rw [hA_succ]
    linarith [ha n]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hcmono : Monotone c := fun m n hmn =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left (hAmono hmn) hMpos.le)
  have hA0 : A 0 = 0 := by simp [hA_def]
  have hAr : A r = 1 := hsum
  refine ⟨fun n => c (n + 1) - c n, ?_, ?_, ?_⟩
  · show ∑ n ∈ range r, (c (n + 1) - c n) = M
    rw [Finset.sum_range_tsub hcmono r]
    have hc0 : c 0 = 0 := by simp [hc_def, hA0]
    have hcr : c r = M := by simp [hc_def, hAr]
    rw [hc0, hcr, Nat.sub_zero]
  · intro n hn
    show c (n + 1) - c n = 0
    have : c (n + 1) = c n := by
      simp only [hc_def, hA_succ, hn, add_zero]
    rw [this, Nat.sub_self]
  · -- error bound: each term is the difference of two fractional offsets, each in [0, 1/M)
    set e : ℕ → ℝ := fun n => A n - (c n : ℝ) / M with he_def
    have he0 : ∀ n, 0 ≤ e n := fun n => by
      have h1 : (c n : ℝ) ≤ M * A n := Nat.floor_le (mul_nonneg hMpos.le (by
        simp only [hA_def]; exact Finset.sum_nonneg fun m _ => ha m))
      simp only [he_def]
      rw [sub_nonneg, div_le_iff₀ hMpos]
      linarith
    have he1 : ∀ n, e n < 1 / M := fun n => by
      have h1 : M * A n < (c n : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : A n < ((c n : ℝ) + 1) / M := by
        rw [lt_div_iff₀ hMpos, mul_comm]
        exact h1
      have h3 : ((c n : ℝ) + 1) / M = (c n : ℝ) / M + 1 / M := by ring
      simp only [he_def]
      linarith
    have key : ∀ n, |a n - ((c (n + 1) - c n : ℕ) : ℝ) / M| ≤ 1 / M := fun n => by
      have hle : c n ≤ c (n + 1) := hcmono (Nat.le_succ n)
      rw [Nat.cast_sub hle]
      have heq : a n - ((c (n + 1) : ℝ) - c n) / M = e (n + 1) - e n := by
        simp only [he_def, hA_succ]
        ring
      rw [heq, abs_le]
      constructor
      · linarith [he0 (n + 1), he1 n]
      · linarith [he1 (n + 1), he0 n]
    calc ∑ n ∈ range r, |a n - ((c (n + 1) - c n : ℕ) : ℝ) / M|
        ≤ ∑ _n ∈ range r, (1 / (M : ℝ)) := Finset.sum_le_sum fun n _ => key n
      _ = r / M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Sum of a list-indexed sequence over `range r`, for `r` at least the length of the list. -/
lemma sum_range_getElem?_map {ι β : Type*} [AddCommMonoid β] (g : ι → β) :
    ∀ (l : List ι) (r : ℕ), l.length ≤ r →
      ∑ n ∈ range r, ((l[n]?).map g).getD 0 = (l.map g).sum
  | [], r, _ => by simp
  | a :: t, 0, h => by simp at h
  | a :: t, r + 1, h => by
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, List.map_cons, List.sum_cons]
    rw [sum_range_getElem?_map g t r (by simpa using h), add_comm]


/-! ### Grid slots: a gate or an empty slot -/

section Slots

variable {ι : Type*}

/-- Matrix of a slot: the gate matrix, or `0` for an empty slot. -/
def slotMat (bank : ι → Gate d) (o : Option ι) : Matrix (Fin d) (Fin d) ℝ :=
  o.elim 0 fun i => (bank i).A

/-- Half gradient of a slot: `Aᵢ x`, or `0` for an empty slot. -/
def slotGrad (bank : ι → Gate d) (o : Option ι) (x : Sp d) : Sp d :=
  o.elim 0 fun i => (bank i).grad x

/-- Centred score of a slot: `Fᵢ x`, or `0` for an empty slot. -/
def slotScore (bank : ι → Gate d) (o : Option ι) (x : Sp d) : ℝ :=
  o.elim 0 fun i => (bank i).score x

/-- Slot matrices are positive semidefinite. -/
lemma slotMat_psd (bank : ι → Gate d) (o : Option ι) : (slotMat bank o).PosSemidef := by
  cases o with
  | none => exact Matrix.PosSemidef.zero
  | some i => exact (bank i).psd

/-- The slot matrix acts as the slot half gradient. -/
lemma mulVecE_slotMat (bank : ι → Gate d) (o : Option ι) (x : Sp d) :
    mulVecE (slotMat bank o) x = slotGrad bank o x := by
  cases o with
  | none => simp [slotMat, slotGrad, mulVecE]
  | some i => rfl

/-- The centred score of a slot is `qf - trace` of its matrix. -/
lemma qf_slotMat_sub_trace (bank : ι → Gate d) (o : Option ι) (x : Sp d) :
    qf (slotMat bank o) x - (slotMat bank o).trace = slotScore bank o x := by
  cases o with
  | none => simp [slotMat, slotScore, qf]
  | some i => rfl

/-- A gate slot has squared Frobenius norm one. -/
lemma frob2_slotMat_some (bank : ι → Gate d) (i : ι) : frob2 (slotMat bank (some i)) = 1 :=
  (bank i).frob

/-- Slot half gradients are bounded by `‖x‖`. -/
lemma norm_slotGrad_le_norm (bank : ι → Gate d) (o : Option ι) (x : Sp d) :
    ‖slotGrad bank o x‖ ≤ ‖x‖ := by
  cases o with
  | none => simp [slotGrad]
  | some i => exact norm_grad_le (bank i) x

/-- Slot half gradients are bounded by `L` when all gate gradients are. -/
lemma norm_slotGrad_le (bank : ι → Gate d) (o : Option ι) {x : Sp d} {L : ℝ}
    (hL : ∀ i, ‖(bank i).grad x‖ ≤ L) (hL0 : 0 ≤ L) : ‖slotGrad bank o x‖ ≤ L := by
  cases o with
  | none => simp [slotGrad, hL0]
  | some i => exact hL i

end Slots


/-! ### Grid points and their failure probability -/

section Grid

variable {ι : Type*}

/-- The grid event of a labelled grid point `p`: slot `j` carries gate `(p j).1` (or nothing) with
integer weight `(p j).2`; the weights `(p j).2 / M` sum to one and vanish on empty slots. On this
event every gate in the support has score `≥ -h` and the weighted gradient has norm `≤ 2 L⁻²`. -/
def gridEvent (bank : ι → Gate d) (h L : ℝ) (M : ℕ) {r : ℕ} (p : Fin r → Option ι × ℕ) :
    Set (Sp d) :=
  {x | (∑ j, (p j).2 = M) ∧ (∀ j, (p j).1 = none → (p j).2 = 0) ∧
    (∀ j i, (p j).1 = some i → -h ≤ (bank i).score x) ∧
    ‖∑ j, (((p j).2 : ℝ) / M) • slotGrad bank (p j).1 x‖ ≤ 2 * L⁻¹ ^ 2}

/-- Each grid event has Gaussian probability at most the single-matrix bound of `pen_fail_prob`. -/
lemma gridEvent_measure_le (bank : ι → Gate d) {h L : ℝ} {r M : ℕ} (hr : 1 ≤ r) (hM : 0 < M)
    (hL : 1 ≤ L) (p : Fin r → Option ι × ℕ) :
    γ d (gridEvent bank h L M p) ≤
      ENNReal.ofReal (Real.exp (L ^ 2 * h + 8 - L ^ 2 / (3 * r))) := by
  classical
  by_cases hvalid : (∑ j, (p j).2 = M) ∧ (∀ j, (p j).1 = none → (p j).2 = 0)
  · set w : Fin r → ℝ := fun j => ((p j).2 : ℝ) / M with hw_def
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hw0 : ∀ j, 0 ≤ w j := fun j => by simp only [hw_def]; positivity
    have hwsum : ∑ j, w j = 1 := by
      simp only [hw_def]
      rw [← Finset.sum_div, ← Nat.cast_sum, hvalid.1, div_self hMpos.ne']
    set Q : Matrix (Fin d) (Fin d) ℝ := ∑ j, w j • slotMat bank (p j).1 with hQ_def
    have hQpsd : Q.PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun j _ => (slotMat_psd bank (p j).1).smul (hw0 j)
    have hop : ∀ x : Sp d, ‖mulVecE Q x‖ ≤ ‖x‖ := by
      intro x
      rw [hQ_def, mulVecE_sum_smul]
      calc ‖∑ j, w j • mulVecE (slotMat bank (p j).1) x‖
          ≤ ∑ j, ‖w j • mulVecE (slotMat bank (p j).1) x‖ := norm_sum_le _ _
        _ = ∑ j, w j * ‖slotGrad bank (p j).1 x‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, mulVecE_slotMat, Real.norm_of_nonneg (hw0 j)]
        _ ≤ ∑ j, w j * ‖x‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (norm_slotGrad_le_norm _ _ _)
            (hw0 j)
        _ = ‖x‖ := by rw [← Finset.sum_mul, hwsum, one_mul]
    have hF : 1 ≤ (r : ℝ) * frob2 Q := by
      have h1 := sum_sq_frob_le w (fun j => slotMat bank (p j).1) hw0
        (fun j => slotMat_psd bank (p j).1)
      have h2 : ∑ j, w j ^ 2 * frob2 (slotMat bank (p j).1) = ∑ j, w j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : (p j).1 = none
        · have h0 : w j = 0 := by simp [hw_def, hvalid.2 j hj]
          simp [h0]
        · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hj
          rw [hi, frob2_slotMat_some, mul_one]
      have h3 : (∑ j, w j) ^ 2 ≤ (Finset.univ : Finset (Fin r)).card * ∑ j, w j ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [hwsum, Finset.card_univ, Fintype.card_fin] at h3
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ (r : ℝ) * ∑ j, w j ^ 2 := by simpa using h3
        _ = (r : ℝ) * ∑ j, w j ^ 2 := rfl
        _ ≤ (r : ℝ) * frob2 Q := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left (h2 ▸ h1) (Nat.cast_nonneg r)
    have hsub : gridEvent bank h L M p ⊆
        {x | -h ≤ qf Q x - Q.trace ∧ ‖mulVecE Q x‖ ≤ 2 * L⁻¹ ^ 2} := by
      rintro x ⟨_, hz, hs, hg⟩
      refine ⟨?_, ?_⟩
      · have heq : qf Q x - Q.trace = ∑ j, w j * slotScore bank (p j).1 x := by
          rw [hQ_def, qf_sum_smul, trace_sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← qf_slotMat_sub_trace bank (p j).1 x]
          ring
        rw [heq]
        have hterm : ∀ j, -(w j * h) ≤ w j * slotScore bank (p j).1 x := by
          intro j
          by_cases hj : (p j).1 = none
          · have h0 : w j = 0 := by simp [hw_def, hvalid.2 j hj]
            simp [h0]
          · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hj
            have hss : slotScore bank (p j).1 x = (bank i).score x := by
              rw [hi]
              rfl
            rw [hss]
            have := mul_le_mul_of_nonneg_left (hs j i hi) (hw0 j)
            linarith
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
        have hneg : ∑ j, -(w j * h) = -h := by
          simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, hwsum, one_mul]
        linarith
      · rw [hQ_def, mulVecE_sum_smul]
        simp only [mulVecE_slotMat]
        exact hg
    calc γ d (gridEvent bank h L M p)
        ≤ γ d {x | -h ≤ qf Q x - Q.trace ∧ ‖mulVecE Q x‖ ≤ 2 * L⁻¹ ^ 2} := measure_mono hsub
      _ ≤ ENNReal.ofReal (Real.exp (L ^ 2 * h + 8 - L ^ 2 / (3 * r))) :=
          pen_fail_prob Q hQpsd hop hr hF hL
  · have hempty : gridEvent bank h L M p = ∅ := by
      ext x
      simp only [gridEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hvalid ⟨hx.1, hx.2.1⟩
    rw [hempty, measure_empty]
    exact zero_le

end Grid


/-! ### Covering a bad point by a grid event -/

/-- A point where some convex combination of at most `r` near gates has small weighted gradient
lies in the grid event of a rounded labelled grid point with `M` slots of size `1/M`. -/
lemma bad_mem_grid (bank : ι → Gate d) {r M : ℕ} {L h : ℝ} (hM : 0 < M) (hL : 1 ≤ L)
    (hMge : (r : ℝ) * L ^ 3 ≤ M) (x : Sp d)
    (hx : (∀ i, ‖(bank i).grad x‖ ≤ L) ∧ ∃ S : Finset ι, S.Nonempty ∧ S.card ≤ r ∧
      ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i ∈ S, α i = 1 ∧ (∀ i ∈ S, -h ≤ (bank i).score x) ∧
        ‖∑ i ∈ S, α i • (bank i).grad x‖ < L⁻¹ ^ 2) :
    ∃ p : Fin r → Option ι × ℕ, (∀ j, (p j).2 < M + 1) ∧ x ∈ gridEvent bank h L M p := by
  obtain ⟨hgrad, S, -, hcard, α, hα0, hαsum, hscore, hnorm⟩ := hx
  have hL0 : (0 : ℝ) < L := by linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set l := S.toList with hl_def
  have hlen : l.length ≤ r := by rw [hl_def, Finset.length_toList]; exact hcard
  set a : ℕ → ℝ := fun n => ((l[n]?).map α).getD 0 with ha_def
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    simp only [ha_def]
    cases l[n]? with
    | none => simp
    | some i => simp [hα0 i]
  have hasum : ∑ n ∈ range r, a n = 1 := by
    show ∑ n ∈ range r, ((l[n]?).map α).getD 0 = 1
    rw [sum_range_getElem?_map α l r hlen, hl_def, Finset.sum_map_toList, hαsum]
  obtain ⟨k, hksum, hk0, hkerr⟩ := round_exists a ha0 r M hM hasum
  refine ⟨fun j => (l[(j : ℕ)]?, k j), fun j => ?_, ?_⟩
  · show k j < M + 1
    have hle : k j ≤ ∑ n ∈ range r, k n :=
      Finset.single_le_sum (f := k) (fun n _ => Nat.zero_le _) (Finset.mem_range.mpr j.2)
    rw [hksum] at hle
    omega
  · simp only [gridEvent, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_eq_sum_range (fun n => k n) r]
      exact hksum
    · intro j hj
      apply hk0
      show ((l[(j : ℕ)]?).map α).getD 0 = 0
      rw [hj]
      rfl
    · intro j i hi
      have hmem : i ∈ l := List.mem_of_getElem? hi
      rw [hl_def, Finset.mem_toList] at hmem
      exact hscore i hmem
    · have hGa : ∀ n : ℕ, a n • slotGrad bank (l[n]?) x =
          ((l[n]?).map fun i => α i • (bank i).grad x).getD 0 := by
        intro n
        cases hn : l[n]? with
        | none => simp [slotGrad, ha_def, hn]
        | some i => simp [slotGrad, ha_def, hn]
      have hsumG : ∑ j : Fin r, a j • slotGrad bank (l[(j : ℕ)]?) x =
          ∑ i ∈ S, α i • (bank i).grad x := by
        rw [Fin.sum_univ_eq_sum_range (fun n => a n • slotGrad bank (l[n]?) x) r]
        simp only [hGa]
        rw [sum_range_getElem?_map (fun i => α i • (bank i).grad x) l r hlen, hl_def,
          Finset.sum_map_toList]
      have hdecomp : ∑ j : Fin r, ((k j : ℝ) / M) • slotGrad bank (l[(j : ℕ)]?) x =
          ∑ j : Fin r, a j • slotGrad bank (l[(j : ℕ)]?) x +
            ∑ j : Fin r, (((k j : ℝ) / M) - a j) • slotGrad bank (l[(j : ℕ)]?) x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_smul]
        congr 1
        ring
      have hnormE : ‖∑ j : Fin r, (((k j : ℝ) / M) - a j) • slotGrad bank (l[(j : ℕ)]?) x‖ ≤
          L * (r / M) := by
        calc ‖∑ j : Fin r, (((k j : ℝ) / M) - a j) • slotGrad bank (l[(j : ℕ)]?) x‖
            ≤ ∑ j : Fin r, ‖(((k j : ℝ) / M) - a j) • slotGrad bank (l[(j : ℕ)]?) x‖ :=
              norm_sum_le _ _
          _ = ∑ j : Fin r, |a j - (k j : ℝ) / M| * ‖slotGrad bank (l[(j : ℕ)]?) x‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          _ ≤ ∑ j : Fin r, |a j - (k j : ℝ) / M| * L :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (norm_slotGrad_le bank _ hgrad hL0.le) (abs_nonneg _)
          _ = (∑ j : Fin r, |a j - (k j : ℝ) / M|) * L := by rw [Finset.sum_mul]
          _ ≤ (r / M) * L := by
              apply mul_le_mul_of_nonneg_right _ hL0.le
              rw [Fin.sum_univ_eq_sum_range (fun n => |a n - (k n : ℝ) / M|) r]
              exact hkerr
          _ = L * (r / M) := mul_comm _ _
      have hrM : (r : ℝ) / M ≤ 1 / L ^ 3 := by
        rw [div_le_div_iff₀ hMpos (by positivity), one_mul]
        linarith
      have hbound : L * (r / M) ≤ L⁻¹ ^ 2 := by
        calc L * (r / M) ≤ L * (1 / L ^ 3) := mul_le_mul_of_nonneg_left hrM hL0.le
          _ = L⁻¹ ^ 2 := by field_simp
      rw [hdecomp, hsumG]
      calc ‖∑ i ∈ S, α i • (bank i).grad x +
            ∑ j : Fin r, (((k j : ℝ) / M) - a j) • slotGrad bank (l[(j : ℕ)]?) x‖
          ≤ ‖∑ i ∈ S, α i • (bank i).grad x‖ +
            ‖∑ j : Fin r, (((k j : ℝ) / M) - a j) • slotGrad bank (l[(j : ℕ)]?) x‖ :=
            norm_add_le _ _
        _ ≤ L⁻¹ ^ 2 + L⁻¹ ^ 2 := add_le_add hnorm.le (hnormE.trans hbound)
        _ = 2 * L⁻¹ ^ 2 := by ring


end ConvexSep

open ConvexSep in
theorem convex_sep_fail_prob {d : ℕ} {ι : Type*} [Fintype ι] (bank : ι → Gate d) {r : ℕ}
    (hr : 1 ≤ r) {L h : ℝ} (hL : 1 ≤ L) (hh : 0 ≤ h) :
    γ d {x | (∀ i, ‖(bank i).grad x‖ ≤ L) ∧ ∃ S : Finset ι, S.Nonempty ∧ S.card ≤ r ∧
        ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i ∈ S, α i = 1 ∧ (∀ i ∈ S, -h ≤ (bank i).score x) ∧
          ‖∑ i ∈ S, α i • (bank i).grad x‖ < L⁻¹ ^ 2} ≤
      ENNReal.ofReal ((Fintype.card ι + 1) ^ r * (r * L ^ 3 + 2) ^ r *
        Real.exp (L ^ 2 * h + 8 - L ^ 2 / (3 * r))) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set M : ℕ := ⌈(r : ℝ) * L ^ 3⌉₊ with hM_def
  have hMpos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hMge : (r : ℝ) * L ^ 3 ≤ M := Nat.le_ceil _
  have hMlt : (M : ℝ) < r * L ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  set T : Finset (Fin r → Option ι × ℕ) :=
    Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Option ι)) ×ˢ Finset.range (M + 1)
    with hT_def
  have hcover : {x | (∀ i, ‖(bank i).grad x‖ ≤ L) ∧ ∃ S : Finset ι, S.Nonempty ∧ S.card ≤ r ∧
      ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i ∈ S, α i = 1 ∧ (∀ i ∈ S, -h ≤ (bank i).score x) ∧
        ‖∑ i ∈ S, α i • (bank i).grad x‖ < L⁻¹ ^ 2} ⊆
      ⋃ p ∈ T, ConvexSep.gridEvent bank h L M p := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := ConvexSep.bad_mem_grid bank hMpos hL hMge x hx
    simp only [Set.mem_iUnion]
    refine ⟨p, ?_, hxp⟩
    rw [hT_def, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_product]
    exact ⟨Finset.mem_univ _, Finset.mem_range.mpr (hp j)⟩
  have hcard : T.card = ((Fintype.card ι + 1) * (M + 1)) ^ r := by
    rw [hT_def, Fintype.card_piFinset]
    simp [Finset.card_product, Finset.card_univ, Fintype.card_option, Finset.card_range]
  set E : ℝ := Real.exp (L ^ 2 * h + 8 - L ^ 2 / (3 * r)) with hE_def
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  calc γ d {x | (∀ i, ‖(bank i).grad x‖ ≤ L) ∧ ∃ S : Finset ι, S.Nonempty ∧ S.card ≤ r ∧
        ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i ∈ S, α i = 1 ∧ (∀ i ∈ S, -h ≤ (bank i).score x) ∧
          ‖∑ i ∈ S, α i • (bank i).grad x‖ < L⁻¹ ^ 2}
      ≤ γ d (⋃ p ∈ T, ConvexSep.gridEvent bank h L M p) := measure_mono hcover
    _ ≤ ∑ p ∈ T, γ d (ConvexSep.gridEvent bank h L M p) := measure_biUnion_finset_le T _
    _ ≤ ∑ _p ∈ T, ENNReal.ofReal E :=
        Finset.sum_le_sum fun p _ => ConvexSep.gridEvent_measure_le bank hr hMpos hL p
    _ = ENNReal.ofReal (T.card * E) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((Fintype.card ι + 1) ^ r * (r * L ^ 3 + 2) ^ r * E) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hcard]
        have hpow : ((M : ℝ) + 1) ^ r ≤ (r * L ^ 3 + 2) ^ r :=
          pow_le_pow_left₀ (by positivity) (by linarith) r
        have hcard' : (((Fintype.card ι + 1) * (M + 1)) ^ r : ℕ) =
            ((Fintype.card ι : ℝ) + 1) ^ r * ((M : ℝ) + 1) ^ r := by
          push_cast
          rw [mul_pow]
        rw [hcard']
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) hE0

end GwExponent
