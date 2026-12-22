-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Lemmas
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Basic

/-!
# Tail bounds for gradients and scores

Both bounds are exact Chernoff bounds for Gaussian quadratic forms, read off from the
chi-square moment-generating function of TauCeti
(`TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian`): for a symmetric `B` with eigenvalues
`λⱼ` and `2tλⱼ < 1`, `E exp (t ⟪x, B x⟫) = ∏ⱼ (1 - 2tλⱼ)^(-1/2)` under the standard Gaussian.

* `grad_tail`: `‖A x‖² = ⟪x, A² x⟫` with `A²` positive semidefinite, eigenvalues `μⱼ ∈ [0, 1]`
  and `∑ μⱼ = ‖A‖_F² ≤ 1`. At parameter `s = (1 - L⁻²)/2` the product is at most
  `(1 - 2s)^(-1/2) = L` (Weierstrass product inequality), so `P(‖A x‖ > L) ≤ L exp(-s L²)
  ≤ exp(-(L-1)²/2)` using `log L ≤ L - 1`.
* `score_tail`: `F(x) = ⟪x, A x⟫ - tr A` with eigenvalues `λⱼ ∈ [0, 1]`, `∑ λⱼ² = 1`. Upper tail at
  `s = 1/3`: each factor `e^{-sλⱼ} (1 - 2sλⱼ)^(-1/2) ≤ exp(3 (sλⱼ)²)`, so the Chernoff bound is
  `exp(-4t/3 + 1/3) ≤ e^{-t}` for `t ≥ 1`. Lower tail at parameter `-t`: each factor
  `e^{tλⱼ}(1 + 2tλⱼ)^(-1/2) ≤ exp(2 (tλⱼ)²)`, so the bound is `exp(-2t²) ≤ e^{-t}`.
  The two tails give the factor `2`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Matrix

namespace GwExponent

variable {d : ℕ}

/-! ### Scalar inequalities -/

/-- Second-order bound on `-log (1 - x)`: `-log (1 - x) - x ≤ x² / (2 (1 - x))` for `0 ≤ x < 1`,
from the power series of `-log (1 - x)` and `1/k ≤ 1/2`. -/
private lemma neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1 - x) - x ≤ x ^ 2 / (2 * (1 - x)) := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have h1 := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one habs)
  have h2 : HasSum (fun n : ℕ => x ^ 2 / 2 * x ^ n) (x ^ 2 / 2 * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 hx1).mul_left _
  have key := hasSum_le (fun n : ℕ => ?_) h1 h2
  · simp only [Finset.sum_range_one, pow_one, zero_add] at key
    have e : x ^ 2 / 2 * (1 - x)⁻¹ = x ^ 2 / (2 * (1 - x)) := by field_simp
    linarith
  · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hxn : 0 ≤ x ^ 2 * x ^ n := by positivity
    have e : x ^ (n + 1 + 1) = x ^ 2 * x ^ n := by ring
    rw [e]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- Scalar bound for the upper tail: `exp (-v) (1 - 2v)^(-1/2) ≤ exp (3 v²)` for `0 ≤ v ≤ 1/3`. -/
private lemma exp_neg_mul_rpow_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 3) :
    Real.exp (-v) * (1 - 2 * v) ^ (-1 / 2 : ℝ) ≤ Real.exp (3 * v ^ 2) := by
  have hpos : 0 < 1 - 2 * v := by linarith
  rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, Real.exp_le_exp]
  have h := neg_log_one_sub_sub_le (x := 2 * v) (by linarith) (by linarith)
  have e : (2 * v) ^ 2 / (2 * (1 - 2 * v)) = 2 * (v ^ 2 / (1 - 2 * v)) := by
    field_simp
  have h4 : v ^ 2 / (1 - 2 * v) ≤ 3 * v ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg (sq_nonneg v) (by linarith : (0 : ℝ) ≤ 1 - 3 * v)]
  linarith

/-- Scalar bound for the lower tail: `exp v (1 + 2v)^(-1/2) ≤ exp (2 v²)` for `0 ≤ v`. -/
private lemma exp_mul_rpow_neg_le {v : ℝ} (hv0 : 0 ≤ v) :
    Real.exp v * (1 + 2 * v) ^ (-1 / 2 : ℝ) ≤ Real.exp (2 * v ^ 2) := by
  have hpos : 0 < 1 + 2 * v := by linarith
  rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, Real.exp_le_exp]
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have e : 1 - (1 + 2 * v)⁻¹ = 2 * (v / (1 + 2 * v)) := by
    field_simp
    ring
  have h5 : v - 2 * v ^ 2 ≤ v / (1 + 2 * v) := by
    rw [le_div_iff₀ hpos]
    nlinarith [pow_nonneg hv0 3]
  linarith

/-- Weierstrass product inequality `1 - ∑ cᵢ ≤ ∏ (1 - cᵢ)` for `cᵢ ∈ [0, 1]`. -/
private lemma one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ c i) (h1 : ∀ i ∈ s, c i ≤ 1) :
    1 - ∑ i ∈ s, c i ≤ ∏ i ∈ s, (1 - c i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hS : 0 ≤ ∑ i ∈ s, c i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    nlinarith [mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ 1 - c a),
      mul_nonneg ha0 hS]

/-! ### Spectral facts for gate matrices -/

/-- For a symmetric matrix, `tr (A²) = ∑ᵢⱼ Aᵢⱼ²`. -/
private lemma trace_mul_self_eq_frob2 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.transpose = A) :
    (A * A).trace = frob2 A := by
  have hsym : ∀ i k, A k i = A i k := fun i k => by
    simpa using congrFun (congrFun hA i) k
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, frob2, sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hsym i k]

/-- The sum of the squared eigenvalues of a symmetric matrix is its squared Frobenius norm. -/
private lemma sum_eigenvalues_sq {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hS : A.transpose = A) :
    ∑ j, hA.eigenvalues j ^ 2 = frob2 A := by
  have h := hA.trace_pow_eq_sum_eigenvalues_pow (𝕜 := ℝ) 2
  simp only [RCLike.ofReal_real_eq_id, id] at h
  rw [← trace_mul_self_eq_frob2 hS, ← h, pow_two]

/-- The quadratic form of a matrix is its Euclidean quadratic form. -/
private lemma qf_eq_inner (A : Matrix (Fin d) (Fin d) ℝ) (x : Sp d) :
    qf A x = inner ℝ x (A.toEuclideanLin x) := by
  simp [qf, Matrix.toEuclideanLin, PiLp.inner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc]

/-- The Euclidean inner product of two coordinate vectors is the dot product. -/
private lemma inner_toLp_toLp (u v : Fin d → ℝ) :
    inner ℝ (WithLp.toLp 2 u : Sp d) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- The inner product of `x` with a coordinate vector is the dot product with `x`. -/
private lemma inner_left_toLp (x : Sp d) (v : Fin d → ℝ) :
    inner ℝ x (WithLp.toLp 2 v) = x.ofLp ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- `‖A x‖² = ⟪x, A² x⟫` for a symmetric matrix. -/
private lemma norm_sq_mulVecE {A : Matrix (Fin d) (Fin d) ℝ} (hS : A.transpose = A) (x : Sp d) :
    ‖mulVecE A x‖ ^ 2 = inner ℝ x ((A * A).toEuclideanLin x) := by
  have hadj : ∀ y z : Fin d → ℝ, y ⬝ᵥ (A *ᵥ z) = (A *ᵥ y) ⬝ᵥ z := by
    intro y z
    rw [Matrix.dotProduct_mulVec]
    congr 1
    conv_lhs => rw [← hS]
    exact Matrix.vecMul_transpose A y
  have hθ : (A * A).toEuclideanLin x = WithLp.toLp 2 (A *ᵥ (A *ᵥ x.ofLp)) := by
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [← real_inner_self_eq_norm_sq, hθ, mulVecE, inner_left_toLp, inner_toLp_toLp,
    hadj x.ofLp (A *ᵥ x.ofLp)]

/-- Sums of the form `∏ (1 - 2 t λⱼ)^(-1/2)` written as an exponential of a sum of logarithms. -/
private lemma prod_rpow_neg_half_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∏ i ∈ s, f i ^ (-1 / 2 : ℝ) = Real.exp (∑ i ∈ s, -(1 / 2) * Real.log (f i)) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Real.rpow_def_of_pos (hf i hi)]
  congr 1
  ring

/-! ### Tail bounds -/

theorem grad_tail (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (hF : frob2 A ≤ 1) {L : ℝ}
    (hL : 1 ≤ L) :
    γ d {x | L < ‖mulVecE A x‖} ≤ ENNReal.ofReal (Real.exp (-(L - 1) ^ 2 / 2)) := by
  have hA' : A.transpose = A := hA
  have hL0 : 0 < L := by linarith
  -- `Θ = A²` is positive semidefinite; its eigenvalues `μⱼ` lie in `[0, 1]` and sum to `‖A‖_F² ≤ 1`
  have hΘpsd : (A * A).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hA'] at h
  have hΘh : (A * A).IsHermitian := hΘpsd.isHermitian
  have hμ0 : ∀ j, 0 ≤ hΘh.eigenvalues j := fun j => hΘpsd.eigenvalues_nonneg j
  have hμsum : ∑ j, hΘh.eigenvalues j = frob2 A := by
    rw [← trace_mul_self_eq_frob2 hA', hΘh.trace_eq_sum_eigenvalues]
    simp
  have hμle : ∀ j, hΘh.eigenvalues j ≤ 1 := fun j => by
    have h1 : hΘh.eigenvalues j ≤ ∑ i, hΘh.eigenvalues i :=
      Finset.single_le_sum (fun i _ => hμ0 i) (Finset.mem_univ j)
    linarith
  -- Chernoff parameter `s = (1 - L⁻²)/2`, so `1 - 2s = L⁻²` and `0 ≤ s < 1/2`
  set s : ℝ := (1 - 1 / L ^ 2) / 2 with hs_def
  have hLinv : 0 < 1 / L ^ 2 := by positivity
  have hLinv1 : 1 / L ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hs0 : 0 ≤ s := by rw [hs_def]; linarith
  have h12s : 1 - 2 * s = 1 / L ^ 2 := by rw [hs_def]; ring
  have hdom : ∀ j, 2 * s * hΘh.eigenvalues j < 1 := fun j => by
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr (hμle j)), hμ0 j]
  have hmgf : mgf (fun x : Sp d => inner ℝ x ((A * A).toEuclideanLin x)) (γ d) s =
      ∏ j, (1 - 2 * s * hΘh.eigenvalues j) ^ (-1 / 2 : ℝ) :=
    TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hΘh hdom
  have hint : Integrable (fun x : Sp d => Real.exp (s * inner ℝ x ((A * A).toEuclideanLin x)))
      (γ d) :=
    (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff hΘh s).mpr hdom
  -- the product is at most `L`
  have hpos : ∀ j, 0 < 1 - 2 * s * hΘh.eigenvalues j := fun j => by linarith [hdom j]
  have hprod_le : ∏ j, (1 - 2 * s * hΘh.eigenvalues j) ^ (-1 / 2 : ℝ) ≤ L := by
    have hE := prod_rpow_neg_half_eq Finset.univ (fun j => 1 - 2 * s * hΘh.eigenvalues j)
      (fun j _ => hpos j)
    have hlog : ∑ j, -(1 / 2 : ℝ) * Real.log (1 - 2 * s * hΘh.eigenvalues j) =
        -(1 / 2) * Real.log (∏ j, (1 - 2 * s * hΘh.eigenvalues j)) := by
      rw [Real.log_prod (fun j _ => (hpos j).ne'), Finset.mul_sum]
    have hP : 1 - 2 * s ≤ ∏ j, (1 - 2 * s * hΘh.eigenvalues j) := by
      have hc0 : ∀ j, 0 ≤ 2 * s * hΘh.eigenvalues j := fun j => by
        have := hμ0 j
        positivity
      have hc1 : ∀ j, 2 * s * hΘh.eigenvalues j ≤ 1 := fun j => by linarith [hdom j]
      have h : 1 - ∑ j, 2 * s * hΘh.eigenvalues j ≤ ∏ j, (1 - 2 * s * hΘh.eigenvalues j) :=
        one_sub_sum_le_prod Finset.univ (fun j => 2 * s * hΘh.eigenvalues j)
          (fun j _ => hc0 j) (fun j _ => hc1 j)
      have hsum' : ∑ j, 2 * s * hΘh.eigenvalues j ≤ 2 * s := by
        rw [← Finset.mul_sum, hμsum]
        nlinarith [mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ 2 * s)]
      linarith
    have hlogle : Real.log (1 - 2 * s) ≤ Real.log (∏ j, (1 - 2 * s * hΘh.eigenvalues j)) :=
      Real.log_le_log (by linarith) hP
    have hlogs : Real.log (1 - 2 * s) = -(2 * Real.log L) := by
      rw [h12s, one_div, Real.log_inv, Real.log_pow]
      push_cast
      ring
    rw [hE, hlog]
    have hle : -(1 / 2 : ℝ) * Real.log (∏ j, (1 - 2 * s * hΘh.eigenvalues j)) ≤ Real.log L := by
      linarith
    calc Real.exp (-(1 / 2 : ℝ) * Real.log (∏ j, (1 - 2 * s * hΘh.eigenvalues j)))
        ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr hle
      _ = L := Real.exp_log hL0
  -- Chernoff bound for `‖A x‖² ≥ L²`
  have hchern := measure_ge_le_exp_mul_mgf (μ := γ d)
    (X := fun x : Sp d => inner ℝ x ((A * A).toEuclideanLin x)) (L ^ 2) hs0 hint
  rw [hmgf] at hchern
  have hsub : {x : Sp d | L < ‖mulVecE A x‖} ⊆
      {x | L ^ 2 ≤ inner ℝ x ((A * A).toEuclideanLin x)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← norm_sq_mulVecE hA' x]
    nlinarith [norm_nonneg (mulVecE A x)]
  have hsL : -s * L ^ 2 = -((L ^ 2 - 1) / 2) := by
    rw [hs_def]
    field_simp
  have hfinal : Real.exp (-s * L ^ 2) * L ≤ Real.exp (-(L - 1) ^ 2 / 2) := by
    have e : Real.exp (-s * L ^ 2) * L = Real.exp (-s * L ^ 2 + Real.log L) := by
      rw [Real.exp_add, Real.exp_log hL0]
    rw [e]
    apply Real.exp_le_exp.mpr
    have hlogL : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hL0
    have hid : -(L - 1) ^ 2 / 2 = -((L ^ 2 - 1) / 2) + (L - 1) := by ring
    linarith
  have hreal : (γ d).real {x | L < ‖mulVecE A x‖} ≤ Real.exp (-(L - 1) ^ 2 / 2) :=
    calc (γ d).real {x | L < ‖mulVecE A x‖}
        ≤ (γ d).real {x | L ^ 2 ≤ inner ℝ x ((A * A).toEuclideanLin x)} := measureReal_mono hsub
      _ ≤ Real.exp (-s * L ^ 2) * ∏ j, (1 - 2 * s * hΘh.eigenvalues j) ^ (-1 / 2 : ℝ) := hchern
      _ ≤ Real.exp (-s * L ^ 2) * L :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ ≤ Real.exp (-(L - 1) ^ 2 / 2) := hfinal
  calc γ d {x | L < ‖mulVecE A x‖} = ENNReal.ofReal ((γ d).real {x | L < ‖mulVecE A x‖}) :=
        by rw [ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-(L - 1) ^ 2 / 2)) := ENNReal.ofReal_le_ofReal hreal

theorem score_tail (g : Gate d) {t : ℝ} (ht : 1 ≤ t) :
    γ d {x | 4 * t < |g.score x|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  have ht0 : 0 ≤ t := by linarith
  have hA : g.A.IsHermitian := g.psd.isHermitian
  have hA' : g.A.transpose = g.A := by
    have h : g.A.conjTranspose = g.A := hA
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hl0 : ∀ j, 0 ≤ hA.eigenvalues j := fun j => g.psd.eigenvalues_nonneg j
  have hsq : ∑ j, hA.eigenvalues j ^ 2 = 1 := by
    rw [sum_eigenvalues_sq hA hA', g.frob]
  have hl1 : ∀ j, hA.eigenvalues j ≤ 1 := fun j => by
    have h1 : hA.eigenvalues j ^ 2 ≤ ∑ i, hA.eigenvalues i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [hl0 j]
  have htr : ∑ j, hA.eigenvalues j = g.A.trace := by
    rw [hA.trace_eq_sum_eigenvalues]
    simp
  have hscore : ∀ x : Sp d, g.score x = inner ℝ x (g.A.toEuclideanLin x) - g.A.trace := by
    intro x
    rw [Gate.score, qf_eq_inner]
  -- upper tail: `F > 4t` forces `Q ≥ 4t + tr A`, where `Q x = ⟪x, A x⟫`; Chernoff at `s = 1/3`
  have hint_up : Integrable
      (fun x : Sp d => Real.exp ((1 / 3 : ℝ) * inner ℝ x (g.A.toEuclideanLin x))) (γ d) :=
    (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff hA (1 / 3)).mpr
      (fun j => by linarith [hl1 j, hl0 j])
  have hup : (γ d).real {x | 4 * t + g.A.trace ≤ inner ℝ x (g.A.toEuclideanLin x)} ≤
      Real.exp (-t) := by
    have hc := measure_ge_le_exp_mul_mgf (μ := γ d)
      (X := fun x : Sp d => inner ℝ x (g.A.toEuclideanLin x)) (4 * t + g.A.trace)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) hint_up
    have hm := TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hA (t := 1 / 3)
      (fun j => by linarith [hl1 j, hl0 j])
    rw [hm] at hc
    refine hc.trans ?_
    have hsplit : -(1 / 3 : ℝ) * (4 * t + g.A.trace) =
        -(4 * t / 3) + ∑ j, -(1 / 3 : ℝ) * hA.eigenvalues j := by
      rw [← htr, ← Finset.mul_sum]
      ring
    have hterm : ∀ j, Real.exp (-(1 / 3 : ℝ) * hA.eigenvalues j) *
        (1 - 2 * (1 / 3 : ℝ) * hA.eigenvalues j) ^ (-1 / 2 : ℝ) ≤
        Real.exp (3 * ((1 / 3 : ℝ) * hA.eigenvalues j) ^ 2) := by
      intro j
      have h := exp_neg_mul_rpow_le (v := (1 / 3 : ℝ) * hA.eigenvalues j)
        (mul_nonneg (by norm_num) (hl0 j)) (by linarith [hl1 j])
      have e1 : -(1 / 3 : ℝ) * hA.eigenvalues j = -((1 / 3 : ℝ) * hA.eigenvalues j) := by ring
      have e2 : (1 : ℝ) - 2 * (1 / 3 : ℝ) * hA.eigenvalues j =
          1 - 2 * ((1 / 3 : ℝ) * hA.eigenvalues j) := by ring
      rw [e1, e2]
      exact h
    have hp3 : ∀ j, 0 ≤ 1 - 2 * (1 / 3 : ℝ) * hA.eigenvalues j := fun j => by
      linarith [hl1 j]
    have hprodle : ∏ j, (Real.exp (-(1 / 3 : ℝ) * hA.eigenvalues j) *
        (1 - 2 * (1 / 3 : ℝ) * hA.eigenvalues j) ^ (-1 / 2 : ℝ)) ≤
        ∏ j, Real.exp (3 * ((1 / 3 : ℝ) * hA.eigenvalues j) ^ 2) :=
      Finset.prod_le_prod₀
        (fun j _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hp3 j) _))
        (fun j _ => hterm j)
    have hsum3 : ∑ j, 3 * ((1 / 3 : ℝ) * hA.eigenvalues j) ^ 2 = 1 / 3 := by
      have e : ∀ j, 3 * ((1 / 3 : ℝ) * hA.eigenvalues j) ^ 2 = (1 / 3) * hA.eigenvalues j ^ 2 :=
        fun j => by ring
      rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.mul_sum, hsq]
      norm_num
    have hexp : ∏ j, Real.exp (3 * ((1 / 3 : ℝ) * hA.eigenvalues j) ^ 2) = Real.exp (1 / 3) := by
      rw [← Real.exp_sum, hsum3]
    have heq : Real.exp (-(1 / 3 : ℝ) * (4 * t + g.A.trace)) *
        ∏ j, (1 - 2 * (1 / 3 : ℝ) * hA.eigenvalues j) ^ (-1 / 2 : ℝ) =
        Real.exp (-(4 * t / 3)) * ∏ j, (Real.exp (-(1 / 3 : ℝ) * hA.eigenvalues j) *
          (1 - 2 * (1 / 3 : ℝ) * hA.eigenvalues j) ^ (-1 / 2 : ℝ)) := by
      rw [hsplit, Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]
      ring
    rw [heq]
    calc Real.exp (-(4 * t / 3)) * ∏ j, (Real.exp (-(1 / 3 : ℝ) * hA.eigenvalues j) *
          (1 - 2 * (1 / 3 : ℝ) * hA.eigenvalues j) ^ (-1 / 2 : ℝ))
        ≤ Real.exp (-(4 * t / 3)) * ∏ j, Real.exp (3 * ((1 / 3 : ℝ) * hA.eigenvalues j) ^ 2) :=
          mul_le_mul_of_nonneg_left hprodle (Real.exp_pos _).le
      _ = Real.exp (-(4 * t / 3) + 1 / 3) := by rw [hexp, Real.exp_add]
      _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  -- lower tail: `F < -4t` forces `Q ≤ tr A - 4t`; Chernoff at parameter `-t`
  have hint_dn : Integrable
      (fun x : Sp d => Real.exp (-t * inner ℝ x (g.A.toEuclideanLin x))) (γ d) :=
    (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff hA (-t)).mpr
      (fun j => by nlinarith [mul_nonneg ht0 (hl0 j)])
  have hdn : (γ d).real {x | inner ℝ x (g.A.toEuclideanLin x) ≤ g.A.trace - 4 * t} ≤
      Real.exp (-t) := by
    have hc := measure_le_le_exp_mul_mgf (μ := γ d)
      (X := fun x : Sp d => inner ℝ x (g.A.toEuclideanLin x)) (g.A.trace - 4 * t)
      (by linarith : -t ≤ 0) hint_dn
    have hm := TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hA (t := -t)
      (fun j => by nlinarith [mul_nonneg ht0 (hl0 j)])
    rw [hm] at hc
    refine hc.trans ?_
    have hsplit : -(-t) * (g.A.trace - 4 * t) = -(4 * t ^ 2) + ∑ j, t * hA.eigenvalues j := by
      rw [← htr, ← Finset.mul_sum]
      ring
    have hterm : ∀ j, Real.exp (t * hA.eigenvalues j) *
        (1 - 2 * (-t) * hA.eigenvalues j) ^ (-1 / 2 : ℝ) ≤
        Real.exp (2 * (t * hA.eigenvalues j) ^ 2) := by
      intro j
      have e : (1 : ℝ) - 2 * (-t) * hA.eigenvalues j = 1 + 2 * (t * hA.eigenvalues j) := by ring
      rw [e]
      exact exp_mul_rpow_neg_le (mul_nonneg ht0 (hl0 j))
    have hpd : ∀ j, 0 ≤ 1 - 2 * (-t) * hA.eigenvalues j := fun j => by
      nlinarith [mul_nonneg ht0 (hl0 j)]
    have hprodle : ∏ j, (Real.exp (t * hA.eigenvalues j) *
        (1 - 2 * (-t) * hA.eigenvalues j) ^ (-1 / 2 : ℝ)) ≤
        ∏ j, Real.exp (2 * (t * hA.eigenvalues j) ^ 2) :=
      Finset.prod_le_prod₀
        (fun j _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hpd j) _))
        (fun j _ => hterm j)
    have hsum2 : ∑ j, 2 * (t * hA.eigenvalues j) ^ 2 = 2 * t ^ 2 := by
      have e : ∀ j, 2 * (t * hA.eigenvalues j) ^ 2 = (2 * t ^ 2) * hA.eigenvalues j ^ 2 :=
        fun j => by ring
      rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.mul_sum, hsq, mul_one]
    have hexp : ∏ j, Real.exp (2 * (t * hA.eigenvalues j) ^ 2) = Real.exp (2 * t ^ 2) := by
      rw [← Real.exp_sum, hsum2]
    have heq : Real.exp (-(-t) * (g.A.trace - 4 * t)) *
        ∏ j, (1 - 2 * (-t) * hA.eigenvalues j) ^ (-1 / 2 : ℝ) =
        Real.exp (-(4 * t ^ 2)) * ∏ j, (Real.exp (t * hA.eigenvalues j) *
          (1 - 2 * (-t) * hA.eigenvalues j) ^ (-1 / 2 : ℝ)) := by
      rw [hsplit, Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]
      ring
    rw [heq]
    calc Real.exp (-(4 * t ^ 2)) * ∏ j, (Real.exp (t * hA.eigenvalues j) *
          (1 - 2 * (-t) * hA.eigenvalues j) ^ (-1 / 2 : ℝ))
        ≤ Real.exp (-(4 * t ^ 2)) * ∏ j, Real.exp (2 * (t * hA.eigenvalues j) ^ 2) :=
          mul_le_mul_of_nonneg_left hprodle (Real.exp_pos _).le
      _ = Real.exp (-(4 * t ^ 2) + 2 * t ^ 2) := by rw [hexp, Real.exp_add]
      _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
  -- split the two-sided event
  have hsub : {x : Sp d | 4 * t < |g.score x|} ⊆
      {x | 4 * t + g.A.trace ≤ inner ℝ x (g.A.toEuclideanLin x)} ∪
        {x | inner ℝ x (g.A.toEuclideanLin x) ≤ g.A.trace - 4 * t} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rw [hscore] at hx
    rcases lt_abs.mp hx with h | h
    · left
      linarith
    · right
      linarith
  have hsub' : (γ d).real {x | 4 * t < |g.score x|} ≤ 2 * Real.exp (-t) :=
    calc (γ d).real {x | 4 * t < |g.score x|}
        ≤ (γ d).real ({x | 4 * t + g.A.trace ≤ inner ℝ x (g.A.toEuclideanLin x)} ∪
            {x | inner ℝ x (g.A.toEuclideanLin x) ≤ g.A.trace - 4 * t}) := measureReal_mono hsub
      _ ≤ (γ d).real {x | 4 * t + g.A.trace ≤ inner ℝ x (g.A.toEuclideanLin x)} +
            (γ d).real {x | inner ℝ x (g.A.toEuclideanLin x) ≤ g.A.trace - 4 * t} :=
          measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-t) := by linarith
  calc γ d {x | 4 * t < |g.score x|} = ENNReal.ofReal ((γ d).real {x | 4 * t < |g.score x|}) :=
        by rw [ofReal_measureReal]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-t)) := ENNReal.ofReal_le_ofReal hsub'

end GwExponent
