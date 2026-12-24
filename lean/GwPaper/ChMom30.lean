-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs
import GwPaper.ChGaussMom
import GwPaper.ChIntHad

/-!
# Ch: `L^30` norms of the diagonal entries `e_i` (U7 Lemma T3(ii))

`‖e_i‖₃₀ ≤ r + ‖a_i‖₃₀ + ‖R_i‖₃₀/ȳ` for `r ≥ ȳ`, `‖a_i‖₃₀ = √Var(a_i) (29!!)^{1/30}`,
`‖R_i‖₃₀ = (E (χ²₃)^{30})^{1/30} = (Π_{k<30} (3 + 2k))^{1/30}`.

## Proof plan
* `a_i` is a linear form `Σ_j α_ij ξ'(0,j)`: law `N(0, chCa i i)` (`gaussianReal` of independent sums:
  `ProbabilityTheory.gaussianReal_conv_gaussianReal`/`HasGaussianLaw` of a linear form; variance by `ch_gm2`-type
  computation). `E|N(0,1)|^{30} = 29!! = Π_{k<15}(2k+1)` (Gamma integral `∫ |x|^{30} φ = 2^{15} Γ(31/2)/√π`,
  `Real.Gamma_nat_add_half`; or induction by parts `E Z^{2n+2} = (2n+1) E Z^{2n}`).
* `R_i = q_i² + c_i² + d_i²` with `q_i, c_i, d_i` iid `N(0,1)` (orthonormal columns of `chRot`, `ch_rot_orth`), so
  `R_i ~ χ²₃` and `E R_i^{30} = Π_{k<30}(3 + 2k)` (`χ²₃ = gammaMeasure (3/2) (1/2)`; moments
  `2^n Γ(n + 3/2)/Γ(3/2)`; or the mgf `(1 - 2t)^{-3/2}`).
* Minkowski: `MeasureTheory.eLpNorm_add_le` / `eLpNorm_sub_le` (`p = 30 ≥ 1`), `‖R_i/r‖ ≤ ‖R_i‖/ȳ` (`r ≥ ȳ > 0`),
  constant `r` has norm `r` (probability measure). Convert `eLpNorm` to the real integral form
  (`MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm`, `integral_eq_lintegral_of_nonneg_ae`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma chm_I_rec (n : ℕ) :
    ∫ x in Ioi (0:ℝ), x ^ ((2 * n + 2 : ℕ)) * Real.exp (-(1/2) * x ^ 2) =
      (2 * n + 1) * ∫ x in Ioi (0:ℝ), x ^ ((2 * n : ℕ)) * Real.exp (-(1/2) * x ^ 2) := by
  have h : ∀ m : ℕ, ∫ x in Ioi (0:ℝ), x ^ (m : ℕ) * Real.exp (-(1/2) * x ^ 2) =
      (1/2 : ℝ) ^ (-((m:ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((m:ℝ) + 1) / 2) := by
    intro m
    have := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (m : ℝ)) (b := 1/2) (by norm_num)
      (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith) (by norm_num)
    simpa [Real.rpow_natCast, Real.rpow_two] using this
  rw [h, h]
  have e1 : (((2 * n + 2 : ℕ)) : ℝ) = 2 * n + 2 := by push_cast; ring
  have e2 : (((2 * n : ℕ)) : ℝ) = 2 * n := by push_cast; ring
  rw [e1, e2]
  have e3 : ((2 * (n:ℝ) + 2 + 1) / 2) = ((2 * n + 1) / 2) + 1 := by ring
  have hpos : (0:ℝ) < (2 * n + 1) / 2 := by positivity
  rw [e3, Real.Gamma_add_one hpos.ne']
  have e4 : (-(2 * (n:ℝ) + 2 + 1) / 2) = (-(2 * (n:ℝ) + 1) / 2) + (-1) := by ring
  rw [e4, Real.rpow_add (by norm_num), Real.rpow_neg_one]
  field_simp


/-- Even moments of N(0,1). -/
theorem chm_gauss_moment (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂(gaussianReal 0 1) = ∏ k ∈ Finset.range n, (2 * (k : ℝ) + 1) := by
  have key : ∀ m : ℕ, ∫ x, x ^ (2 * m) ∂(gaussianReal 0 1) =
      2 * (Real.sqrt (2 * π))⁻¹ * ∫ x in Ioi (0:ℝ), x ^ (2 * m) * Real.exp (-(1/2) * x ^ 2) := by
    intro m
    rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
    have : ∀ x : ℝ, gaussianPDFReal 0 1 x • x ^ (2 * m) =
        (fun t : ℝ => (Real.sqrt (2 * π))⁻¹ * (t ^ (2 * m) * Real.exp (-(1/2) * t ^ 2))) |x| := by
      intro x
      simp only [gaussianPDFReal, smul_eq_mul, sq_abs, pow_mul]
      simp
      ring_nf
    simp_rw [this]
    rw [integral_comp_abs (f := fun t : ℝ => (Real.sqrt (2 * π))⁻¹ * (t ^ (2 * m) * Real.exp (-(1/2) * t ^ 2))),
      integral_const_mul]
    ring
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [key, show 2 * (n + 1) = 2 * n + 2 by ring, chm_I_rec, Finset.prod_range_succ, ← ih, key]
    push_cast
    ring

private lemma chm_hasGaussian (ι : Type*) [Fintype ι] :
    HasGaussianLaw (fun (ξ : ι → ℝ) (i : ι) => ξ i) (chStd ι) := by
  classical
  have : IsProbabilityMeasure (chStd ι) := by unfold chStd; infer_instance
  have hind : iIndepFun (fun (i : ι) (ξ : ι → ℝ) => ξ i) (chStd ι) :=
    iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine iIndepFun.hasGaussianLaw (fun i => ?_) hind
  have hm : (chStd ι).map (fun ξ : ι → ℝ => ξ i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq
  have : IsGaussian ((chStd ι).map (fun ξ : ι → ℝ => ξ i)) := by rw [hm]; infer_instance
  exact IsGaussian.hasGaussianLaw (measurable_pi_apply i).aemeasurable

theorem chm_lin_law {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    (chStd ι).map (fun ξ => ∑ i, w i * ξ i) =
      (gaussianReal 0 1).map (fun x => Real.sqrt (∑ i, w i * w i) * x) := by
  have : IsProbabilityMeasure (chStd ι) := by unfold chStd; infer_instance
  have hG := chm_hasGaussian ι
  have hL : HasGaussianLaw (fun ξ : ι → ℝ => ∑ i, w i * ξ i) (chStd ι) := by
    have := hG.map_fun (∑ i, w i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))
    convert this using 2
    simp
  rw [hL.map_eq_gaussianReal, gaussianReal_map_const_mul]
  have h1 : (chStd ι)[fun ξ : ι → ℝ => ∑ i, w i * ξ i] = 0 := ch_gm1 w
  have hmem := hL.memLp_two
  have h2 : Var[fun ξ : ι → ℝ => ∑ i, w i * ξ i; chStd ι] = ∑ i, w i * w i := by
    rw [variance_of_integral_eq_zero hmem.aemeasurable h1]
    have := ch_gm2 (ι := ι) w w
    simpa [pow_two] using this
  rw [h1, h2, mul_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', mul_one]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
  exact max_eq_left (Finset.sum_nonneg fun i _ => mul_self_nonneg _)


theorem chm_indep3 {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Fin 3 → ι → ℝ)
    (horth : ∀ k l, k ≠ l → ∑ m, w k m * w l m = 0) :
    iIndepFun (fun (k : Fin 3) (ξ : ι → ℝ) => ∑ m, w k m * ξ m) (chStd ι) := by
  have : IsProbabilityMeasure (chStd ι) := by unfold chStd; infer_instance
  have hG := chm_hasGaussian ι
  have hJ : HasGaussianLaw (fun (ξ : ι → ℝ) (k : Fin 3) => ∑ m, w k m * ξ m) (chStd ι) := by
    have := hG.map_fun (ContinuousLinearMap.pi (fun k : Fin 3 =>
      ∑ m, w k m • (ContinuousLinearMap.proj m : (ι → ℝ) →L[ℝ] ℝ)))
    convert this using 2
    ext k
    simp
  refine hJ.iIndepFun_of_covariance_eq_zero fun k l hkl => ?_
  have hmem : ∀ k : Fin 3, MemLp (fun ξ : ι → ℝ => ∑ m, w k m * ξ m) 2 (chStd ι) := by
    intro k
    exact (hJ.eval k).memLp_two
  rw [covariance_eq_sub (hmem k) (hmem l)]
  have h1 : ∀ k : Fin 3, (chStd ι)[fun ξ : ι → ℝ => ∑ m, w k m * ξ m] = 0 := fun k => ch_gm1 (w k)
  rw [h1 k, h1 l]
  have := ch_gm2 (ι := ι) (w k) (w l)
  simp only [Pi.mul_apply, mul_zero, sub_zero]
  rw [horth k l hkl] at this
  exact this


theorem chm_integrable_pow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (n : ℝ≥0)).integrable_norm_pow'
  rw [← integrable_norm_iff (by fun_prop)]
  simpa [norm_pow] using h



theorem chm_lint_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (n : ℕ) :
    ∫⁻ ξ, ENNReal.ofReal ((∑ i, w i * ξ i) ^ (2 * n)) ∂(chStd ι) =
      ENNReal.ofReal ((∑ i, w i * w i) ^ n * ∏ k ∈ Finset.range n, (2 * (k : ℝ) + 1)) := by
  have hs : 0 ≤ ∑ i, w i * w i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hmeas : Measurable (fun ξ : ι → ℝ => ∑ i, w i * ξ i) := by fun_prop
  have hg : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ (2 * n))) := by fun_prop
  have h1 : ∫⁻ ξ, ENNReal.ofReal ((∑ i, w i * ξ i) ^ (2 * n)) ∂(chStd ι) =
      ∫⁻ y, ENNReal.ofReal (y ^ (2 * n)) ∂((chStd ι).map (fun ξ => ∑ i, w i * ξ i)) := by
    rw [lintegral_map hg hmeas]
  rw [h1, chm_lin_law, lintegral_map hg (by fun_prop)]
  have h2 : ∀ x : ℝ, ENNReal.ofReal ((Real.sqrt (∑ i, w i * w i) * x) ^ (2 * n)) =
      ENNReal.ofReal ((∑ i, w i * w i) ^ n * x ^ (2 * n)) := by
    intro x
    rw [mul_pow, pow_mul, Real.sq_sqrt hs]
  simp_rw [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul, chm_gauss_moment]
  · exact (chm_integrable_pow (2 * n)).const_mul _
  · exact Filter.Eventually.of_forall fun x => by
      have : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
      positivity

theorem chm_lint_add_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (W Z : Ω → ℝ)
    (hW : Measurable W) (hZ : Measurable Z) (hW0 : ∀ ω, 0 ≤ W ω) (hind : IndepFun W Z μ)
    (mZ : ℕ → ℝ≥0∞) (hmZ : ∀ j, ∫⁻ ω, ENNReal.ofReal (Z ω ^ (2 * j)) ∂μ = mZ j) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((W ω + Z ω ^ 2) ^ n) ∂μ =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ≥0∞) *
        ((∫⁻ ω, ENNReal.ofReal (W ω ^ j) ∂μ) * mZ (n - j)) := by
  have hexp : ∀ ω, ENNReal.ofReal ((W ω + Z ω ^ 2) ^ n) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ≥0∞) *
        (ENNReal.ofReal (W ω ^ j) * ENNReal.ofReal (Z ω ^ (2 * (n - j)))) := by
    intro ω
    rw [add_pow, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have h1 : 0 ≤ W ω ^ j := pow_nonneg (hW0 ω) _
      have h2 : 0 ≤ (Z ω ^ 2) ^ (n - j) := by positivity
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1, mul_comm,
        ← pow_mul, ← mul_assoc]
      rw [ENNReal.ofReal_natCast, mul_assoc]
    · intro j hj
      have := hW0 ω
      positivity
  simp_rw [hexp]
  rw [lintegral_finsetSum _ (fun j _ => by fun_prop)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  congr 1
  rw [← hmZ]
  have hi : IndepFun (fun ω => ENNReal.ofReal (W ω ^ j)) (fun ω => ENNReal.ofReal (Z ω ^ (2 * (n - j)))) μ :=
    hind.comp (φ := fun w : ℝ => ENNReal.ofReal (w ^ j)) (ψ := fun z : ℝ => ENNReal.ofReal (z ^ (2 * (n - j))))
      (by fun_prop) (by fun_prop)
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (by fun_prop) (by fun_prop) hi


def chmW (c : Fin 4) (v : Fin 3 → ℝ) : Noise' → ℝ :=
  fun m => if h : m.1 = c ∧ m.2.val < 3 then v ⟨m.2.val, h.2⟩ else 0

lemma chmW_sum (c : Fin 4) (v : Fin 3 → ℝ) (ξ : Noise' → ℝ) :
    ∑ m, chmW c v m * ξ m = ∑ a, v a * ξ (c, chI3 a) := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, chmW, chI3, Finset.sum_add_distrib, Finset.sum_ite_eq']

lemma chmW_inner (c c' : Fin 4) (v v' : Fin 3 → ℝ) :
    ∑ m, chmW c v m * chmW c' v' m = if c = c' then ∑ a, v a * v' a else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h : c = c'
  · subst h
    simp [Fin.sum_univ_six, Fin.sum_univ_three, chmW, Finset.sum_add_distrib, Finset.sum_ite_eq']
  · simp [Fin.sum_univ_six, Fin.sum_univ_three, chmW, Finset.sum_add_distrib, Finset.sum_ite_eq', h, Ne.symm h]


def chmDf (n : ℕ) : ℕ := ∏ k ∈ Finset.range n, (2 * k + 1)
theorem chm_nat_id : ∑ j ∈ Finset.range 31, (Nat.choose 30 j) * ((∑ i ∈ Finset.range (j + 1), Nat.choose j i * (chmDf i * chmDf (j - i))) * chmDf (30 - j)) = ∏ k ∈ Finset.range 30, (3 + 2 * k) := by
  decide +kernel


lemma chm_rot_col (i j : Fin 3) : ∑ a, chRot a i * chRot a j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun ch_rot_orth i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  exact h

/-- Weight vectors of `q_i, c_i, d_i`. -/
def chmWv (i : Fin 3) : Fin 3 → Noise' → ℝ :=
  ![chmW 0 (fun a => chRot a i), chmW 3 (fun a => chRot a i), chmW 2 (fun a => chRot a i)]

lemma chmWv_orth (i : Fin 3) (k l : Fin 3) :
    ∑ m, chmWv i k m * chmWv i l m = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [chmWv, chmW_inner, chm_rot_col]

lemma chmWv_sum0 (i : Fin 3) (ξ : Noise' → ℝ) : ∑ m, chmWv i 0 m * ξ m = chQi i ξ := by
  simp [chmWv, chmW_sum, chQi, chQ]
lemma chmWv_sum1 (i : Fin 3) (ξ : Noise' → ℝ) : ∑ m, chmWv i 1 m * ξ m = chCi i ξ := by
  simp [chmWv, chmW_sum, chCi, chCc]
lemma chmWv_sum2 (i : Fin 3) (ξ : Noise' → ℝ) : ∑ m, chmWv i 2 m * ξ m = chDi i ξ := by
  simp [chmWv, chmW_sum, chDi, chDd]


theorem chm_R_lint (i : Fin 3) :
    ∫⁻ ξ', ENNReal.ofReal (chRi i ξ' ^ 30) ∂(chStd Noise') =
      ENNReal.ofReal (∏ k ∈ Finset.range 30, (3 + 2 * (k : ℝ))) := by
  have hind := chm_indep3 (chmWv i) (fun k l hkl => by rw [chmWv_orth]; simp [hkl])
  set Y : Fin 3 → (Noise' → ℝ) → ℝ := fun k ξ => ∑ m, chmWv i k m * ξ m with hY
  have hYm : ∀ k, Measurable (Y k) := fun k => by simp only [hY]; fun_prop
  have hR : ∀ ξ, chRi i ξ = (Y 0 ξ ^ 2 + Y 1 ξ ^ 2) + Y 2 ξ ^ 2 := by
    intro ξ
    simp only [hY, chmWv_sum0, chmWv_sum1, chmWv_sum2, chRi]
  have hmom : ∀ k j, ∫⁻ ξ, ENNReal.ofReal (Y k ξ ^ (2 * j)) ∂(chStd Noise') = (chmDf j : ℝ≥0∞) := by
    intro k j
    simp only [hY]
    rw [chm_lint_pow, chmWv_orth]
    simp only [if_true, one_pow, one_mul, chmDf]
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hmom2 : ∀ k j, ∫⁻ ξ, ENNReal.ofReal ((Y k ξ ^ 2) ^ j) ∂(chStd Noise') = (chmDf j : ℝ≥0∞) := by
    intro k j
    simp_rw [← pow_mul]
    exact hmom k j
  have hW2 : ∀ n, ∫⁻ ξ, ENNReal.ofReal ((Y 0 ξ ^ 2 + Y 1 ξ ^ 2) ^ n) ∂(chStd Noise') =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ≥0∞) * (((chmDf j : ℕ) : ℝ≥0∞) * (chmDf (n - j) : ℕ)) := by
    intro n
    rw [chm_lint_add_sq (Y 0 · ^ 2) (Y 1) (by have := hYm 0; fun_prop) (hYm 1) (fun ω => sq_nonneg _)
      (hind.indepFun (by decide) |>.comp (φ := fun x : ℝ => x ^ 2) (ψ := id) (by fun_prop) measurable_id)
      (fun j => (chmDf j : ℝ≥0∞)) (fun j => hmom 1 j) n]
    simp_rw [hmom2]
  have hind2 : IndepFun (fun ξ => Y 0 ξ ^ 2 + Y 1 ξ ^ 2) (Y 2) (chStd Noise') :=
    (hind.indepFun_prodMk hYm 0 1 2 (by decide) (by decide)).comp
      (φ := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (ψ := id) (by fun_prop) measurable_id
  simp_rw [hR]
  rw [chm_lint_add_sq (fun ξ => Y 0 ξ ^ 2 + Y 1 ξ ^ 2) (Y 2) (by have := hYm 0; have := hYm 1; fun_prop)
    (hYm 2) (fun ω => by positivity) hind2 (fun j => (chmDf j : ℝ≥0∞)) (fun j => hmom 2 j) 30]
  simp_rw [hW2]
  have hnat := chm_nat_id
  have hcast : ((∑ j ∈ Finset.range 31, (Nat.choose 30 j) * ((∑ i ∈ Finset.range (j + 1), Nat.choose j i * (chmDf i * chmDf (j - i))) * chmDf (30 - j)) : ℕ) : ℝ≥0∞) =
      ((∏ k ∈ Finset.range 30, (3 + 2 * k) : ℕ) : ℝ≥0∞) := by rw [hnat]
  push_cast at hcast
  rw [show (30 + 1 = 31) from rfl]
  rw [hcast, ENNReal.ofReal_prod_of_nonneg (fun k _ => by positivity)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
  simp


lemma chm_enorm_rpow30 (y : ℝ) : ‖y‖ₑ ^ (30 : ℝ) = ENNReal.ofReal (y ^ 30) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  congr 1
  rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact Even.pow_abs (by decide) y

/-- weights of `a_i` -/
def chmWa (i : Fin 3) : Noise' → ℝ := fun m => if m.1 = 0 then chAlpha i m.2 else 0

lemma chmWa_sum (i : Fin 3) (ξ : Noise' → ℝ) : ∑ m, chmWa i m * ξ m = chAi i ξ := by
  rw [Fintype.sum_prod_type]
  simp [chmWa, chAi, chXr, Fin.sum_univ_four]

lemma chmWa_sq (i : Fin 3) : ∑ m, chmWa i m * chmWa i m = chCa i i := by
  rw [Fintype.sum_prod_type]
  simp [chmWa, chCa, Fin.sum_univ_four]

theorem chm_a_lint (i : Fin 3) :
    ∫⁻ ξ, ‖chAi i ξ‖ₑ ^ (30 : ℝ) ∂(chStd Noise') =
      ENNReal.ofReal ((chCa i i) ^ 15 * ∏ k ∈ Finset.range 15, (2 * (k : ℝ) + 1)) := by
  simp_rw [chm_enorm_rpow30]
  have := chm_lint_pow (chmWa i) 15
  rw [chmWa_sq] at this
  simp_rw [chmWa_sum] at this
  exact this

theorem chm_R_lint' (i : Fin 3) :
    ∫⁻ ξ, ‖chRi i ξ‖ₑ ^ (30 : ℝ) ∂(chStd Noise') =
      ENNReal.ofReal (∏ k ∈ Finset.range 30, (3 + 2 * (k : ℝ))) := by
  simp_rw [chm_enorm_rpow30]
  exact chm_R_lint i


lemma chm_root30 (c P : ℝ) (hc : 0 ≤ c) (hP : 0 ≤ P) :
    (c ^ 15 * P) ^ ((1:ℝ) / 30) = Real.sqrt c * P ^ ((1:ℝ) / 30) := by
  have hc15 : c ^ 15 = (Real.sqrt c) ^ 30 := by
    rw [show (30:ℕ) = 2 * 15 by norm_num, pow_mul, Real.sq_sqrt hc]
  rw [Real.mul_rpow (by positivity) hP, hc15]
  congr 1
  have := Real.pow_rpow_inv_natCast (Real.sqrt_nonneg c) (n := 30) (by norm_num)
  rw [show ((1:ℝ) / 30) = ((30:ℕ):ℝ)⁻¹ by norm_num]
  exact this

lemma chm_meas_Ai (i : Fin 3) : Measurable (chAi i) := by
  unfold chAi chXr; fun_prop
lemma chm_meas_Ri (i : Fin 3) : Measurable (chRi i) := by
  unfold chRi chQi chCi chDi chQ chCc chDd; fun_prop

theorem chm_elp_a (i : Fin 3) :
    eLpNorm (chAi i) 30 (chStd Noise') = ENNReal.ofReal (Real.sqrt (chCa i i) * chA30) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) (chm_meas_Ai i).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hc : 0 ≤ chCa i i := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hP : 0 ≤ ∏ k ∈ Finset.range 15, (2 * (k : ℝ) + 1) :=
    Finset.prod_nonneg fun k _ => by positivity
  rw [chm_a_lint, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), chm_root30 _ _ hc hP]
  rfl

theorem chm_elp_R (i : Fin 3) :
    eLpNorm (chRi i) 30 (chStd Noise') = ENNReal.ofReal chR30 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) (chm_meas_Ri i).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hP : 0 ≤ ∏ k ∈ Finset.range 30, (3 + 2 * (k : ℝ)) :=
    Finset.prod_nonneg fun k _ => by positivity
  rw [chm_R_lint', ENNReal.ofReal_rpow_of_nonneg hP (by norm_num)]
  rfl


private instance chm_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (chStd ι) := by
  unfold chStd; infer_instance

lemma chm_memLp_a (i : Fin 3) : MemLp (chAi i) 30 (chStd Noise') :=
  by rw [memLp_iff, chm_elp_a]; exact ENNReal.ofReal_lt_top

lemma chm_memLp_R (i : Fin 3) : MemLp (chRi i) 30 (chStd Noise') :=
  by rw [memLp_iff, chm_elp_R]; exact ENNReal.ofReal_lt_top

lemma chm_Ei_eq (i : Fin 3) (r : ℝ) :
    (fun ξ' => chEi i r ξ') = ((fun _ => r) - chAi i) - r⁻¹ • chRi i := by
  funext ξ
  simp [chEi, div_eq_inv_mul]

theorem ch_ei_memLp (i : Fin 3) (r : ℝ) : MemLp (fun ξ' => chEi i r ξ') 30 (chStd Noise') := by
  rw [chm_Ei_eq]
  exact ((memLp_const r).sub (chm_memLp_a i)).sub ((chm_memLp_R i).const_smul r⁻¹)

theorem ch_ei_L30 (i : Fin 3) {r : ℝ} (hr : chYb ≤ r) :
    (∫ ξ', |chEi i r ξ'| ^ (30 : ℝ) ∂(chStd Noise')) ^ ((1 : ℝ) / 30) ≤
      r + Real.sqrt (chCa i i) * chA30 + chR30 / chYb := by
  have hYb : (0:ℝ) < chYb := by unfold chYb; norm_num
  have hr0 : 0 < r := lt_of_lt_of_le hYb hr
  have hμ : IsProbabilityMeasure (chStd Noise') := by unfold chStd; infer_instance
  have hA : 0 ≤ chA30 := by
    unfold chA30; exact Real.rpow_nonneg (Finset.prod_nonneg fun k _ => by positivity) _
  have hR : 0 ≤ chR30 := by
    unfold chR30; exact Real.rpow_nonneg (Finset.prod_nonneg fun k _ => by positivity) _
  set B : ℝ := r + Real.sqrt (chCa i i) * chA30 + chR30 / chYb with hB
  have hB0 : 0 ≤ B := by positivity
  have hmem := ch_ei_memLp i r
  have h1 : eLpNorm (fun ξ' => chEi i r ξ') 30 (chStd Noise') ≤ ENNReal.ofReal B := by
    rw [chm_Ei_eq]
    have e1 := eLpNorm_sub_le (μ := chStd Noise') (p := 30) (f := ((fun _ => r) - chAi i)) (g := r⁻¹ • chRi i) (by norm_num)
    have e2 := eLpNorm_sub_le (μ := chStd Noise') (p := 30) (f := (fun _ => r)) (g := chAi i) (by norm_num)
    have e3 : eLpNorm (fun _ : Noise' → ℝ => r) 30 (chStd Noise') = ENNReal.ofReal r := by
      rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _)]
      simp [Real.eNorm_eq_ofReal hr0.le]
    have e4 : eLpNorm (r⁻¹ • chRi i) 30 (chStd Noise') = ENNReal.ofReal (r⁻¹ * chR30) := by
      rw [eLpNorm_const_smul, chm_elp_R, Real.eNorm_eq_ofReal (by positivity),
        ENNReal.ofReal_mul (by positivity)]
    have e5 : ENNReal.ofReal (r⁻¹ * chR30) ≤ ENNReal.ofReal (chR30 / chYb) := by
      apply ENNReal.ofReal_le_ofReal
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hR hYb hr
    calc _ ≤ _ := e1
      _ ≤ (eLpNorm (fun _ : Noise' → ℝ => r) 30 (chStd Noise') + eLpNorm (chAi i) 30 (chStd Noise')) +
            eLpNorm (r⁻¹ • chRi i) 30 (chStd Noise') := by gcongr
      _ ≤ ENNReal.ofReal B := by
        rw [e3, chm_elp_a, e4]
        calc _ ≤ ENNReal.ofReal r + ENNReal.ofReal (Real.sqrt (chCa i i) * chA30) +
              ENNReal.ofReal (chR30 / chYb) := by gcongr
          _ = ENNReal.ofReal B := by
            rw [hB, ← ENNReal.ofReal_add hr0.le (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)] at h1
  rw [ENNReal.ofReal_le_ofReal_iff hB0] at h1
  simpa [Real.norm_eq_abs] using h1


end GwPaper.Cr
