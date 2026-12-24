-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: Gaussian moments of linear forms (Isserlis up to order 4, odd moments, orthonormal sixth moment)

## Proof plan
* Coordinates of `chStd ι` are independent `N(0,1)` (`ProbabilityTheory.iIndepFun_pi`, `Measure.pi` marginals:
  `MeasureTheory.measurePreserving_eval`); `E ξ_i = 0`, `E ξ_i² = 1`, `E ξ_i⁴ = 3` (`gaussianReal` moments:
  `integral_id_gaussianReal`, `variance_gaussianReal`, fourth moment via the mgf or `integral_rpow_mul_exp_neg_mul_sq`).
  Every polynomial in the coordinates is integrable (`MemLp` of all orders of Gaussian coordinates,
  `ProbabilityTheory.memLp_id_gaussianReal`, products by Hölder / `MemLp.mul`).
* `ch_gm2`, `ch_gm4`: expand the products of sums (`Finset.sum_mul_sum`), `E[ξ_a ξ_b ξ_c ξ_d] = δ_ab δ_cd + δ_ac δ_bd +
  δ_ad δ_bc` (case analysis on equalities of indices, independence), resum.
* `ch_gm_neg`: `ξ ↦ -ξ` preserves `chStd ι` (`gaussianReal_map_neg`, `Measure.pi_map_pi`); hence odd polynomials
  integrate to `0` (`ch_gm1` and any odd product).
* `ch_gm6_orth`: complete `u, v, w` to an orthonormal family and use rotation invariance (`stdGaussian_map` after
  `map_pi_eq_stdGaussian`), reducing to `E ξ₁² ξ₂² ξ₃² = 1`; or expand with the 15-pairing Isserlis formula.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma chgm_deriv_aux (P Q : ℝ → ℝ) (P' : ℝ → ℝ) (hP : ∀ t, HasDerivAt P (P' t) t)
    (hQ : ∀ t, P' t + t * P t = Q t) :
    deriv (fun t => P t * rexp (t ^ 2 / 2)) = fun t => Q t * rexp (t ^ 2 / 2) := by
  ext t
  have h1 : HasDerivAt (fun t : ℝ => rexp (t ^ 2 / 2)) (rexp (t ^ 2 / 2) * (t)) t := by
    have := ((hasDerivAt_pow 2 t).div_const 2).exp
    convert this using 1
    simp
  have : HasDerivAt (fun t => P t * rexp (t ^ 2 / 2)) (P' t * rexp (t ^ 2 / 2) + P t * (rexp (t ^ 2 / 2) * t)) t :=
    (hP t).mul h1
  rw [this.deriv, ← hQ t]; ring

private lemma chgm_M4 : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h : ∫ x, x ^ 4 ∂gaussianReal 0 1 = iteratedDeriv 4 (mgf (fun x ↦ x) (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [h, mgf_fun_id_gaussianReal]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have e0 : (fun t : ℝ => rexp (0 * t + ((1:ℝ≥0):ℝ) * t ^ 2 / 2)) = fun t => (fun _ => (1:ℝ)) t * rexp (t ^ 2 / 2) := by
    ext t; simp
  rw [e0, chgm_deriv_aux (fun _ => 1) (fun t => t) (fun _ => 0) (fun t => hasDerivAt_const t 1) (by intro t; simp),
    chgm_deriv_aux (fun t => t) (fun t => 1 + t ^ 2) (fun _ => 1) (fun t => hasDerivAt_id t) (by intro t; ring),
    chgm_deriv_aux (fun t => 1 + t ^ 2) (fun t => 3 * t + t ^ 3) (fun t => 2 * t)
      (fun t => by simpa using (hasDerivAt_pow 2 t).const_add 1) (by intro t; ring),
    chgm_deriv_aux (fun t => 3 * t + t ^ 3) (fun t => 3 + 6 * t ^ 2 + t ^ 4) (fun t => 3 + 3 * t ^ 2)
      (fun t => by
        have h := ((hasDerivAt_id t).const_mul 3).fun_add (hasDerivAt_pow 3 t)
        convert h using 1 <;> norm_num) (by intro t; ring)]
  simp


private def chgm_M (k : ℕ) : ℝ := ∫ x, x ^ k ∂gaussianReal 0 1

private lemma chgm_neg1 (f : ℝ → ℝ) : ∫ x, f (-x) ∂gaussianReal 0 1 = ∫ x, f x ∂gaussianReal 0 1 := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by
      have h := gaussianReal_map_neg (μ := 0) (v := 1)
      rw [neg_zero] at h
      exact h⟩
  exact hmp.integral_comp (Homeomorph.neg ℝ).measurableEmbedding f

private lemma chgm_M0 : chgm_M 0 = 1 := by simp [chgm_M]
private lemma chgm_M1 : chgm_M 1 = 0 := by simp [chgm_M]
private lemma chgm_M2 : chgm_M 2 = 1 := by
  have := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at this
  simpa [chgm_M] using this
private lemma chgm_M3 : chgm_M 3 = 0 := by
  have := chgm_neg1 (fun x => x ^ 3)
  have e : ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) := fun x => by ring
  simp only [e, integral_neg] at this
  unfold chgm_M
  linarith
private lemma chgm_M4' : chgm_M 4 = 3 := chgm_M4

private lemma chgm_int1 (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) k).integrable_norm_pow'
  refine this.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]


private lemma chgm_mom (n : ι → ℕ) : ∫ ξ, ∏ i, ξ i ^ n i ∂chStd ι = ∏ i, chgm_M (n i) := by
  unfold chStd
  exact integral_fintype_prod_eq_prod (fun i x => x ^ n i)

private lemma chgm_int (n : ι → ℕ) : Integrable (fun ξ : ι → ℝ => ∏ i, ξ i ^ n i) (chStd ι) := by
  unfold chStd
  exact Integrable.fintype_prod (fun i => chgm_int1 (n i))

private def chgm_n1 (a : ι) (i : ι) : ℕ := if i = a then 1 else 0

private lemma chgm_prod1 (ξ : ι → ℝ) (a : ι) : ξ a = ∏ i, ξ i ^ (chgm_n1 a i) := by
  simp [chgm_n1, pow_ite]

private lemma chgm_prod2 (ξ : ι → ℝ) (a b : ι) :
    ξ a * ξ b = ∏ i, ξ i ^ (chgm_n1 a i + chgm_n1 b i) := by
  simp only [pow_add, Finset.prod_mul_distrib, ← chgm_prod1]

private lemma chgm_prod4 (ξ : ι → ℝ) (a b c d : ι) :
    ξ a * ξ b * ξ c * ξ d = ∏ i, ξ i ^ (chgm_n1 a i + chgm_n1 b i + chgm_n1 c i + chgm_n1 d i) := by
  simp only [pow_add, Finset.prod_mul_distrib, ← chgm_prod1]

private lemma chgm_e1 (a : ι) : ∫ ξ, ξ a ∂chStd ι = 0 := by
  simp_rw [chgm_prod1 _ a]
  rw [chgm_mom]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [chgm_n1, chgm_M1])

private lemma chgm_e2 (a b : ι) : ∫ ξ, ξ a * ξ b ∂chStd ι = if a = b then 1 else 0 := by
  simp_rw [chgm_prod2 _ a b]
  rw [chgm_mom]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    rw [Finset.prod_eq_single a]
    · simp [chgm_n1, chgm_M2]
    · intro j _ hj; simp [chgm_n1, hj, chgm_M0]
    · simp
  · simp only [hab, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [chgm_n1, hab, chgm_M1])


private lemma chgm_pair (x y : ι) (hxy : x ≠ y) (n : ι → ℕ) (hx : n x = 2) (hy : n y = 2)
    (h0 : ∀ i, i ≠ x → i ≠ y → n i = 0) : ∏ i, chgm_M (n i) = 1 := by
  rw [Finset.prod_eq_mul x y hxy]
  · rw [hx, hy, chgm_M2]; norm_num
  · intro i _ hi; rw [h0 i hi.1 hi.2, chgm_M0]
  · simp
  · simp

private lemma chgm_sing (x : ι) (n : ι → ℕ) (hx : n x = 4) (h0 : ∀ i, i ≠ x → n i = 0) :
    ∏ i, chgm_M (n i) = 3 := by
  rw [Finset.prod_eq_single x]
  · rw [hx, chgm_M4']
  · intro i _ hi; rw [h0 i hi, chgm_M0]
  · simp

private lemma chgm_zero1 (x : ι) (n : ι → ℕ) (hx : n x = 1) : ∏ i, chgm_M (n i) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx, chgm_M1])

private lemma chgm_zero3 (x : ι) (n : ι → ℕ) (hx : n x = 3) : ∏ i, chgm_M (n i) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx, chgm_M3])

private lemma chgm_e4 (a b c d : ι) : ∫ ξ, ξ a * ξ b * ξ c * ξ d ∂chStd ι =
    (if a = b then 1 else 0) * (if c = d then 1 else 0) + (if a = c then 1 else 0) * (if b = d then 1 else 0) +
      (if a = d then 1 else 0) * (if b = c then 1 else 0) := by
  simp_rw [chgm_prod4 _ a b c d]
  rw [chgm_mom]
  rcases eq_or_ne a b with hab | hab <;> rcases eq_or_ne a c with hac | hac <;>
  rcases eq_or_ne a d with had | had <;> rcases eq_or_ne b c with hbc | hbc <;>
  rcases eq_or_ne b d with hbd | hbd <;> rcases eq_or_ne c d with hcd | hcd <;>
  have s1 := hab.symm <;> have s2 := hac.symm <;> have s3 := had.symm <;> have s4 := hbc.symm <;>
  have s5 := hbd.symm <;> have s6 := hcd.symm <;>
  first
  | (clear s1 s2 s3 s4 s5 s6; exfalso; simp_all; done)
  | (refine (chgm_zero1 a _ ?_).trans ?_ <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_zero1 b _ ?_).trans ?_ <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_zero1 c _ ?_).trans ?_ <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_zero1 d _ ?_).trans ?_ <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_zero3 a _ ?_).trans ?_ <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_zero3 b _ ?_).trans ?_ <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_zero3 c _ ?_).trans ?_ <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_zero3 d _ ?_).trans ?_ <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_sing a _ ?_ ?_).trans ?_ <;> (try intro i hi) <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_pair a c ?_ _ ?_ ?_ ?_).trans ?_ <;> (try intro i h1 h2) <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_pair a b ?_ _ ?_ ?_ ?_).trans ?_ <;> (try intro i h1 h2) <;> subst_vars <;> norm_num [chgm_n1, *]; done)
  | (refine (chgm_pair a d ?_ _ ?_ ?_ ?_).trans ?_ <;> (try intro i h1 h2) <;> subst_vars <;> norm_num [chgm_n1, *]; done)


private lemma chgm_I1 (a : ι) : Integrable (fun ξ : ι → ℝ => ξ a) (chStd ι) := by
  have := chgm_int (chgm_n1 a) (ι := ι)
  simpa [← chgm_prod1] using this

private lemma chgm_I2 (a b : ι) : Integrable (fun ξ : ι → ℝ => ξ a * ξ b) (chStd ι) := by
  have := chgm_int (fun i => chgm_n1 a i + chgm_n1 b i) (ι := ι)
  simpa [← chgm_prod2] using this

private lemma chgm_I4 (a b c d : ι) :
    Integrable (fun ξ : ι → ℝ => ξ a * ξ b * ξ c * ξ d) (chStd ι) := by
  have := chgm_int (fun i => chgm_n1 a i + chgm_n1 b i + chgm_n1 c i + chgm_n1 d i) (ι := ι)
  simpa [← chgm_prod4] using this

theorem ch_gm_neg (f : (ι → ℝ) → ℝ) : ∫ ξ, f (-ξ) ∂(chStd ι) = ∫ ξ, f ξ ∂(chStd ι) := by
  have hmp : MeasurePreserving (fun ξ : ι → ℝ => -ξ) (chStd ι) (chStd ι) := by
    refine ⟨measurable_neg, ?_⟩
    have h := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ x => -x)
      (fun _ => measurable_neg.aemeasurable)
    have h2 : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      have := gaussianReal_map_neg (μ := 0) (v := 1)
      rwa [neg_zero] at this
    simp only [h2] at h
    exact h
  exact hmp.integral_comp (Homeomorph.neg _).measurableEmbedding f

theorem ch_gm1 (u : ι → ℝ) : ∫ ξ, ∑ i, u i * ξ i ∂(chStd ι) = 0 := by
  rw [integral_finsetSum _ (fun a _ => (chgm_I1 a).const_mul (u a))]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_const_mul, chgm_e1, mul_zero]

theorem ch_gm2 (u v : ι → ℝ) :
    ∫ ξ, (∑ i, u i * ξ i) * (∑ i, v i * ξ i) ∂(chStd ι) = ∑ i, u i * v i := by
  have key : (fun ξ : ι → ℝ => (∑ i, u i * ξ i) * (∑ i, v i * ξ i)) =
      fun ξ => ∑ a, ∑ b, (u a * v b) * (ξ a * ξ b) := by
    ext ξ
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [key, integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => (chgm_I2 a b).const_mul _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => (chgm_I2 a b).const_mul _)]
  simp [integral_const_mul, chgm_e2]


private lemma chgm_s1 (u v w z : ι → ℝ) : ∑ d, ∑ c, ∑ b, ∑ a, (u a * v b * w c * z d) *
    ((if a = b then (1:ℝ) else 0) * (if c = d then 1 else 0)) = (∑ i, u i * v i) * (∑ i, w i * z i) := by
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma chgm_s2 (u v w z : ι → ℝ) : ∑ d, ∑ c, ∑ b, ∑ a, (u a * v b * w c * z d) *
    ((if a = c then (1:ℝ) else 0) * (if b = d then 1 else 0)) = (∑ i, u i * w i) * (∑ i, v i * z i) := by
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma chgm_s3 (u v w z : ι → ℝ) : ∑ d, ∑ c, ∑ b, ∑ a, (u a * v b * w c * z d) *
    ((if a = d then (1:ℝ) else 0) * (if b = c then 1 else 0)) = (∑ i, u i * z i) * (∑ i, v i * w i) := by
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ch_gm4 (u v w z : ι → ℝ) :
    ∫ ξ, (∑ i, u i * ξ i) * (∑ i, v i * ξ i) * (∑ i, w i * ξ i) * (∑ i, z i * ξ i) ∂(chStd ι) =
      (∑ i, u i * v i) * (∑ i, w i * z i) + (∑ i, u i * w i) * (∑ i, v i * z i) +
        (∑ i, u i * z i) * (∑ i, v i * w i) := by
  have key : (fun ξ : ι → ℝ => (∑ i, u i * ξ i) * (∑ i, v i * ξ i) * (∑ i, w i * ξ i) * (∑ i, z i * ξ i)) =
      fun ξ => ∑ d, ∑ c, ∑ b, ∑ a, (u a * v b * w c * z d) * (ξ a * ξ b * ξ c * ξ d) := by
    ext ξ
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [key]
  have hI : ∀ a b c d : ι, Integrable (fun ξ : ι → ℝ => (u a * v b * w c * z d) * (ξ a * ξ b * ξ c * ξ d))
      (chStd ι) := fun a b c d => (chgm_I4 a b c d).const_mul _
  rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun a _ => hI a b c d)]
  have e : ∀ d c b a : ι, ∫ ξ, (u a * v b * w c * z d) * (ξ a * ξ b * ξ c * ξ d) ∂(chStd ι) =
      (u a * v b * w c * z d) * ((if a = b then 1 else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
        (if a = d then 1 else 0) * (if b = c then 1 else 0)) := fun d c b a => by
    rw [integral_const_mul, chgm_e4]
  have : ∀ d, ∫ ξ, ∑ c, ∑ b, ∑ a, (u a * v b * w c * z d) * (ξ a * ξ b * ξ c * ξ d) ∂(chStd ι) =
      ∑ c, ∑ b, ∑ a, (u a * v b * w c * z d) * ((if a = b then 1 else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
        (if a = d then 1 else 0) * (if b = c then 1 else 0)) := by
    intro d
    rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun a _ => hI a b c d)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun a _ => hI a b c d)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ (fun a _ => hI a b c d)]
    exact Finset.sum_congr rfl fun a _ => e d c b a
  rw [Finset.sum_congr rfl fun d _ => this d]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [chgm_s1, chgm_s2, chgm_s3]


private lemma chgm_dual_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ))
    (v : ι → ℝ) : L v = ∑ i, L (Pi.single i 1) * v i := by
  conv_lhs => rw [pi_eq_sum_univ v]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext j
  by_cases h : i = j <;> simp [Pi.single_apply, h, eq_comm]

private lemma chgm_gauss_cf {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual ((chStd κ).map A.mulVec) L
      = Complex.exp (-(((∑ m, (∑ i, L (Pi.single i 1) * A i m) ^ 2 : ℝ) : ℂ) / 2)) := by
  have hA : Continuous A.mulVec := by fun_prop
  let Ac : (κ → ℝ) →L[ℝ] (ι → ℝ) := ⟨A.mulVecLin, hA⟩
  have hAc : (Ac : (κ → ℝ) → (ι → ℝ)) = A.mulVec := rfl
  rw [← hAc, charFunDual_map, chStd, charFunDual_pi]
  simp only [Complex.ofReal_sum, Finset.sum_div, ← Finset.sum_neg_distrib, Complex.exp_sum]
  refine Finset.prod_congr rfl fun m _ => ?_
  set c : ℝ := ∑ i, L (Pi.single i 1) * A i m with hc
  have hℓ : ∀ x : ℝ, ((L ∘SL Ac) ∘SL ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) m) x = c * x := by
    intro x
    have : ((L ∘SL Ac) ∘SL ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) m) x
        = x * ((L ∘SL Ac) (Pi.single m 1)) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
      rw [show (Pi.single m x : κ → ℝ) = x • Pi.single m 1 by ext j; by_cases h : j = m <;> simp [h]]
      simp
    rw [this, mul_comm]
    congr 1
    simp only [ContinuousLinearMap.comp_apply]
    rw [hAc, chgm_dual_expand L]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec_single_one]
  rw [IsGaussian.charFunDual_eq]
  have h1 : (gaussianReal 0 1)[((L ∘SL Ac) ∘SL ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) m)] = 0 := by
    simp_rw [hℓ]
    rw [integral_const_mul]
    simp
  have h2 : Var[((L ∘SL Ac) ∘SL ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) m); gaussianReal 0 1] = c ^ 2 := by
    have : (((L ∘SL Ac) ∘SL ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) m) : ℝ → ℝ)
        = fun x => c * id x := by funext x; simp [hℓ]
    rw [this, variance_const_mul, variance_id_gaussianReal]
    simp
  rw [integral_complex_ofReal, h1, h2]
  simp [neg_div]


private lemma chgm_gram_cf {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix (Fin 3) κ ℝ)
    (hA : ∀ k l : Fin 3, ∑ i, A k i * A l i = if k = l then 1 else 0) :
    (chStd κ).map A.mulVec = chStd (Fin 3) := by
  have : IsProbabilityMeasure (chStd κ) := by unfold chStd; infer_instance
  have : IsProbabilityMeasure (chStd (Fin 3)) := by unfold chStd; infer_instance
  have hAc : Continuous A.mulVec := by fun_prop
  have hm : Measurable A.mulVec := hAc.measurable
  have : IsProbabilityMeasure ((chStd κ).map A.mulVec) := ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  have h1 : chStd (Fin 3) = (chStd (Fin 3)).map (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec := by
    have : (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec = id := funext Matrix.one_mulVec
    rw [this, Measure.map_id]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [chgm_gauss_cf A L]
  conv_rhs => rw [h1, chgm_gauss_cf]
  have hsum : (∑ m, (∑ k, L (Pi.single k 1) * A k m) ^ 2) =
      ∑ m, (∑ k, L (Pi.single k 1) * (1 : Matrix (Fin 3) (Fin 3) ℝ) k m) ^ 2 := by
    set l : Fin 3 → ℝ := fun k => L (Pi.single k 1) with hl
    have hR : (∑ m : Fin 3, (∑ k, l k * (1 : Matrix (Fin 3) (Fin 3) ℝ) k m) ^ 2) = ∑ m, l m * l m := by
      simp [Matrix.one_apply, sq]
    rw [hR]
    have e1 : ∀ m : κ, (∑ k, l k * A k m) ^ 2 = ∑ k, ∑ k', l k * l k' * (A k m * A k' m) := by
      intro m; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
    have e2 : ∀ k : Fin 3, ∑ m : κ, ∑ k', l k * l k' * (A k m * A k' m) = l k * l k := by
      intro k
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hA]
      simp
    calc (∑ m, (∑ k, l k * A k m) ^ 2) = ∑ m, ∑ k, ∑ k', l k * l k' * (A k m * A k' m) :=
          Finset.sum_congr rfl fun m _ => e1 m
      _ = ∑ k, ∑ m, ∑ k', l k * l k' * (A k m * A k' m) := Finset.sum_comm
      _ = ∑ m, l m * l m := Finset.sum_congr rfl fun k _ => e2 k
  rw [hsum]


theorem ch_gm6_orth (u v w : ι → ℝ) (huu : ∑ i, u i * u i = 1) (hvv : ∑ i, v i * v i = 1)
    (hww : ∑ i, w i * w i = 1) (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0)
    (hvw : ∑ i, v i * w i = 0) :
    ∫ ξ, (∑ i, u i * ξ i) ^ 2 * (∑ i, v i * ξ i) ^ 2 * (∑ i, w i * ξ i) ^ 2 ∂(chStd ι) = 1 := by
  let A : Matrix (Fin 3) ι ℝ := Matrix.of ![u, v, w]
  have hvu : ∑ i, v i * u i = 0 := by simpa [mul_comm] using huv
  have hwu : ∑ i, w i * u i = 0 := by simpa [mul_comm] using huw
  have hwv : ∑ i, w i * v i = 0 := by simpa [mul_comm] using hvw
  have hA : ∀ k l : Fin 3, ∑ i, A k i * A l i = if k = l then 1 else 0 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [A, huu, hvv, hww, huv, huw, hvw, hvu, hwu, hwv]
  have hmap := chgm_gram_cf A hA
  have hm : Measurable A.mulVec := (by fun_prop : Continuous A.mulVec).measurable
  have hf : Measurable (fun x : Fin 3 → ℝ => x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2) := by fun_prop
  have h := integral_map (μ := chStd ι) hm.aemeasurable hf.aestronglyMeasurable
  rw [hmap] at h
  have h3 : ∫ x : Fin 3 → ℝ, x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 ∂(chStd (Fin 3)) = 1 := by
    have := chgm_mom (ι := Fin 3) (fun _ => 2)
    simp only [Fin.prod_univ_three, chgm_M2, mul_one] at this
    simpa [mul_assoc] using this
  rw [h3] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp [Matrix.mulVec, dotProduct, A]

end GwPaper.Cr
