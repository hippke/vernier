-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: the Frobenius norm of the Hessian residual

`E‖β‖²_F = Σ_{a,b,j} κ_{ab,j}² = 1202/91` (`= E|l|⁴ - 3`, U5's `trS = 13.2088`), and for `k ≤ 2`, `r ≥ 0`:
`E(r + ‖β‖_F)^k ≤ (r + √(1202/91))^k`.

## Proof plan
* `ch_beta_frob_sq`: `β_ab = Σ_j κ_{ab,j} ξ'(0,j)`; `E[ξ_j ξ_{j'}] = δ` under `chStd` (independent centred unit-variance
  coordinates: `integral_mul` of independent functions, `ProbabilityTheory.iIndepFun_pi`; `variance` of
  `gaussianReal 0 1`), so `E β_ab² = Σ_j κ_{ab,j}²`; then `norm_num [chKap, chKapR, Fin.sum_univ_succ]` with
  `Real.sq_sqrt` (`(√m q)² = m q²`): the 54 terms sum to `1202/91`.
* `ch_beta_frob_moment`: `k = 0`: both sides `1`; `k = 1`: `E‖β‖ ≤ √(E‖β‖²)` (Jensen/Cauchy-Schwarz:
  `integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = q = 2`, or `ConvexOn.map_integral_le`); `k = 2`: expand
  `(r + N)² = r² + 2 r N + N²` and use both facts.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma chbf_int1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable le_rfl

private lemma chbf_int2 : Integrable (fun x : ℝ => x * x) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
  simpa [sq] using h

private lemma chbf_mean : ∫ x, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal

private lemma chbf_sq : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
  have h := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
  rw [variance_id_gaussianReal] at h
  have hm : ∫ x, id x ∂(gaussianReal 0 1) = 0 := chbf_mean
  rw [hm] at h
  have h2 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by simpa using h.symm
  simpa [sq] using h2

private lemma chbf_factor_int (i p q : Noise') :
    Integrable (fun x : ℝ => (if i = p then x else 1) * (if i = q then x else 1)) (gaussianReal 0 1) := by
  by_cases h1 : i = p <;> by_cases h2 : i = q
  · simp only [if_pos h1, if_pos h2]; exact chbf_int2
  · simp only [if_pos h1, if_neg h2, mul_one]; exact chbf_int1
  · simp only [if_neg h1, if_pos h2, one_mul]; exact chbf_int1
  · simp only [if_neg h1, if_neg h2, mul_one]; exact integrable_const _

private lemma chbf_prod_eq (p q : Noise') (ξ : Noise' → ℝ) :
    ξ p * ξ q = ∏ i, (fun (i : Noise') (x : ℝ) => (if i = p then x else 1) * (if i = q then x else 1)) i (ξ i) := by
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

private lemma chbf_pair_int (p q : Noise') :
    Integrable (fun ξ : Noise' → ℝ => ξ p * ξ q) (chStd Noise') := by
  have h := Integrable.fintype_prod (ι := Noise') (E := ℝ)
    (f := fun i x => (if i = p then x else 1) * (if i = q then x else 1))
    (μ := fun _ => gaussianReal 0 1) (fun i => chbf_factor_int i p q)
  have e : (fun ξ : Noise' → ℝ => ξ p * ξ q) =
      fun ξ => ∏ i, (fun (i : Noise') (x : ℝ) => (if i = p then x else 1) * (if i = q then x else 1)) i (ξ i) :=
    funext fun ξ => chbf_prod_eq p q ξ
  rw [e]
  exact h

private lemma chbf_pair_eq (p q : Noise') :
    ∫ ξ, ξ p * ξ q ∂(chStd Noise') = if p = q then 1 else 0 := by
  have e : (fun ξ : Noise' → ℝ => ξ p * ξ q) =
      fun ξ => ∏ i, (fun (i : Noise') (x : ℝ) => (if i = p then x else 1) * (if i = q then x else 1)) i (ξ i) :=
    funext fun ξ => chbf_prod_eq p q ξ
  rw [e]
  unfold chStd
  rw [integral_fintype_prod_eq_prod (f := fun (i : Noise') (x : ℝ) =>
    (if i = p then x else 1) * (if i = q then x else 1)) (μ := fun _ => gaussianReal 0 1)]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i = p
    · subst hi
      simp [chbf_sq]
    · simp [hi]
  · rw [if_neg hpq]
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    simp [hpq]

private lemma chbf_chX_int (j k : Fin 6) :
    Integrable (fun ξ : Noise' → ℝ => chXr ξ j * chXr ξ k) (chStd Noise') :=
  chbf_pair_int (0, j) (0, k)

private lemma chbf_chX_eq (j k : Fin 6) :
    ∫ ξ, chXr ξ j * chXr ξ k ∂(chStd Noise') = if j = k then 1 else 0 := by
  have := chbf_pair_eq (0, j) (0, k)
  simpa [chXr] using this

private lemma chbf_beta_expand (a b : Fin 3) (ξ : Noise' → ℝ) :
    chBeta ξ a b ^ 2 = ∑ j, ∑ k, (chKap a b j * chKap a b k) * (chXr ξ j * chXr ξ k) := by
  simp only [chBeta, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma chbf_beta_int (a b : Fin 3) :
    Integrable (fun ξ : Noise' → ℝ => chBeta ξ a b ^ 2) (chStd Noise') := by
  simp_rw [chbf_beta_expand]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    (chbf_chX_int j k).const_mul _

private lemma chbf_beta_eq (a b : Fin 3) :
    ∫ ξ, chBeta ξ a b ^ 2 ∂(chStd Noise') = ∑ j, chKap a b j ^ 2 := by
  simp_rw [chbf_beta_expand]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    (chbf_chX_int j k).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => (chbf_chX_int j k).const_mul _]
  simp only [integral_const_mul, chbf_chX_eq]
  simp [mul_ite, Finset.sum_ite_eq, sq]

private lemma chbf_kap_sq (a b : Fin 3) (j : Fin 6) :
    chKap a b j ^ 2 = (2 * (a : ℝ) + 3) * (2 * (b : ℝ) + 3) * (2 * (j : ℝ) + 3) * ((chKapR a b j : ℚ) : ℝ) ^ 2 := by
  unfold chKap
  rw [mul_pow, Real.sq_sqrt (by positivity)]

theorem ch_beta_frob_sq : ∫ ξ', ∑ a, ∑ b, chBeta ξ' a b ^ 2 ∂(chStd Noise') = 1202 / 91 := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => chbf_beta_int a b]
  have h : ∀ a : Fin 3, ∫ ξ, ∑ b, chBeta ξ a b ^ 2 ∂(chStd Noise') = ∑ b, ∑ j, chKap a b j ^ 2 := by
    intro a
    rw [integral_finsetSum _ fun b _ => chbf_beta_int a b]
    exact Finset.sum_congr rfl fun b _ => chbf_beta_eq a b
  rw [Finset.sum_congr rfl fun a _ => h a]
  simp only [Fin.sum_univ_three, Fin.sum_univ_six, chbf_kap_sq]
  norm_num [chKapR]

private lemma chbf_moment_abstract {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Ω → ℝ) (hS0 : ∀ ω, 0 ≤ S ω) (hS : Integrable S μ) (t : ℝ)
    (ht : 0 < t) (hmean : ∫ ω, S ω ∂μ = t ^ 2) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (hk : k ≤ 2) :
    ∫⁻ ω, ENNReal.ofReal ((r + Real.sqrt (S ω)) ^ k) ∂μ ≤
      ENNReal.ofReal ((r + t) ^ k) := by
  have amgm : ∀ ω, Real.sqrt (S ω) ≤ (S ω / t + t) / 2 := by
    intro ω
    have hs : Real.sqrt (S ω) ^ 2 = S ω := Real.sq_sqrt (hS0 ω)
    have hu : S ω / t * t = S ω := div_mul_cancel₀ _ ht.ne'
    nlinarith [sq_nonneg (Real.sqrt (S ω) - t), Real.sqrt_nonneg (S ω), ht]
  have hq : 0 ≤ r / t + 1 := by have := div_nonneg hr ht.le; linarith
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp
  · -- k = 1: pointwise bound by an affine function of S
    have e1 : ∀ ω, r + (S ω / t + t) / 2 = (r + t / 2) + (1 / (2 * t)) * S ω := by
      intro ω; field_simp; ring
    have hI1 : ∫ ω, (r + (S ω / t + t) / 2) ∂μ = r + t := by
      simp_rw [e1]
      rw [integral_add (integrable_const _) (hS.const_mul _), integral_const, integral_const_mul, hmean]
      simp only [probReal_univ, one_smul]
      field_simp
      ring
    have hint1 : Integrable (fun ω => r + (S ω / t + t) / 2) μ := by
      simp_rw [e1]
      exact (integrable_const _).add (hS.const_mul _)
    have hnn1 : 0 ≤ᵐ[μ] (fun ω => r + (S ω / t + t) / 2) :=
      Filter.Eventually.of_forall fun ω => by
        have := div_nonneg (hS0 ω) ht.le
        show (0:ℝ) ≤ r + (S ω / t + t) / 2
        linarith
    calc ∫⁻ ω, ENNReal.ofReal ((r + Real.sqrt (S ω)) ^ 1) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (r + (S ω / t + t) / 2) ∂μ := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
          rw [pow_one]
          linarith [amgm ω]
      _ = ENNReal.ofReal (∫ ω, (r + (S ω / t + t) / 2) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint1 hnn1).symm
      _ = ENNReal.ofReal ((r + t) ^ 1) := by rw [hI1, pow_one]
  · -- k = 2: (r + s)^2 = r^2 + 2 r s + S with s ≤ (S/t + t)/2
    have hI2 : ∫ ω, (r ^ 2 + r * t + (r / t + 1) * S ω) ∂μ = (r + t) ^ 2 := by
      rw [integral_add (integrable_const _) (hS.const_mul _), integral_const, integral_const_mul, hmean]
      simp only [probReal_univ, one_smul]
      field_simp
    have hint2 : Integrable (fun ω => r ^ 2 + r * t + (r / t + 1) * S ω) μ :=
      (integrable_const _).add (hS.const_mul _)
    have hnn2 : 0 ≤ᵐ[μ] (fun ω => r ^ 2 + r * t + (r / t + 1) * S ω) :=
      Filter.Eventually.of_forall fun ω => by
        show (0:ℝ) ≤ r ^ 2 + r * t + (r / t + 1) * S ω
        have h1 := mul_nonneg hq (hS0 ω)
        have h2 := mul_nonneg hr ht.le
        nlinarith [sq_nonneg r]
    calc ∫⁻ ω, ENNReal.ofReal ((r + Real.sqrt (S ω)) ^ 2) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (r ^ 2 + r * t + (r / t + 1) * S ω) ∂μ := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
          have hs : Real.sqrt (S ω) ^ 2 = S ω := Real.sq_sqrt (hS0 ω)
          have hmul : r * Real.sqrt (S ω) ≤ r * ((S ω / t + t) / 2) :=
            mul_le_mul_of_nonneg_left (amgm ω) hr
          have hexp : r * ((S ω / t + t) / 2) = r * (S ω / t) / 2 + r * t / 2 := by ring
          have e1 : (r + Real.sqrt (S ω)) ^ 2 = r ^ 2 + 2 * (r * Real.sqrt (S ω)) + S ω := by
            rw [add_sq, hs]; ring
          have e3 : r ^ 2 + r * t + (r / t + 1) * S ω =
              r ^ 2 + r * t + r * (S ω / t) + S ω := by ring
          rw [e1, e3]
          rw [hexp] at hmul
          linarith
      _ = ENNReal.ofReal (∫ ω, (r ^ 2 + r * t + (r / t + 1) * S ω) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint2 hnn2).symm
      _ = ENNReal.ofReal ((r + t) ^ 2) := by rw [hI2]

theorem ch_beta_frob_moment {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (hk : k ≤ 2) :
    ∫⁻ ξ', ENNReal.ofReal ((r + Real.sqrt (∑ a, ∑ b, chBeta ξ' a b ^ 2)) ^ k) ∂(chStd Noise') ≤
      ENNReal.ofReal ((r + Real.sqrt (1202 / 91)) ^ k) := by
  have : IsProbabilityMeasure (chStd Noise') := by unfold chStd; infer_instance
  exact chbf_moment_abstract (chStd Noise') (fun ξ => ∑ a, ∑ b, chBeta ξ a b ^ 2)
    (fun ξ => by positivity) (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      chbf_beta_int a b) (Real.sqrt (1202 / 91)) (Real.sqrt_pos.mpr (by norm_num))
    (by rw [Real.sq_sqrt (by norm_num)]; exact ch_beta_frob_sq) hr k hk

end GwPaper.Cr
