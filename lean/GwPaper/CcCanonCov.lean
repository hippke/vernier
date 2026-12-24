-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcCanon
import GwPaper.CcRcov

/-!
# CcCanonCov: second moments of the canonical correlated pair (package)

For `(X, Y) ~ ccPair g`, i.e. `X = Z`, `Y = Rcov(g)ᵀ Z + s W` with `s = √(1-|g|²)`, `Z, W` iid `eta4`:
* `cc_pair_cov11`: `E X_i X_j = δ_ij`;
* `cc_pair_cov12`: `E X_i Y_j = (Rcov g)_{ij}`;
* `cc_pair_cov22`: `E Y_i Y_j = δ_ij` when `|g| ≤ 1` (`Rcov(g)ᵀ Rcov(g) = |g|² I`, CcRcov).

## Proof plan
1. `integral_map` (CcCanon `cc_canon_measurable`; integrands continuous) moves everything to `eta4.prod eta4`, with
   `X_i = z_i`, `Y_j = Σ_k R_{kj} z_k + s w_j` (`R = Rcov g`).
2. Product-measure moments: `∫ z_k z_l = δ_kl`, `∫ z_k w_l = (∫ z_k)(∫ w_l) = 0` (`integral_prod_mul`),
   `∫ w_k w_l = δ_kl` (CcEta4 `cc_eta4_cov`, `cc_eta4_mean`; transfer `∫ f(p.1) d(μ.prod ν) = ∫ f dμ` for probability
   `ν`: `integral_prod` + `integral_const` + `measure_univ`, or Mathlib `integral_fun_fst`).
   Integrability of every product: `Integrable.prod_mul` / `MemLp` products of the coordinate functions.
3. `cov11`: step 2. `cov12`: `E z_i (Σ_k R_{kj} z_k + s w_j) = Σ_k R_{kj} δ_ik + 0 = R_{ij}`
   (`Finset.sum_ite_eq`). `cov22`: `E Y_i Y_j = Σ_{k,l} R_{ki} R_{lj} δ_kl + s² δ_ij = (Σ_k R_{ki} R_{kj}) + s² δ_ij
   = (|g|² + (1 - |g|²)) δ_ij` (CcRcov `cc_rcov_gram`; `Real.sq_sqrt` with `0 ≤ 1 - ‖g‖²` from `hg`,
   `pow_le_one₀`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem cccov_map (g : ℂ) (f : V4 × V4 → ℝ) (hf : Continuous f) :
    ∫ p, f p ∂(ccPair g) = ∫ p, f (ccCanon g p) ∂(eta4.prod eta4) := by
  have := cc_eta4_isProb
  unfold ccPair
  exact integral_map (cc_canon_measurable g).aemeasurable hf.aestronglyMeasurable

private theorem cccov_zz (k l : Fin 4) :
    ∫ p : V4 × V4, p.1 k * p.1 l ∂(eta4.prod eta4) = if k = l then 1 else 0 := by
  have := cc_eta4_isProb
  rw [integral_fun_fst (fun z : V4 => z k * z l), cc_eta4_cov]
  simp

private theorem cccov_ww (k l : Fin 4) :
    ∫ p : V4 × V4, p.2 k * p.2 l ∂(eta4.prod eta4) = if k = l then 1 else 0 := by
  have := cc_eta4_isProb
  rw [integral_fun_snd (fun z : V4 => z k * z l), cc_eta4_cov]
  simp

private theorem cccov_zw (k l : Fin 4) :
    ∫ p : V4 × V4, p.1 k * p.2 l ∂(eta4.prod eta4) = 0 := by
  have := cc_eta4_isProb
  rw [integral_prod_mul (fun z : V4 => z k) (fun z : V4 => z l), cc_eta4_mean]
  simp

private theorem cccov_wz (k l : Fin 4) :
    ∫ p : V4 × V4, p.2 k * p.1 l ∂(eta4.prod eta4) = 0 := by
  have : (fun p : V4 × V4 => p.2 k * p.1 l) = fun p => p.1 l * p.2 k := by
    funext p; ring
  rw [this]; exact cccov_zw l k

private theorem cccov_zz_int (k l : Fin 4) :
    Integrable (fun p : V4 × V4 => p.1 k * p.1 l) (eta4.prod eta4) := by
  have := cc_eta4_isProb
  exact (cc_eta4_integrable_mul k l).comp_fst eta4

private theorem cccov_ww_int (k l : Fin 4) :
    Integrable (fun p : V4 × V4 => p.2 k * p.2 l) (eta4.prod eta4) := by
  have := cc_eta4_isProb
  exact (cc_eta4_integrable_mul k l).comp_snd eta4

private theorem cccov_zw_int (k l : Fin 4) :
    Integrable (fun p : V4 × V4 => p.1 k * p.2 l) (eta4.prod eta4) :=
  (cc_eta4_integrable_coord k).mul_prod (cc_eta4_integrable_coord l)

private theorem cccov_wz_int (k l : Fin 4) :
    Integrable (fun p : V4 × V4 => p.2 k * p.1 l) (eta4.prod eta4) := by
  have : (fun p : V4 × V4 => p.2 k * p.1 l) = fun p => p.1 l * p.2 k := by
    funext p; ring
  rw [this]; exact cccov_zw_int l k

theorem cc_pair_cov11 (g : ℂ) (i j : Fin 4) :
    ∫ p, p.1 i * p.1 j ∂(ccPair g) = if i = j then 1 else 0 := by
  rw [cccov_map g _ (by fun_prop)]
  exact cccov_zz i j

theorem cc_pair_cov12 (g : ℂ) (i j : Fin 4) :
    ∫ p, p.1 i * p.2 j ∂(ccPair g) = Rcov g i j := by
  rw [cccov_map g _ (by fun_prop)]
  have h : (fun p : V4 × V4 => (ccCanon g p).1 i * (ccCanon g p).2 j) =
      fun p => (∑ k, Rcov g k j * (p.1 i * p.1 k)) + Real.sqrt (1 - ‖g‖ ^ 2) * (p.1 i * p.2 j) := by
    funext p
    simp only [ccCanon, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_add]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  rw [h, integral_add, integral_finsetSum, integral_const_mul]
  · simp only [integral_const_mul, cccov_zz, cccov_zw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, add_zero]
  · exact fun k _ => (cccov_zz_int i k).const_mul _
  · exact integrable_finsetSum _ fun k _ => (cccov_zz_int i k).const_mul _
  · exact (cccov_zw_int i j).const_mul _

theorem cc_pair_cov22 (g : ℂ) (hg : ‖g‖ ≤ 1) (i j : Fin 4) :
    ∫ p, p.2 i * p.2 j ∂(ccPair g) = if i = j then 1 else 0 := by
  rw [cccov_map g _ (by fun_prop)]
  set s := Real.sqrt (1 - ‖g‖ ^ 2) with hs
  have hs2 : s * s = 1 - ‖g‖ ^ 2 := by
    rw [hs]; exact Real.mul_self_sqrt (by nlinarith [norm_nonneg g])
  have h : (fun p : V4 × V4 => (ccCanon g p).2 i * (ccCanon g p).2 j) =
      fun p => (∑ k, ∑ l, (Rcov g k i * Rcov g l j) * (p.1 k * p.1 l)) +
        ((∑ k, (Rcov g k i * s) * (p.1 k * p.2 j)) +
        ((∑ l, (s * Rcov g l j) * (p.2 i * p.1 l)) + (s * s) * (p.2 i * p.2 j))) := by
    funext p
    simp only [ccCanon, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_four]
    ring
  have iA : ∀ k, Integrable (fun p : V4 × V4 => ∑ l, (Rcov g k i * Rcov g l j) * (p.1 k * p.1 l))
      (eta4.prod eta4) := fun k =>
    integrable_finsetSum _ fun l _ => (cccov_zz_int k l).const_mul _
  have iB : Integrable (fun p : V4 × V4 => ∑ k, (Rcov g k i * s) * (p.1 k * p.2 j)) (eta4.prod eta4) :=
    integrable_finsetSum _ fun k _ => (cccov_zw_int k j).const_mul _
  have iC : Integrable (fun p : V4 × V4 => ∑ l, (s * Rcov g l j) * (p.2 i * p.1 l)) (eta4.prod eta4) :=
    integrable_finsetSum _ fun l _ => (cccov_wz_int i l).const_mul _
  have iD : Integrable (fun p : V4 × V4 => (s * s) * (p.2 i * p.2 j)) (eta4.prod eta4) :=
    (cccov_ww_int i j).const_mul _
  have iAA : Integrable (fun p : V4 × V4 => ∑ k, ∑ l, (Rcov g k i * Rcov g l j) * (p.1 k * p.1 l))
      (eta4.prod eta4) := integrable_finsetSum _ fun k _ => iA k
  have iCD : Integrable (fun p : V4 × V4 => (∑ l, (s * Rcov g l j) * (p.2 i * p.1 l)) +
      (s * s) * (p.2 i * p.2 j)) (eta4.prod eta4) := iC.add iD
  have iBCD : Integrable (fun p : V4 × V4 => (∑ k, (Rcov g k i * s) * (p.1 k * p.2 j)) +
      ((∑ l, (s * Rcov g l j) * (p.2 i * p.1 l)) + (s * s) * (p.2 i * p.2 j))) (eta4.prod eta4) :=
    iB.add iCD
  rw [h, integral_add iAA iBCD, integral_add iB iCD, integral_add iC iD,
    integral_finsetSum _ fun k _ => iA k, integral_finsetSum _ fun k _ => (cccov_zw_int k j).const_mul _,
    integral_finsetSum _ fun l _ => (cccov_wz_int i l).const_mul _, integral_const_mul]
  have e1 : ∀ k, ∫ p : V4 × V4, ∑ l, (Rcov g k i * Rcov g l j) * (p.1 k * p.1 l) ∂(eta4.prod eta4)
      = Rcov g k i * Rcov g k j := by
    intro k
    rw [integral_finsetSum _ fun l _ => (cccov_zz_int k l).const_mul _]
    simp only [integral_const_mul, cccov_zz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp only [e1, integral_const_mul, cccov_zw, cccov_wz, cccov_ww, mul_zero, Finset.sum_const_zero,
    zero_add, cc_rcov_gram, hs2]
  split_ifs <;> ring

end GwPaper.Cr
