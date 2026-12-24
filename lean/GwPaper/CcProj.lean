-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcLagOrth

/-!
# CcProj: finite Laguerre projection, error identity and Bessel's inequality (package)

For `H` with `∫ H² w < ∞` (`w = x e^{-x}` on `(0,∞)`), `a_m = ccCoef H m = ∫ H L_m w` and
`P_N H = ccProj H N = Σ_{m ≤ N} a_m/(m+1) L_m`:
* `cc_integrableOn_proj_err_sq`: `(H - P_N H)² w` is integrable;
* `cc_coef_proj`: `∫ P_N H · L_n w = a_n` for `n ≤ N`;
* `cc_proj_error`: `∫ (H - P_N H)² w = ∫ H² w - Σ_{m ≤ N} a_m²/(m+1)`;
* `cc_bessel_sum`: `Σ_{m ≤ N} a_m²/(m+1) ≤ ∫ H² w`.
No completeness is used here (pure orthogonality, CcLagOrth).

## Proof plan
1. Integrability: `P_N H` is a finite combination of `L_m`, so `(P_N H)² w`, `H · P_N H · w` and `H² w` are integrable
   (CcLagBasic `cc_integrableOn_lag_mul_lag_w`, `cc_integrableOn_mul_lag`, `integrable_finsetSum`); expand
   `(H - P)² = H² - 2 H P + P²` and use `Integrable.add/sub/const_mul` (`IntegrableOn.congr_fun` for the shape).
2. `cc_coef_proj`: `∫ P_N H L_n w = Σ_{m ≤ N} a_m/(m+1) ∫ L_m L_n w = a_n/(n+1) (n+1) = a_n`
   (`integral_finsetSum`, `integral_const_mul`, `CcLagOrth.cc_lag_orth`, `Finset.sum_ite_eq'`, `n ∈ range (N+1)`).
3. `cc_proj_error`: `∫ (H-P)² w = ∫ H² w - 2 ∫ H P w + ∫ P² w`; `∫ H P w = Σ_m a_m/(m+1) a_m = Σ a_m²/(m+1)`
   (linearity, `ccCoef`); `∫ P² w = Σ_m a_m/(m+1) ∫ P L_m w = Σ_m a_m²/(m+1)` (step 2). `ring`.
4. `cc_bessel_sum`: `cc_proj_error` and `setIntegral_nonneg measurableSet_Ioi` (integrand `(H-P)² x e^{-x} ≥ 0` on `Ioi 0`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem ccp_expand (H G : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    G x * ccProj H N x * x * Real.exp (-x) =
      ∑ m ∈ Finset.range (N + 1),
        ccCoef H m / ((m : ℝ) + 1) * (G x * lagL m x * x * Real.exp (-x)) := by
  unfold ccProj
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun m _ => by ring)

private theorem ccp_int_expand (H G : ℝ → ℝ) (N : ℕ)
    (hG : ∀ m : ℕ, IntegrableOn (fun x => G x * lagL m x * x * Real.exp (-x)) (Ioi 0)) :
    IntegrableOn (fun x => G x * ccProj H N x * x * Real.exp (-x)) (Ioi 0) := by
  have : IntegrableOn (fun x => ∑ m ∈ Finset.range (N + 1),
        ccCoef H m / ((m : ℝ) + 1) * (G x * lagL m x * x * Real.exp (-x))) (Ioi 0) :=
    integrable_finsetSum _ (fun m _ => (hG m).const_mul _)
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  exact (ccp_expand H G N x).symm

private theorem ccp_integral_expand (H G : ℝ → ℝ) (N : ℕ)
    (hG : ∀ m : ℕ, IntegrableOn (fun x => G x * lagL m x * x * Real.exp (-x)) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), G x * ccProj H N x * x * Real.exp (-x) =
      ∑ m ∈ Finset.range (N + 1), ccCoef H m / ((m : ℝ) + 1) *
        ∫ x in Ioi (0 : ℝ), G x * lagL m x * x * Real.exp (-x) := by
  simp_rw [ccp_expand H G N]
  rw [integral_finsetSum _ (fun m _ => (hG m).const_mul _)]
  exact Finset.sum_congr rfl (fun m _ => integral_const_mul _ _)

private theorem ccp_int_P_lag (H : ℝ → ℝ) (N n : ℕ) :
    IntegrableOn (fun x => ccProj H N x * lagL n x * x * Real.exp (-x)) (Ioi 0) := by
  have h1 : ∀ x, ccProj H N x * lagL n x * x * Real.exp (-x) =
      ∑ m ∈ Finset.range (N + 1), ccCoef H m / ((m : ℝ) + 1) *
        (lagL m x * lagL n x * x * Real.exp (-x)) := by
    intro x
    unfold ccProj
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  simp_rw [h1]
  exact integrable_finsetSum _ (fun m _ => (cc_integrableOn_lag_mul_lag_w m n).const_mul _)

private theorem ccp_int_P_P (H : ℝ → ℝ) (N : ℕ) :
    IntegrableOn (fun x => ccProj H N x * ccProj H N x * x * Real.exp (-x)) (Ioi 0) :=
  ccp_int_expand H (ccProj H N) N (fun m => ccp_int_P_lag H N m)

private theorem ccp_int_H_P {H : ℝ → ℝ} (hH : Measurable H)
    (hH2 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x)) (Ioi 0)) (N : ℕ) :
    IntegrableOn (fun x => H x * ccProj H N x * x * Real.exp (-x)) (Ioi 0) :=
  ccp_int_expand H H N (fun m => cc_integrableOn_mul_lag hH.aestronglyMeasurable hH2 m)

private theorem ccp_coef_proj {H : ℝ → ℝ} {N n : ℕ} (hn : n ≤ N) :
    ∫ x in Ioi (0 : ℝ), ccProj H N x * lagL n x * x * Real.exp (-x) = ccCoef H n := by
  have h1 : ∀ x, ccProj H N x * lagL n x * x * Real.exp (-x) =
      ∑ m ∈ Finset.range (N + 1), ccCoef H m / ((m : ℝ) + 1) *
        (lagL m x * lagL n x * x * Real.exp (-x)) := by
    intro x
    unfold ccProj
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  simp_rw [h1]
  rw [integral_finsetSum _ (fun m _ => (cc_integrableOn_lag_mul_lag_w m n).const_mul _)]
  have h2 : ∀ m ∈ Finset.range (N + 1), ∫ x in Ioi (0 : ℝ), ccCoef H m / ((m : ℝ) + 1) *
        (lagL m x * lagL n x * x * Real.exp (-x)) =
      if m = n then ccCoef H m else 0 := by
    intro m _
    rw [integral_const_mul, cc_lag_orth]
    by_cases h : m = n
    · subst h
      rw [if_pos rfl, if_pos rfl]
      field_simp
    · rw [if_neg h, if_neg h]; simp
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' (Finset.range (N + 1)) n (fun m => ccCoef H m),
    if_pos (Finset.mem_range.mpr (by omega))]

theorem cc_integrableOn_proj_err_sq {H : ℝ → ℝ} (hH : Measurable H)
    (hH2 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x)) (Ioi 0)) (N : ℕ) :
    IntegrableOn (fun x => (H x - ccProj H N x) ^ 2 * x * Real.exp (-x)) (Ioi 0) := by
  have i1 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x) -
      2 * (H x * ccProj H N x * x * Real.exp (-x))) (Ioi 0) :=
    hH2.sub ((ccp_int_H_P hH hH2 N).const_mul 2)
  have h : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x) -
      2 * (H x * ccProj H N x * x * Real.exp (-x)) +
        ccProj H N x * ccProj H N x * x * Real.exp (-x)) (Ioi 0) := i1.add (ccp_int_P_P H N)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  ring

theorem cc_coef_proj {H : ℝ → ℝ} (hH : Measurable H)
    (hH2 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x)) (Ioi 0)) {N n : ℕ} (hn : n ≤ N) :
    ∫ x in Ioi (0 : ℝ), ccProj H N x * lagL n x * x * Real.exp (-x) = ccCoef H n := by
  exact ccp_coef_proj hn

theorem cc_proj_error {H : ℝ → ℝ} (hH : Measurable H)
    (hH2 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x)) (Ioi 0)) (N : ℕ) :
    ∫ x in Ioi (0 : ℝ), (H x - ccProj H N x) ^ 2 * x * Real.exp (-x) =
      (∫ x in Ioi (0 : ℝ), H x ^ 2 * x * Real.exp (-x)) -
        ∑ m ∈ Finset.range (N + 1), ccCoef H m ^ 2 / ((m : ℝ) + 1) := by
  have hHP := ccp_int_H_P hH hH2 N
  have hPP := ccp_int_P_P H N
  have e1 : ∫ x in Ioi (0 : ℝ), H x * ccProj H N x * x * Real.exp (-x) =
      ∑ m ∈ Finset.range (N + 1), ccCoef H m ^ 2 / ((m : ℝ) + 1) := by
    rw [ccp_integral_expand H H N (fun m => cc_integrableOn_mul_lag hH.aestronglyMeasurable hH2 m)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    unfold ccCoef
    ring
  have e2 : ∫ x in Ioi (0 : ℝ), ccProj H N x * ccProj H N x * x * Real.exp (-x) =
      ∑ m ∈ Finset.range (N + 1), ccCoef H m ^ 2 / ((m : ℝ) + 1) := by
    rw [ccp_integral_expand H (ccProj H N) N (fun m => ccp_int_P_lag H N m)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [ccp_coef_proj (by have := Finset.mem_range.mp ‹m ∈ Finset.range (N + 1)›; omega)]
    ring
  have h : ∀ x, (H x - ccProj H N x) ^ 2 * x * Real.exp (-x) =
      H x ^ 2 * x * Real.exp (-x) - 2 * (H x * ccProj H N x * x * Real.exp (-x)) +
        ccProj H N x * ccProj H N x * x * Real.exp (-x) := by
    intro x; ring
  simp_rw [h]
  have i1 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x) -
      2 * (H x * ccProj H N x * x * Real.exp (-x))) (Ioi 0) := hH2.sub (hHP.const_mul 2)
  rw [integral_add i1 hPP, integral_sub hH2 (hHP.const_mul 2), integral_const_mul, e1, e2]
  ring

theorem cc_bessel_sum {H : ℝ → ℝ} (hH : Measurable H)
    (hH2 : IntegrableOn (fun x => H x ^ 2 * x * Real.exp (-x)) (Ioi 0)) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), ccCoef H m ^ 2 / ((m : ℝ) + 1) ≤
      ∫ x in Ioi (0 : ℝ), H x ^ 2 * x * Real.exp (-x) := by
  have h := cc_proj_error hH hH2 N
  have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (H x - ccProj H N x) ^ 2 * x * Real.exp (-x) := by
    refine setIntegral_nonneg measurableSet_Ioi (fun x hx => ?_)
    have hx' : (0 : ℝ) < x := hx
    have := Real.exp_pos (-x)
    positivity
  linarith

end GwPaper.Cr
