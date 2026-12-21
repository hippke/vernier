-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.SecondMoment
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frame-ceiling core lemmas (Mathlib + GWCeiling.SecondMoment only)

Core lemmas for the frame-based ceiling:

* `monomial_le_weighted_sq`, `sum_coeff_monomial_le` (Theorem F, step F2): for a permutation-symmetric
 nonnegative coefficient family `a α` on multi-indices of degree `≥ 2` (the squared Hermite
 coefficients of a radial function) and singular values `r ∈ [0,1]^d`,
 `∑ a α r^α ≤ (∑ r_i^2 / d) ∑ a α`. With the Mehler expansion this is
 `Cov₀(h(|X_u|²), h(|X_v|²)) ≤ ‖R_uv‖_F² / d · Var h`.
* `tight_frame_frobenius`, `frame_frobenius_le` (Theorem F, step F3): template averaged
 `∑_{u,v} ‖W_uᵀ W_v‖_F²` equals (tight frame) or is bounded by (frame bound `c`) `c ∑_u ‖W_u‖_F²`.
* `frame_capped_bound` (Theorem F, step F4): the capped second-moment bound with any proven
 variance bound in place of the independent-cell variance.
* `adaptive_design_power_le`, `adaptive_design_power_le_sqrt` (Theorem D): an adaptive algorithm whose
 realised sample set ranges over a finite family `T` (soft partition `e S`) has power at most
 `(1 - m) + α m + √(|T| α V)`.
* `clamped_count_ge_max`, `clamped_count_eq_max`, `clamped_count_mono`, `clamped_count_gapped_ge`
 (Theorem G): the per-dimension clamped box count of a gapped sample set is at least that of the
 contiguous span once the leading Gram products are ordered (closes audit finding 9 up to the
 Cauchy–Binet identity).
-/

noncomputable section

open MeasureTheory Finset
open scoped BigOperators

namespace GWCeiling

/-! ### Theorem F, step F2: weighted AM–GM on Hermite monomials -/

theorem monomial_le_weighted_sq {d : ℕ} (r : Fin d → ℝ) (α : Fin d → ℕ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (hα : 2 ≤ ∑ i, α i) :
    ∏ i, r i ^ α i ≤ ∑ i, ((α i : ℝ) / ((∑ j, α j : ℕ) : ℝ)) * r i ^ 2 := by
  set n : ℕ := ∑ j, α j with hn_def
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw0 : ∀ i ∈ (univ : Finset (Fin d)), 0 ≤ (α i : ℝ) / n := fun i _ => by positivity
  have hw1 : ∑ i ∈ (univ : Finset (Fin d)), (α i : ℝ) / n = 1 := by
    rw [← Finset.sum_div]
    have : (∑ i, (α i : ℝ)) = (n : ℝ) := by rw [hn_def, Nat.cast_sum]
    rw [this, div_self (ne_of_gt hnpos)]
  have hz : ∀ i ∈ (univ : Finset (Fin d)), 0 ≤ r i ^ n := fun i _ => pow_nonneg (hr0 i) n
  have key := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin d))
    (fun i => (α i : ℝ) / n) (fun i => r i ^ n) hw0 hw1 hz
  have hL : ∀ i, (r i ^ n) ^ ((α i : ℝ) / n) = r i ^ α i := by
    intro i
    rw [← Real.rpow_natCast (r i) n, ← Real.rpow_mul (hr0 i)]
    have : (n : ℝ) * ((α i : ℝ) / n) = (α i : ℝ) := by field_simp
    rw [this, Real.rpow_natCast]
  simp only [hL] at key
  refine key.trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hpow : r i ^ n ≤ r i ^ 2 := pow_le_pow_of_le_one (hr0 i) (hr1 i) hα
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Reindexing a sum over a swap-invariant family by `α ↦ α ∘ swap i j`. -/
theorem sum_swap_reindex {d : ℕ} (s : Finset (Fin d → ℕ)) (F : (Fin d → ℕ) → ℝ)
    (hs : ∀ α ∈ s, ∀ i j : Fin d, (α ∘ Equiv.swap i j) ∈ s) (i j : Fin d) :
    ∑ α ∈ s, F (α ∘ Equiv.swap i j) = ∑ α ∈ s, F α := by
  refine Finset.sum_nbij' (fun α => α ∘ Equiv.swap i j) (fun α => α ∘ Equiv.swap i j)
    (fun α hα => hs α hα i j) (fun α hα => hs α hα i j) ?_ ?_ ?_
  · intro α _; funext k; simp [Function.comp, Equiv.swap_apply_self]
  · intro α _; funext k; simp [Function.comp, Equiv.swap_apply_self]
  · intro α _; rfl

theorem sum_comp_swap_eq {d : ℕ} (α : Fin d → ℕ) (i j : Fin d) :
    ∑ k, (α ∘ Equiv.swap i j) k = ∑ k, α k :=
  Equiv.sum_comp (Equiv.swap i j) α

/-- Theorem F, step F2: `∑ a α r^α ≤ (‖r‖² / d) ∑ a α` for permutation-symmetric `a ≥ 0`. -/
theorem sum_coeff_monomial_le {d : ℕ} (hd : 0 < d) (s : Finset (Fin d → ℕ))
    (a : (Fin d → ℕ) → ℝ) (ha0 : ∀ α ∈ s, 0 ≤ a α) (hdeg : ∀ α ∈ s, 2 ≤ ∑ i, α i)
    (hs : ∀ α ∈ s, ∀ i j : Fin d, (α ∘ Equiv.swap i j) ∈ s)
    (ha : ∀ α ∈ s, ∀ i j : Fin d, a (α ∘ Equiv.swap i j) = a α)
    (r : Fin d → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    ∑ α ∈ s, a α * ∏ i, r i ^ α i ≤ ((∑ i, r i ^ 2) / d) * ∑ α ∈ s, a α := by
  -- A i := ∑ a α * α_i / |α|
  set A : Fin d → ℝ := fun i => ∑ α ∈ s, a α * ((α i : ℝ) / ((∑ j, α j : ℕ) : ℝ)) with hA
  have step1 : ∑ α ∈ s, a α * ∏ i, r i ^ α i ≤ ∑ i, r i ^ 2 * A i := by
    calc ∑ α ∈ s, a α * ∏ i, r i ^ α i
        ≤ ∑ α ∈ s, a α * ∑ i, ((α i : ℝ) / ((∑ j, α j : ℕ) : ℝ)) * r i ^ 2 := by
          refine Finset.sum_le_sum fun α hα => ?_
          exact mul_le_mul_of_nonneg_left (monomial_le_weighted_sq r α hr0 hr1 (hdeg α hα))
            (ha0 α hα)
      _ = ∑ i, r i ^ 2 * A i := by
          simp only [hA, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
          ring
  -- symmetry: A i = A j
  have hsym : ∀ i j : Fin d, A i = A j := by
    intro i j
    let F : (Fin d → ℕ) → ℝ := fun α => a α * ((α i : ℝ) / ((∑ k, α k : ℕ) : ℝ))
    have e := sum_swap_reindex s F hs i j
    have hAi : A i = ∑ α ∈ s, F α := rfl
    have hAj : A j = ∑ α ∈ s, F (α ∘ Equiv.swap i j) := by
      simp only [hA, F]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [ha α hα i j, sum_comp_swap_eq α i j]
      simp [Function.comp_apply, Equiv.swap_apply_left]
    rw [hAi, hAj, e]
  -- sum of A i over i equals ∑ a α
  have hsum : ∑ i, A i = ∑ α ∈ s, a α := by
    simp only [hA]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [← Finset.mul_sum, ← Finset.sum_div]
    have hpos : (0 : ℝ) < ((∑ j, α j : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < ∑ j, α j by have := hdeg α hα; omega)
    have : (∑ i, (α i : ℝ)) = ((∑ j, α j : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
    rw [this, div_self (ne_of_gt hpos), mul_one]
  have hAi : ∀ i, A i = (∑ α ∈ s, a α) / d := by
    intro i
    have : ∑ k, A k = (d : ℝ) * A i := by
      rw [Finset.sum_congr rfl (fun k _ => hsym k i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    rw [eq_div_iff (ne_of_gt hdpos), ← hsum, this]; ring
  calc ∑ α ∈ s, a α * ∏ i, r i ^ α i ≤ ∑ i, r i ^ 2 * A i := step1
    _ = ((∑ i, r i ^ 2) / d) * ∑ α ∈ s, a α := by
        simp only [hAi]
        rw [← Finset.sum_mul]; ring

/-! ### Theorem F, step F3: frame identity for the template Gram blocks -/

theorem tight_frame_frobenius {n d : ℕ} {ι : Type*} (U : Finset ι)
    (W : ι → Matrix (Fin n) (Fin d) ℝ) (c : ℝ)
    (hF : ∑ v ∈ U, W v * (W v).transpose = c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∑ u ∈ U, ∑ v ∈ U, ((W u).transpose * W v * ((W u).transpose * W v).transpose).trace =
      c * ∑ u ∈ U, ((W u).transpose * W u).trace := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : ∀ v, (W u).transpose * W v * ((W u).transpose * W v).transpose =
      (W u).transpose * (W v * (W v).transpose) * W u := by
    intro v
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  simp only [h1]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hF]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-! ### Theorem D: adaptive designs with finitely many realised sample sets -/

theorem adaptive_design_power_le
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {ι : Type*} (T : Finset ι)
    {f : X → ℝ} (hf_int : Integrable f P₀) (hf1 : ∫ x, f x ∂P₀ = 1)
    {e g : ι → X → ℝ}
    (he_meas : ∀ S ∈ T, Measurable (e S)) (he0 : ∀ S ∈ T, ∀ x, 0 ≤ e S x)
    (he1 : ∀ S ∈ T, ∀ x, e S x ≤ 1) (he_sum : ∀ x, ∑ S ∈ T, e S x = 1)
    (hg_meas : ∀ S ∈ T, Measurable (g S)) (hg0 : ∀ S ∈ T, ∀ x, 0 ≤ g S x)
    (hg_sq : ∀ S ∈ T, Integrable (fun x => g S x ^ 2) P₀)
    (hg_le : ∀ x, ∑ S ∈ T, e S x * g S x ≤ f x)
    {m V : ℝ} (hm : ∫ x, ∑ S ∈ T, e S x * g S x ∂P₀ = m) (hm0 : 0 ≤ m)
    (hV : ∀ S ∈ T, ∫ x, (g S x - m) ^ 2 ∂P₀ ≤ V)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {α : ℝ} (hlevel : ∫ x, φ x ∂P₀ ≤ α) {t : ℝ} (ht : 0 < t) :
    ∫ x, φ x * f x ∂P₀ ≤ (1 - m) + α * m + (t * α + (T.card : ℝ) * V / t) / 2 := by
  -- integrability
  have hgS_int : ∀ S ∈ T, Integrable (g S) P₀ := fun S hS =>
    integrable_of_integrable_sq (hg_meas S hS) (hg_sq S hS)
  have hφ_int : Integrable φ P₀ := by
    refine (integrable_const (1 : ℝ)).mono' hφ_meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 x)]; exact hφ1 x
  have heg_int : ∀ S ∈ T, Integrable (fun x => e S x * g S x) P₀ := by
    intro S hS
    refine (hgS_int S hS).mono' ((he_meas S hS).mul (hg_meas S hS)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (he0 S hS x) (hg0 S hS x))]
    exact mul_le_of_le_one_left (hg0 S hS x) (he1 S hS x)
  have hG_int : Integrable (fun x => ∑ S ∈ T, e S x * g S x) P₀ := integrable_finsetSum _ heg_int
  have hsq_int : ∀ S ∈ T, Integrable (fun x => (g S x - m) ^ 2) P₀ := by
    intro S hS
    have h1 := hg_sq S hS
    have h2 := (hgS_int S hS).const_mul (2 * m)
    have h3 : Integrable (fun _ : X => m ^ 2) P₀ := integrable_const _
    have := (h1.sub h2).add h3
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hR_int : Integrable (fun x => ∑ S ∈ T, (g S x - m) ^ 2) P₀ := integrable_finsetSum _ hsq_int
  have hφf_int : Integrable (fun x => φ x * f x) P₀ :=
    hf_int.bdd_mul hφ_meas.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 x)]; exact hφ1 x)
  -- pointwise inequality
  have hpt : ∀ x, φ x * f x ≤ (f x - ∑ S ∈ T, e S x * g S x) + m * φ x +
      (t * φ x + (∑ S ∈ T, (g S x - m) ^ 2) / t) / 2 := by
    intro x
    set G := ∑ S ∈ T, e S x * g S x
    have hfG : 0 ≤ f x - G := sub_nonneg.2 (hg_le x)
    have h1 : φ x * f x ≤ (f x - G) + φ x * G := by nlinarith [hφ1 x, hφ0 x]
    have h2 : φ x * G = ∑ S ∈ T, φ x * e S x * (g S x - m) + m * φ x := by
      have : ∑ S ∈ T, φ x * e S x * (g S x - m) =
          φ x * G - m * φ x * ∑ S ∈ T, e S x := by
        simp only [G, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_; ring
      rw [this, he_sum x]; ring
    have h3 : ∀ S ∈ T, φ x * e S x * (g S x - m) ≤
        (t * (φ x * e S x) + (g S x - m) ^ 2 / t) / 2 := by
      intro S hS
      have hp0 : 0 ≤ φ x * e S x := mul_nonneg (hφ0 x) (he0 S hS x)
      have hp1 : φ x * e S x ≤ 1 := by
        calc φ x * e S x ≤ 1 * 1 := mul_le_mul (hφ1 x) (he1 S hS x) (he0 S hS x) zero_le_one
          _ = 1 := one_mul 1
      have hsq : (φ x * e S x) ^ 2 ≤ φ x * e S x := by nlinarith
      have hamgm : φ x * e S x * (g S x - m) ≤ (t * (φ x * e S x) ^ 2 + (g S x - m) ^ 2 / t) / 2 := by
        have : 0 ≤ (t * (φ x * e S x) - (g S x - m)) ^ 2 / t := by positivity
        have hexp : (t * (φ x * e S x) - (g S x - m)) ^ 2 / t =
            t * (φ x * e S x) ^ 2 + (g S x - m) ^ 2 / t - 2 * (φ x * e S x * (g S x - m)) := by
          field_simp; ring
        linarith
      have : t * (φ x * e S x) ^ 2 ≤ t * (φ x * e S x) := mul_le_mul_of_nonneg_left hsq ht.le
      linarith
    have h4 : ∑ S ∈ T, φ x * e S x * (g S x - m) ≤
        (t * φ x + (∑ S ∈ T, (g S x - m) ^ 2) / t) / 2 := by
      calc ∑ S ∈ T, φ x * e S x * (g S x - m)
          ≤ ∑ S ∈ T, (t * (φ x * e S x) + (g S x - m) ^ 2 / t) / 2 := Finset.sum_le_sum h3
        _ = (t * φ x * ∑ S ∈ T, e S x + (∑ S ∈ T, (g S x - m) ^ 2) / t) / 2 := by
            rw [← Finset.sum_div]
            congr 1
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
            congr 1
            exact Finset.sum_congr rfl fun S _ => by ring
        _ = (t * φ x + (∑ S ∈ T, (g S x - m) ^ 2) / t) / 2 := by rw [he_sum x, mul_one]
    linarith
  -- integrate
  have hrhs_int : Integrable (fun x => (f x - ∑ S ∈ T, e S x * g S x) + m * φ x +
      (t * φ x + (∑ S ∈ T, (g S x - m) ^ 2) / t) / 2) P₀ := by
    refine ((hf_int.sub hG_int).add (hφ_int.const_mul m)).add ?_
    exact ((hφ_int.const_mul t).add (hR_int.div_const t)).div_const 2
  have hmono := integral_mono hφf_int hrhs_int hpt
  have hR : ∫ x, ∑ S ∈ T, (g S x - m) ^ 2 ∂P₀ ≤ (T.card : ℝ) * V := by
    rw [integral_finsetSum _ hsq_int]
    calc ∑ S ∈ T, ∫ x, (g S x - m) ^ 2 ∂P₀ ≤ ∑ _S ∈ T, V := Finset.sum_le_sum hV
      _ = (T.card : ℝ) * V := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcalc : ∫ x, ((f x - ∑ S ∈ T, e S x * g S x) + m * φ x +
      (t * φ x + (∑ S ∈ T, (g S x - m) ^ 2) / t) / 2) ∂P₀ =
      (1 - m) + m * ∫ x, φ x ∂P₀ +
        (t * ∫ x, φ x ∂P₀ + (∫ x, ∑ S ∈ T, (g S x - m) ^ 2 ∂P₀) / t) / 2 := by
    have hIA : ∫ x, (f x - ∑ S ∈ T, e S x * g S x) ∂P₀ = 1 - m := by
      rw [integral_sub hf_int hG_int, hf1, hm]
    have hIB : ∫ x, m * φ x ∂P₀ = m * ∫ x, φ x ∂P₀ := integral_const_mul _ _
    have hIC : ∫ x, (t * φ x + (∑ S ∈ T, (g S x - m) ^ 2) / t) / 2 ∂P₀ =
        (t * ∫ x, φ x ∂P₀ + (∫ x, ∑ S ∈ T, (g S x - m) ^ 2 ∂P₀) / t) / 2 := by
      rw [integral_div, integral_add (hφ_int.const_mul t) (hR_int.div_const t), integral_const_mul,
        integral_div]
    have hA_int : Integrable (fun x => f x - ∑ S ∈ T, e S x * g S x) P₀ := hf_int.sub hG_int
    have hB_int : Integrable (fun x => m * φ x) P₀ := hφ_int.const_mul m
    have hC_int : Integrable (fun x => (t * φ x + (∑ S ∈ T, (g S x - m) ^ 2) / t) / 2) P₀ :=
      ((hφ_int.const_mul t).add (hR_int.div_const t)).div_const 2
    have hAB_int : Integrable (fun x => (f x - ∑ S ∈ T, e S x * g S x) + m * φ x) P₀ :=
      hA_int.add hB_int
    rw [integral_add hAB_int hC_int, integral_add hA_int hB_int, hIA, hIB, hIC]
  rw [hcalc] at hmono
  have hφ_nn : 0 ≤ ∫ x, φ x ∂P₀ := integral_nonneg hφ0
  have hRt : (∫ x, ∑ S ∈ T, (g S x - m) ^ 2 ∂P₀) / t ≤ (T.card : ℝ) * V / t :=
    div_le_div_of_nonneg_right hR ht.le
  linarith [mul_le_mul_of_nonneg_left hlevel hm0, mul_le_mul_of_nonneg_left hlevel ht.le]

theorem adaptive_design_power_le_sqrt
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {ι : Type*} (T : Finset ι)
    {f : X → ℝ} (hf_int : Integrable f P₀) (hf1 : ∫ x, f x ∂P₀ = 1)
    {e g : ι → X → ℝ}
    (he_meas : ∀ S ∈ T, Measurable (e S)) (he0 : ∀ S ∈ T, ∀ x, 0 ≤ e S x)
    (he1 : ∀ S ∈ T, ∀ x, e S x ≤ 1) (he_sum : ∀ x, ∑ S ∈ T, e S x = 1)
    (hg_meas : ∀ S ∈ T, Measurable (g S)) (hg0 : ∀ S ∈ T, ∀ x, 0 ≤ g S x)
    (hg_sq : ∀ S ∈ T, Integrable (fun x => g S x ^ 2) P₀)
    (hg_le : ∀ x, ∑ S ∈ T, e S x * g S x ≤ f x)
    {m V : ℝ} (hm : ∫ x, ∑ S ∈ T, e S x * g S x ∂P₀ = m) (hm0 : 0 ≤ m)
    (hV : ∀ S ∈ T, ∫ x, (g S x - m) ^ 2 ∂P₀ ≤ V)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {α : ℝ} (hα : 0 < α) (hlevel : ∫ x, φ x ∂P₀ ≤ α) (hVpos : 0 < (T.card : ℝ) * V) :
    ∫ x, φ x * f x ∂P₀ ≤ (1 - m) + α * m + Real.sqrt ((T.card : ℝ) * α * V) := by
  set K := (T.card : ℝ) * V with hK_def
  have hs : 0 < Real.sqrt (K / α) := Real.sqrt_pos.2 (div_pos hVpos hα)
  have h := adaptive_design_power_le T hf_int hf1 he_meas he0 he1 he_sum hg_meas hg0 hg_sq hg_le
    hm hm0 hV hφ_meas hφ0 hφ1 hlevel hs
  refine h.trans (le_of_eq ?_)
  set q := Real.sqrt ((T.card : ℝ) * α * V) with hq_def
  set s := Real.sqrt (K / α) with hs_def
  have hs2 : s ^ 2 = K / α := Real.sq_sqrt (div_pos hVpos hα).le
  have hnn : 0 ≤ (T.card : ℝ) * α * V := by
    have h := mul_pos hVpos hα
    have he : (T.card : ℝ) * α * V = (T.card : ℝ) * V * α := by ring
    linarith
  have hq2 : q ^ 2 = K * α := by
    rw [hq_def, Real.sq_sqrt hnn, hK_def]; ring
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hs0 : 0 < s := hs
  have h1 : s * α = q := by
    have hsq : (s * α) ^ 2 = q ^ 2 := by
      rw [mul_pow, hs2, hq2]; field_simp
    have hsa : 0 ≤ s * α := by positivity
    nlinarith [sq_nonneg (s * α - q), sq_nonneg (s * α + q)]
  have hKs : K = s ^ 2 * α := by rw [hs2]; field_simp
  have h2 : K / s = q := by
    rw [← h1, hKs]; field_simp
  show (1 - m) + α * m + (s * α + K / s) / 2 = (1 - m) + α * m + q
  rw [h1, h2]; ring

/-! ### Theorem G: clamped box count of gapped sample sets -/

theorem clamped_count_ge_max {b1 b2 b3 x y : ℝ} (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max b1 (max (b1 * b2 * x) (b1 * b2 * b3 * (x * y))) ≤
      b1 * max 1 (b2 * x) * max 1 (b3 * y) := by
  have m1 : (1 : ℝ) ≤ max 1 (b2 * x) := le_max_left _ _
  have m2 : (1 : ℝ) ≤ max 1 (b3 * y) := le_max_left _ _
  have m1' : b2 * x ≤ max 1 (b2 * x) := le_max_right _ _
  have m2' : b3 * y ≤ max 1 (b3 * y) := le_max_right _ _
  have hb2x : 0 ≤ b2 * x := mul_nonneg h2 hx
  have hb3y : 0 ≤ b3 * y := mul_nonneg h3 hy
  have hM1 : 0 ≤ max 1 (b2 * x) := le_trans zero_le_one m1
  have hM : 1 ≤ max 1 (b2 * x) * max 1 (b3 * y) := by nlinarith
  have hM' : b2 * x ≤ max 1 (b2 * x) * max 1 (b3 * y) := by nlinarith
  have hM'' : b2 * x * (b3 * y) ≤ max 1 (b2 * x) * max 1 (b3 * y) := mul_le_mul m1' m2' hb3y hM1
  refine max_le ?_ (max_le ?_ ?_)
  · nlinarith [mul_le_mul_of_nonneg_left hM h1]
  · nlinarith [mul_le_mul_of_nonneg_left hM' h1]
  · nlinarith [mul_le_mul_of_nonneg_left hM'' h1]

theorem clamped_count_eq_max {b1 b2 b3 x y : ℝ} (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hreg : b3 * y ≤ b2 * x) :
    b1 * max 1 (b2 * x) * max 1 (b3 * y) =
      max b1 (max (b1 * b2 * x) (b1 * b2 * b3 * (x * y))) := by
  refine le_antisymm ?_ (clamped_count_ge_max h1 h2 h3 hx hy)
  rcases le_total (b2 * x) 1 with hA | hA
  · have hB : b3 * y ≤ 1 := hreg.trans hA
    rw [max_eq_left hA, max_eq_left hB]
    calc b1 * 1 * 1 = b1 := by ring
      _ ≤ _ := le_max_left _ _
  · rw [max_eq_right hA]
    rcases le_total (b3 * y) 1 with hB | hB
    · rw [max_eq_left hB]
      calc b1 * (b2 * x) * 1 = b1 * b2 * x := by ring
        _ ≤ _ := le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [max_eq_right hB]
      calc b1 * (b2 * x) * (b3 * y) = b1 * b2 * b3 * (x * y) := by ring
        _ ≤ _ := le_trans (le_max_right _ _) (le_max_right _ _)

theorem clamped_count_mono {P1 P2 P3 Q1 Q2 Q3 x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : P1 ≤ Q1) (h2 : P2 ≤ Q2) (h3 : P3 ≤ Q3) :
    max P1 (max (P2 * x) (P3 * (x * y))) ≤ max Q1 (max (Q2 * x) (Q3 * (x * y))) :=
  max_le_max h1 (max_le_max (mul_le_mul_of_nonneg_right h2 hx)
    (mul_le_mul_of_nonneg_right h3 (mul_nonneg hx hy)))

/-- Theorem G: if the leading Gram products of a gapped set dominate those of the contiguous span
(`b1 ≤ c1`, `b1 b2 ≤ c1 c2`, `b1 b2 b3 ≤ c1 c2 c3`; `vandermonde_sq_sum_ge_contig` plus
Cauchy–Binet) and the contiguous span is in the physical regime `b3 y ≤ b2 x`, then the clamped
box count of the gapped set is at least that of the contiguous span, for every frequency. -/
theorem clamped_count_gapped_ge {b1 b2 b3 c1 c2 c3 x y : ℝ}
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hreg : b3 * y ≤ b2 * x)
    (hP1 : b1 ≤ c1) (hP2 : b1 * b2 ≤ c1 * c2) (hP3 : b1 * b2 * b3 ≤ c1 * c2 * c3) :
    b1 * max 1 (b2 * x) * max 1 (b3 * y) ≤ c1 * max 1 (c2 * x) * max 1 (c3 * y) := by
  rw [clamped_count_eq_max hb1 hb2 hb3 hx hy hreg]
  refine le_trans ?_ (clamped_count_ge_max hc1 hc2 hc3 hx hy)
  have := clamped_count_mono (P1 := b1) (P2 := b1 * b2) (P3 := b1 * b2 * b3)
    (Q1 := c1) (Q2 := c1 * c2) (Q3 := c1 * c2 * c3) hx hy hP1 hP2 hP3
  exact this

end GWCeiling
