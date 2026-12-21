-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.U4Adaptive

/-!
# Q10: Theorem P without the hypotheses `hstep` and `hE`

Canonical model of an adaptive algorithm with `n` reads :

* `ω : Fin n → ℝ` are the values read, i.i.d. `N(0,1)` under H0 (`μn n = Measure.pi (gaussianReal 0 1)`);
* `t ω k : P` is the position of read `k`; it may depend only on the values read before
 (`Adapted t`) and is measurable (`hm`); `P` is a finite set of positions;
* template `θ` (finite set `Θ`, weights `w θ`) has row `U θ p : Fin d → ℝ` at position `p`, and the
 transcript statistic is `tr U t θ ω = ∑_k ω_k U θ (t ω k)`;
* M1: along every path the rows of the read positions are orthonormal in total,
 `∑_k U θ (t ω k) ⊗ U θ (t ω k) = I` (more generally a fixed matrix `S θ`).

Results (no hypotheses besides the model and the regularity of `h`):

* `cf_tr` (P0/P5, Lemma A1 for adaptive designs): the characteristic function of `tr U t θ` is
 `exp(-sᵀ S s / 2)`, whatever the adaptive design; `law_tr`: hence its law is determined by `S`.
* `step_poincare` (P2 = the per-step Poincaré hypothesis `hstep` for the first read, conditioned on the past by the recursion):
 the variance over the fresh read of the conditional mean is at most the second moment of the
 conditional mean of `V_0`.
* `adaptive_poincare_core` (P1 + P2 + P3 for all steps, induction on the number of reads):
 `Var g ≤ E ∑_k V_k²`.
* `theoremP_variance` (Theorem P, variance form): `Var₀ g ≤ c · E|∇h(ζ)|²`, `ζ ~ N(0, I_d)`.
* `theoremP_power` (Theorem P, power form).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Complex Finset Filter
open scoped BigOperators

namespace GWCeiling.Q10

/-- Null law of `n` read values: i.i.d. standard normal. -/
abbrev μn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-! ### Generic helpers -/

lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  simpa [Real.norm_eq_abs] using h

lemma integral_sub_const_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (c : ℝ) :
    ∫ x, (f x - c) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - 2 * c * ∫ x, f x ∂μ + c ^ 2 := by
  have h1 : (fun x => (f x - c) ^ 2) = fun x => (f x ^ 2 - (2 * c) * f x) + c ^ 2 := by
    funext x; ring
  have hconst : ∫ _x, c ^ 2 ∂μ = c ^ 2 := by simp
  rw [h1, integral_add (f := fun x => f x ^ 2 - (2 * c) * f x) (g := fun _ => c ^ 2)
      (hf2.sub (hf.const_mul (2 * c))) (integrable_const _),
    integral_sub (f := fun x => f x ^ 2) (g := fun x => (2 * c) * f x) hf2 (hf.const_mul (2 * c)),
    integral_const_mul, hconst]

lemma sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [integral_sub_const_sq hf hf2] at h0
  nlinarith [h0]

lemma clm_eq_sum {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, smul_eq_mul]

/-- Splitting off the first read: `μn (n+1) = γ ⊗ μn n` via `Fin.cons`. -/
lemma cons_eq_symm {n : ℕ} (z : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z = Fin.cons z.1 z.2 := by
  first
  | (simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero'] <;> rfl)
  | (ext j; cases j using Fin.cases <;>
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv])
  | (simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
      Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq] <;> rfl)

lemma integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (F : (Fin (n + 1) → ℝ) → E) (hF : Integrable F (μn (n + 1))) :
    Integrable (fun z : ℝ × (Fin n → ℝ) => F (Fin.cons z.1 z.2))
        ((gaussianReal 0 1).prod (μn n)) ∧
      ∫ ω, F ω ∂(μn (n + 1)) = ∫ y, ∫ ω', F (Fin.cons y ω') ∂(μn n) ∂(gaussianReal 0 1) := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).symm
  have hfun : (fun z : ℝ × (Fin n → ℝ) => F (Fin.cons z.1 z.2)) =
      F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm := by
    funext z; simp only [Function.comp, cons_eq_symm]
  have hI : Integrable (fun z : ℝ × (Fin n → ℝ) => F (Fin.cons z.1 z.2))
      ((gaussianReal 0 1).prod (μn n)) := by
    rw [hfun]; exact (e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  refine ⟨hI, ?_⟩
  calc ∫ ω, F ω ∂(μn (n + 1))
      = ∫ z, F (Fin.cons z.1 z.2) ∂((gaussianReal 0 1).prod (μn n)) := by
        rw [hfun]; exact (e.integral_comp' F).symm
    _ = ∫ y, ∫ ω', F (Fin.cons y ω') ∂(μn n) ∂(gaussianReal 0 1) := integral_prod _ hI

lemma measurable_cons {n : ℕ} (y : ℝ) :
    Measurable (fun ω' : Fin n → ℝ => (Fin.cons y ω' : Fin (n + 1) → ℝ)) := by
  rw [measurable_pi_iff]; intro j
  cases j using Fin.cases with
  | zero => simpa using (measurable_const : Measurable fun _ : Fin n → ℝ => y)
  | succ j => simpa using measurable_pi_apply j

/-! ### Adaptive designs -/

variable {Θ P : Type*} [Fintype Θ] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] {d : ℕ}

/-- The position of read `k` depends only on the values read before it. -/
def Adapted {n : ℕ} (t : (Fin n → ℝ) → Fin n → P) : Prop :=
  ∀ k : Fin n, ∀ ω ω' : Fin n → ℝ, (∀ j : Fin n, j < k → ω j = ω' j) → t ω k = t ω' k

/-- The continuation of the design after the first read returned `y`. -/
def tailD {n : ℕ} (t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P) (y : ℝ) :
    (Fin n → ℝ) → Fin n → P :=
  fun ω' k => t (Fin.cons y ω') k.succ

lemma Adapted.tail {n : ℕ} {t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P} (ht : Adapted t) (y : ℝ) :
    Adapted (tailD t y) := by
  intro k ω ω' h
  apply ht k.succ
  intro j hj
  cases j using Fin.cases with
  | zero => simp only [Fin.cons_zero]
  | succ j => simp only [Fin.cons_succ]; exact h j (Fin.succ_lt_succ_iff.mp hj)

lemma Adapted.first {n : ℕ} {t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P} (ht : Adapted t)
    (ω : Fin (n + 1) → ℝ) : t ω 0 = t 0 0 :=
  ht 0 ω 0 fun j hj => absurd hj (by simp)

lemma tail_meas {n : ℕ} {t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P}
    (hm : ∀ k, Measurable fun ω => t ω k) (y : ℝ) (k : Fin n) :
    Measurable fun ω' => tailD t y ω' k :=
  (hm k.succ).comp (measurable_cons y)

/-- Transcript statistic of template `θ`: `∑_k ω_k U θ (t ω k)`. -/
def tr (U : Θ → P → Fin d → ℝ) {n : ℕ} (t : (Fin n → ℝ) → Fin n → P) (θ : Θ)
    (ω : Fin n → ℝ) : Fin d → ℝ :=
  fun i => ∑ k, ω k * U θ (t ω k) i

lemma tr_cons (U : Θ → P → Fin d → ℝ) {n : ℕ} {t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P}
    (ht : Adapted t) (θ : Θ) (y : ℝ) (ω' : Fin n → ℝ) (i : Fin d) :
    tr U t θ (Fin.cons y ω') i = y * U θ (t 0 0) i + tr U (tailD t y) θ ω' i := by
  simp only [tr, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, tailD]
  rw [ht.first (Fin.cons y ω')]

lemma offset_cons (U : Θ → P → Fin d → ℝ) {n : ℕ} {t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P}
    (ht : Adapted t) (θ : Θ) (a : Fin d → ℝ) (y : ℝ) (ω' : Fin n → ℝ) :
    a + tr U t θ (Fin.cons y ω') = a + y • U θ (t 0 0) + tr U (tailD t y) θ ω' := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tr_cons U ht]
  ring

lemma cov_tail (U : Θ → P → Fin d → ℝ) {n : ℕ} {t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P}
    (ht : Adapted t) (θ : Θ) {S : Fin d → Fin d → ℝ}
    (hS : ∀ ω i j, ∑ k, U θ (t ω k) i * U θ (t ω k) j = S i j) (y : ℝ) (ω' : Fin n → ℝ)
    (i j : Fin d) :
    ∑ k, U θ (tailD t y ω' k) i * U θ (tailD t y ω' k) j =
      S i j - U θ (t 0 0) i * U θ (t 0 0) j := by
  have h := hS (Fin.cons y ω') i j
  rw [Fin.sum_univ_succ, ht.first (Fin.cons y ω')] at h
  simp only [tailD]
  linarith

lemma tr_meas (U : Θ → P → Fin d → ℝ) {n : ℕ} {t : (Fin n → ℝ) → Fin n → P}
    (hm : ∀ k, Measurable fun ω => t ω k) (θ : Θ) : Measurable (tr U t θ) := by
  rw [measurable_pi_iff]; intro i
  show Measurable fun ω => ∑ k, ω k * U θ (t ω k) i
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_pi_apply k).mul ((Measurable.of_discrete (f := fun p => U θ p i)).comp (hm k))

/-! ### P0 / P5: the transcript statistic is `N(0, S)` for every adaptive design -/

lemma quad_sub {d : ℕ} (s u : Fin d → ℝ) (S : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, s i * (S i j - u i * u j) * s j =
      ∑ i, ∑ j, s i * S i j * s j - (∑ i, u i * s i) ^ 2 := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma charFun_std_real (r : ℝ) :
    ∫ y, cexp (((y * r : ℝ) : ℂ) * I) ∂(gaussianReal 0 1) = cexp (-(((r ^ 2 : ℝ) : ℂ) / 2)) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) r
  rw [charFun_apply_real] at h
  calc ∫ y, cexp (((y * r : ℝ) : ℂ) * I) ∂(gaussianReal 0 1)
      = ∫ y, cexp ((r : ℂ) * (y : ℂ) * I) ∂(gaussianReal 0 1) := by
        congr 1; funext y; push_cast; congr 1; ring
    _ = cexp (-(((r ^ 2 : ℝ) : ℂ) / 2)) := by
        rw [h]; congr 1; push_cast; ring

theorem cf_tr (U : Θ → P → Fin d → ℝ) (θ : Θ) :
    ∀ (n : ℕ) (t : (Fin n → ℝ) → Fin n → P), Adapted t → (∀ k, Measurable fun ω => t ω k) →
    ∀ (S : Fin d → Fin d → ℝ), (∀ ω i j, ∑ k, U θ (t ω k) i * U θ (t ω k) j = S i j) →
    ∀ s : Fin d → ℝ,
      ∫ ω, cexp (((∑ i, tr U t θ ω i * s i : ℝ) : ℂ) * I) ∂(μn n) =
        cexp (-(((∑ i, ∑ j, s i * S i j * s j : ℝ) : ℂ) / 2))
  | 0, t, _, _, S, hS, s => by
      have hS0 : ∀ i j, S i j = 0 := fun i j => by rw [← hS 0 i j]; simp
      have htr : ∀ ω i, tr U t θ ω i = 0 := fun ω i => by simp [tr]
      simp [htr, hS0]
  | n + 1, t, ht, hm, S, hS, s => by
      have hsplit : ∀ (y : ℝ) (ω' : Fin n → ℝ), (∑ i, tr U t θ (Fin.cons y ω') i * s i) =
          y * (∑ i, U θ (t 0 0) i * s i) + ∑ i, tr U (tailD t y) θ ω' i * s i := by
        intro y ω'
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tr_cons U ht]; ring
      have key : ∀ y : ℝ,
          ∫ ω', cexp (((∑ i, tr U t θ (Fin.cons y ω') i * s i : ℝ) : ℂ) * I) ∂(μn n) =
            cexp (((y * ∑ i, U θ (t 0 0) i * s i : ℝ) : ℂ) * I) *
              cexp (-(((∑ i, ∑ j, s i * (S i j - U θ (t 0 0) i * U θ (t 0 0) j) * s j : ℝ) : ℂ)
                / 2)) := by
        intro y
        calc ∫ ω', cexp (((∑ i, tr U t θ (Fin.cons y ω') i * s i : ℝ) : ℂ) * I) ∂(μn n)
            = ∫ ω', cexp (((y * ∑ i, U θ (t 0 0) i * s i : ℝ) : ℂ) * I) *
                cexp (((∑ i, tr U (tailD t y) θ ω' i * s i : ℝ) : ℂ) * I) ∂(μn n) := by
              congr 1; funext ω'
              rw [hsplit y ω', Complex.ofReal_add, add_mul, Complex.exp_add]
          _ = cexp (((y * ∑ i, U θ (t 0 0) i * s i : ℝ) : ℂ) * I) *
                ∫ ω', cexp (((∑ i, tr U (tailD t y) θ ω' i * s i : ℝ) : ℂ) * I) ∂(μn n) :=
              integral_const_mul _ _
          _ = _ := by
              rw [cf_tr U θ n (tailD t y) (ht.tail y) (fun k => tail_meas hm y k)
                (fun i j => S i j - U θ (t 0 0) i * U θ (t 0 0) j)
                (fun ω' i j => cov_tail U ht θ hS y ω' i j) s]
      have hmeas : Measurable fun ω : Fin (n + 1) → ℝ => ∑ i, tr U t θ ω i * s i :=
        Finset.measurable_sum _ fun i _ =>
          ((measurable_pi_apply i).comp (tr_meas U hm θ)).mul_const _
      have hint : Integrable (fun ω => cexp (((∑ i, tr U t θ ω i * s i : ℝ) : ℂ) * I))
          (μn (n + 1)) :=
        Integrable.of_bound
          ((Complex.measurable_ofReal.comp hmeas).mul_const I).cexp.aestronglyMeasurable 1
          (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
      rw [(integral_split _ hint).2]
      simp_rw [key]
      rw [integral_mul_const, charFun_std_real, ← Complex.exp_add, quad_sub]
      congr 1
      push_cast
      ring

/-- Two finite measures on `ℝ^d` with the same characteristic function are equal. -/
lemma ext_cf {ν₁ ν₂ : Measure (Fin d → ℝ)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ s : Fin d → ℝ, ∫ x, cexp (((∑ i, x i * s i : ℝ) : ℂ) * I) ∂ν₁ =
      ∫ x, cexp (((∑ i, x i * s i : ℝ) : ℂ) * I) ∂ν₂) : ν₁ = ν₂ := by
  apply Measure.ext_of_charFunDual
  funext L
  simp only [charFunDual_apply]
  calc ∫ x, cexp ((L x : ℂ) * I) ∂ν₁
      = ∫ x, cexp (((∑ i, x i * L (Pi.single i 1) : ℝ) : ℂ) * I) ∂ν₁ := by
        congr 1; funext x; rw [clm_eq_sum L x]
    _ = ∫ x, cexp (((∑ i, x i * L (Pi.single i 1) : ℝ) : ℂ) * I) ∂ν₂ := h _
    _ = ∫ x, cexp ((L x : ℂ) * I) ∂ν₂ := by
        congr 1; funext x; rw [clm_eq_sum L x]

lemma cont_cexp_lin (s : Fin d → ℝ) :
    Continuous fun x : Fin d → ℝ => cexp (((∑ i, x i * s i : ℝ) : ℂ) * I) := by
  fun_prop

/-- Lemma A1 for adaptive designs: the law of the transcript statistic is the measure with
characteristic function `exp(-sᵀ S s/2)`, for every adaptive design. -/
theorem law_tr (U : Θ → P → Fin d → ℝ) (θ : Θ) {n : ℕ} {t : (Fin n → ℝ) → Fin n → P}
    (ht : Adapted t) (hm : ∀ k, Measurable fun ω => t ω k) {S : Fin d → Fin d → ℝ}
    (hS : ∀ ω i j, ∑ k, U θ (t ω k) i * U θ (t ω k) j = S i j)
    (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν]
    (hν : ∀ s : Fin d → ℝ, ∫ x, cexp (((∑ i, x i * s i : ℝ) : ℂ) * I) ∂ν =
      cexp (-(((∑ i, ∑ j, s i * S i j * s j : ℝ) : ℂ) / 2))) :
    (μn n).map (tr U t θ) = ν := by
  apply ext_cf
  intro s
  rw [integral_map (tr_meas U hm θ).aemeasurable (cont_cexp_lin s).aestronglyMeasurable,
    hν s]
  exact cf_tr U θ n t ht hm S hS s

/-- The characteristic function of `N(0, I_d)` (as the product measure). -/
lemma cf_std (s : Fin d → ℝ) :
    ∫ x, cexp (((∑ i, x i * s i : ℝ) : ℂ) * I) ∂(μn d) =
      cexp (-(((∑ i, ∑ j, s i * (if i = j then (1 : ℝ) else 0) * s j : ℝ) : ℂ) / 2)) := by
  have h1 : ∀ x : Fin d → ℝ, cexp (((∑ i, x i * s i : ℝ) : ℂ) * I) =
      ∏ i, cexp (((x i * s i : ℝ) : ℂ) * I) := by
    intro x; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (f := fun i (y : ℝ) => cexp (((y * s i : ℝ) : ℂ) * I))]
  simp_rw [charFun_std_real]
  rw [← Complex.exp_sum]
  congr 1
  have hq : (∑ i, ∑ j, s i * (if i = j then (1 : ℝ) else 0) * s j) = ∑ i, s i ^ 2 := by
    simp [mul_ite, ite_mul, sq]
  rw [hq]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]

/-! ### Regularity class of `h` -/

/-- Gradient of `h : ℝ^d → ℝ`. -/
def grad (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ := fun i => fderiv ℝ h x (Pi.single i 1)

/-- `h` is `C¹`, bounded, with bounded gradient. -/
structure Reg (h : (Fin d → ℝ) → ℝ) (Bh Bd : ℝ) : Prop where
  smooth : ContDiff ℝ 1 h
  bdd : ∀ x, |h x| ≤ Bh
  gbdd : ∀ x i, |grad h x i| ≤ Bd

variable (w : Θ → ℝ) (U : Θ → P → Fin d → ℝ) {h : (Fin d → ℝ) → ℝ} {Bh Bd : ℝ}

lemma Reg.cont (hR : Reg h Bh Bd) : Continuous h := hR.smooth.continuous

lemma Reg.grad_cont (hR : Reg h Bh Bd) (i : Fin d) : Continuous fun x => grad h x i :=
  (hR.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma Reg.hasDerivAt_line (hR : Reg h Bh Bd) (a v x : Fin d → ℝ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => h (a + y • v + x)) (∑ i, v i * grad h (a + y • v + x) i) y := by
  have hin : HasDerivAt (fun y : ℝ => a + y • v + x) v y := by
    simpa using (((hasDerivAt_id y).smul_const v).const_add a).add_const x
  have hd := ((hR.smooth.differentiable one_ne_zero) (a + y • v + x)).hasFDerivAt.comp_hasDerivAt
    y hin
  rw [clm_eq_sum] at hd
  exact hd

lemma Reg.cont_line (hR : Reg h Bh Bd) (a v : Fin d → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    Continuous fun y : ℝ => grad h (a + y • v + x) i :=
  (hR.grad_cont i).comp (by fun_prop)

/-! ### The template-averaged statistic and the read-direction derivatives -/

variable (h)

/-- `g = ∑_θ w_θ h(a_θ + X_θ)`. -/
def gfun {n : ℕ} (t : (Fin n → ℝ) → Fin n → P) (a : Θ → Fin d → ℝ) (ω : Fin n → ℝ) : ℝ :=
  ∑ θ, w θ * h (a θ + tr U t θ ω)

/-- `V_k = ∑_θ w_θ ⟨U_θ(t_k), ∇h(a_θ + X_θ)⟩` (derivative of `g` along read `k`, design frozen). -/
def Vfun {n : ℕ} (t : (Fin n → ℝ) → Fin n → P) (a : Θ → Fin d → ℝ) (k : Fin n)
    (ω : Fin n → ℝ) : ℝ :=
  ∑ θ, w θ * ∑ i, U θ (t ω k) i * grad h (a θ + tr U t θ ω) i

/-- Offsets after the first read returned `y`. -/
def tailA {n : ℕ} (t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P) (a : Θ → Fin d → ℝ) (y : ℝ) :
    Θ → Fin d → ℝ :=
  fun θ => a θ + y • U θ (t 0 0)

/-- Law of the continuation statistic (it does not depend on the first value, `law_tr`). -/
abbrev lawT {n : ℕ} (t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P) (θ : Θ) : Measure (Fin d → ℝ) :=
  (μn n).map (tr U (tailD t 0) θ)

/-- Conditional mean of `g` given the first read `y`. -/
def mfun {n : ℕ} (t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P) (a : Θ → Fin d → ℝ) (y : ℝ) : ℝ :=
  ∫ ω', gfun w U h (tailD t y) (tailA U t a y) ω' ∂(μn n)

/-- Its derivative (heat-flow form). -/
def m'fun {n : ℕ} (t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P) (a : Θ → Fin d → ℝ) (y : ℝ) : ℝ :=
  ∑ θ, w θ * ∫ x, ∑ i, U θ (t 0 0) i * grad h (a θ + y • U θ (t 0 0) + x) i ∂(lawT U t θ)

/-- A crude bound on all entries of `U`. -/
def Ub : ℝ := ∑ θ, ∑ p, ∑ i, |U θ p i|

/-- A bound on all `V_k`. -/
def BV (Bd : ℝ) : ℝ := ∑ θ, |w θ| * ∑ _i : Fin d, Ub U * Bd

variable {w U h}

lemma gfun_meas (hR : Reg h Bh Bd) {n : ℕ} {t : (Fin n → ℝ) → Fin n → P}
    (hm : ∀ k, Measurable fun ω => t ω k) (a : Θ → Fin d → ℝ) : Measurable (gfun w U h t a) := by
  show Measurable fun ω => ∑ θ, w θ * h (a θ + tr U t θ ω)
  exact Finset.measurable_sum _ fun θ _ =>
    measurable_const.mul (hR.cont.measurable.comp (measurable_const.add (tr_meas U hm θ)))

lemma Vfun_meas (hR : Reg h Bh Bd) {n : ℕ} {t : (Fin n → ℝ) → Fin n → P}
    (hm : ∀ k, Measurable fun ω => t ω k) (a : Θ → Fin d → ℝ) (k : Fin n) :
    Measurable (Vfun w U h t a k) := by
  show Measurable fun ω => ∑ θ, w θ * ∑ i, U θ (t ω k) i * grad h (a θ + tr U t θ ω) i
  refine Finset.measurable_sum _ fun θ _ => ?_
  have hi : Measurable fun ω => ∑ i, U θ (t ω k) i * grad h (a θ + tr U t θ ω) i :=
    Finset.measurable_sum _ fun i _ =>
      ((Measurable.of_discrete (f := fun p => U θ p i)).comp (hm k)).mul
        ((hR.grad_cont i).measurable.comp (measurable_const.add (tr_meas U hm θ)))
  exact measurable_const.mul hi

lemma gfun_bdd (hR : Reg h Bh Bd) {n : ℕ} (t : (Fin n → ℝ) → Fin n → P) (a : Θ → Fin d → ℝ)
    (ω : Fin n → ℝ) : |gfun w U h t a ω| ≤ ∑ θ, |w θ| * Bh := by
  unfold gfun
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun θ _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hR.bdd _) (abs_nonneg _)

lemma Ub_nonneg : 0 ≤ Ub U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_le_Ub (θ : Θ) (p : P) (i : Fin d) : |U θ p i| ≤ Ub U := by
  have h1 : |U θ p i| ≤ ∑ i', |U θ p i'| :=
    Finset.single_le_sum (f := fun i' => |U θ p i'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ i', |U θ p i'| ≤ ∑ p', ∑ i', |U θ p' i'| :=
    Finset.single_le_sum (f := fun p' => ∑ i', |U θ p' i'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
  have h3 : ∑ p', ∑ i', |U θ p' i'| ≤ Ub U :=
    Finset.single_le_sum (f := fun θ' => ∑ p', ∑ i', |U θ' p' i'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ θ)
  linarith

lemma Vfun_bdd (hR : Reg h Bh Bd) {n : ℕ} (t : (Fin n → ℝ) → Fin n → P) (a : Θ → Fin d → ℝ)
    (k : Fin n) (ω : Fin n → ℝ) : |Vfun w U h t a k ω| ≤ BV w U Bd := by
  unfold Vfun BV
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun θ _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_le_Ub θ _ i) (hR.gbdd _ i) (abs_nonneg _) (Ub_nonneg)

end GWCeiling.Q10
