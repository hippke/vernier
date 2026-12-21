-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.Q10Adaptive
import GWCeiling.Q10Poincare1D

/-!
# Q10: Theorem P with `hstep` and `hE` proved

See `Q10Adaptive.lean` for the model. Main results:

* `step_poincare`: per-step Gaussian Poincaré inequality with the heat-flow gradient identity
 (the per-step Poincaré hypothesis `hstep`, for the first read; the recursion in `adaptive_poincare_core` conditions on the past).
* `adaptive_poincare_core`: `Var g ≤ E ∑_k V_k²` for every adaptive design (induction on reads).
* `theoremP_variance`: `Var₀ g ≤ c · E|∇h(ζ)|²` (hypotheses: model M1/M2 and `Reg h`).
* `theoremP_mean`: `E₀ g = E h(ζ)` (design invariance).
* `theoremP_power`: the level-α power bound of Theorem P.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Complex Finset Filter
open scoped BigOperators

namespace GWCeiling.Q10

variable {Θ P : Type*} [Fintype Θ] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
  {d : ℕ} {w : Θ → ℝ} {U : Θ → P → Fin d → ℝ} {h : (Fin d → ℝ) → ℝ} {Bh Bd : ℝ}

lemma abs_sq_le {x B : ℝ} (hx : |x| ≤ B) : |x ^ 2| ≤ B ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg x)]
  have h0 := abs_nonneg x
  nlinarith [sq_abs x]

lemma abs_sum_grad_le (hR : Reg h Bh Bd) (u z : Fin d → ℝ) :
    |∑ i, u i * grad h z i| ≤ ∑ i, |u i| * Bd :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR.gbdd z i) (abs_nonneg _))

lemma int_grad_sq (hR : Reg h Bh Bd) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ} (hX : Measurable X) :
    Integrable (fun ω => ∑ i, grad h (X ω) i ^ 2) μ :=
  integrable_finsetSum _ fun i _ => integrable_of_abs_le
    (((hR.grad_cont i).measurable.comp hX).pow_const 2) (Bd ^ 2) fun ω => abs_sq_le (hR.gbdd _ i)

/-! ### One read: the conditional mean given the first value -/

section OneStep

variable {n : ℕ} {t : (Fin (n + 1) → ℝ) → Fin (n + 1) → P}

lemma gfun_cons (ht : Adapted t) (a : Θ → Fin d → ℝ) (y : ℝ) (ω' : Fin n → ℝ) :
    gfun w U h t a (Fin.cons y ω') = gfun w U h (tailD t y) (tailA U t a y) ω' := by
  show ∑ θ, w θ * h (a θ + tr U t θ (Fin.cons y ω')) =
    ∑ θ, w θ * h (a θ + y • U θ (t 0 0) + tr U (tailD t y) θ ω')
  simp only [offset_cons U ht]

lemma Vfun_cons_succ (ht : Adapted t) (a : Θ → Fin d → ℝ) (y : ℝ) (ω' : Fin n → ℝ) (k : Fin n) :
    Vfun w U h t a k.succ (Fin.cons y ω') = Vfun w U h (tailD t y) (tailA U t a y) k ω' := by
  show ∑ θ, w θ * ∑ i, U θ (t (Fin.cons y ω') k.succ) i *
      grad h (a θ + tr U t θ (Fin.cons y ω')) i =
    ∑ θ, w θ * ∑ i, U θ (t (Fin.cons y ω') k.succ) i *
      grad h (a θ + y • U θ (t 0 0) + tr U (tailD t y) θ ω') i
  simp only [offset_cons U ht]

lemma Vfun_cons_zero (ht : Adapted t) (a : Θ → Fin d → ℝ) (y : ℝ) (ω' : Fin n → ℝ) :
    Vfun w U h t a 0 (Fin.cons y ω') =
      ∑ θ, w θ * ∑ i, U θ (t 0 0) i * grad h (a θ + y • U θ (t 0 0) + tr U (tailD t y) θ ω') i := by
  show ∑ θ, w θ * ∑ i, U θ (t (Fin.cons y ω') 0) i *
      grad h (a θ + tr U t θ (Fin.cons y ω')) i = _
  rw [ht.first (Fin.cons y ω')]
  simp only [offset_cons U ht]

/-- Transport through the law of the continuation statistic: it does not depend on `y` (P0). -/
lemma integral_tail_tr (ht : Adapted t) (hm : ∀ k, Measurable fun ω => t ω k)
    {S : Θ → Fin d → Fin d → ℝ} (hS : ∀ θ ω i j, ∑ k, U θ (t ω k) i * U θ (t ω k) j = S θ i j)
    (θ : Θ) (y : ℝ) (F : (Fin d → ℝ) → ℝ) (hF : Continuous F) :
    ∫ ω', F (tr U (tailD t y) θ ω') ∂(μn n) = ∫ x, F x ∂(lawT U t θ) := by
  have hlaw : (μn n).map (tr U (tailD t y) θ) = lawT U t θ := by
    refine law_tr U θ (ht.tail y) (tail_meas hm y)
      (S := fun i j => S θ i j - U θ (t 0 0) i * U θ (t 0 0) j)
      (fun ω' i j => cov_tail U ht θ (hS θ) y ω' i j) (lawT U t θ) fun s => ?_
    rw [integral_map (tr_meas U (tail_meas hm 0) θ).aemeasurable
      (cont_cexp_lin s).aestronglyMeasurable]
    exact cf_tr U θ n (tailD t 0) (ht.tail 0) (tail_meas hm 0) _
      (fun ω' i j => cov_tail U ht θ (hS θ) 0 ω' i j) s
  rw [← hlaw, integral_map (tr_meas U (tail_meas hm y) θ).aemeasurable hF.aestronglyMeasurable]

variable (hR : Reg h Bh Bd) (ht : Adapted t) (hm : ∀ k, Measurable fun ω => t ω k)
  {S : Θ → Fin d → Fin d → ℝ} (hS : ∀ θ ω i j, ∑ k, U θ (t ω k) i * U θ (t ω k) j = S θ i j)
  (a : Θ → Fin d → ℝ)
include hR ht hm hS

lemma mfun_eq (y : ℝ) :
    mfun w U h t a y = ∑ θ, w θ * ∫ x, h (a θ + y • U θ (t 0 0) + x) ∂(lawT U t θ) := by
  have hint : ∀ θ ∈ (Finset.univ : Finset Θ), Integrable
      (fun ω' => w θ * h (a θ + y • U θ (t 0 0) + tr U (tailD t y) θ ω')) (μn n) :=
    fun θ _ => integrable_of_abs_le (measurable_const.mul (hR.cont.measurable.comp
      (measurable_const.add (tr_meas U (tail_meas hm y) θ)))) (|w θ| * Bh) fun ω' => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR.bdd _) (abs_nonneg _)
  show ∫ ω', ∑ θ, w θ * h (a θ + y • U θ (t 0 0) + tr U (tailD t y) θ ω') ∂(μn n) = _
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [integral_const_mul]
  congr 1
  exact integral_tail_tr ht hm hS θ y (fun x => h (a θ + y • U θ (t 0 0) + x))
    (hR.cont.comp (continuous_const.add continuous_id))

lemma Wint_eq (y : ℝ) :
    ∫ ω', Vfun w U h t a 0 (Fin.cons y ω') ∂(μn n) = m'fun w U h t a y := by
  have hint : ∀ θ ∈ (Finset.univ : Finset Θ), Integrable (fun ω' => w θ * ∑ i, U θ (t 0 0) i *
      grad h (a θ + y • U θ (t 0 0) + tr U (tailD t y) θ ω') i) (μn n) :=
    fun θ _ => by
      have hi : Measurable fun ω' => ∑ i, U θ (t 0 0) i *
          grad h (a θ + y • U θ (t 0 0) + tr U (tailD t y) θ ω') i :=
        Finset.measurable_sum _ fun i _ => measurable_const.mul ((hR.grad_cont i).measurable.comp
          (measurable_const.add (tr_meas U (tail_meas hm y) θ)))
      exact integrable_of_abs_le (measurable_const.mul hi)
        (|w θ| * ∑ i, |U θ (t 0 0) i| * Bd) fun ω' => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sum_grad_le hR _ _) (abs_nonneg _)
  rw [integral_congr_ae (Filter.Eventually.of_forall (Vfun_cons_zero ht a y))]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [integral_const_mul]
  congr 1
  exact integral_tail_tr ht hm hS θ y
    (fun x => ∑ i, U θ (t 0 0) i * grad h (a θ + y • U θ (t 0 0) + x) i)
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((hR.grad_cont i).comp (continuous_const.add continuous_id)))

omit ht hm hS in
lemma mfun_hasDerivAt_aux (y : ℝ) :
    HasDerivAt (fun y => ∑ θ, w θ * ∫ x, h (a θ + y • U θ (t 0 0) + x) ∂(lawT U t θ))
      (m'fun w U h t a y) y := by
  show HasDerivAt _ (∑ θ, w θ * ∫ x, ∑ i, U θ (t 0 0) i *
      grad h (a θ + y • U θ (t 0 0) + x) i ∂(lawT U t θ)) y
  refine HasDerivAt.fun_sum fun θ _ => HasDerivAt.const_mul (w θ) ?_
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := lawT U t θ) (s := Set.univ)
    (F := fun y x => h (a θ + y • U θ (t 0 0) + x))
    (F' := fun y x => ∑ i, U θ (t 0 0) i * grad h (a θ + y • U θ (t 0 0) + x) i)
    (bound := fun _ => ∑ i, |U θ (t 0 0) i| * Bd) Filter.univ_mem ?_ ?_ ?_ ?_
    (integrable_const _) ?_).2
  · exact Filter.Eventually.of_forall fun y' =>
      (hR.cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · exact integrable_of_abs_le (hR.cont.comp (continuous_const.add continuous_id)).measurable Bh
      fun x => hR.bdd _
  · exact (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((hR.grad_cont i).comp (continuous_const.add continuous_id))).aestronglyMeasurable
  · exact ae_of_all _ fun x y' _ => by rw [Real.norm_eq_abs]; exact abs_sum_grad_le hR _ _
  · exact ae_of_all _ fun x y' _ => hR.hasDerivAt_line (a θ) (U θ (t 0 0)) x y'

lemma mfun_hasDerivAt (y : ℝ) : HasDerivAt (mfun w U h t a) (m'fun w U h t a y) y := by
  have hfe : mfun w U h t a =
      fun y => ∑ θ, w θ * ∫ x, h (a θ + y • U θ (t 0 0) + x) ∂(lawT U t θ) :=
    funext (mfun_eq (w := w) hR ht hm hS a)
  rw [hfe]
  exact mfun_hasDerivAt_aux (w := w) hR a y

omit ht hm hS in
lemma m'fun_cont : Continuous (m'fun w U h t a) := by
  show Continuous fun y => ∑ θ, w θ * ∫ x, ∑ i, U θ (t 0 0) i *
      grad h (a θ + y • U θ (t 0 0) + x) i ∂(lawT U t θ)
  refine continuous_finsetSum _ fun θ _ => continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ => ∑ i, |U θ (t 0 0) i| * Bd)
    (fun y => ?_) (fun y => ae_of_all _ fun x => ?_) (integrable_const _) (ae_of_all _ fun x => ?_)
  · exact (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((hR.grad_cont i).comp (continuous_const.add continuous_id))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact abs_sum_grad_le hR _ _
  · exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (hR.cont_line (a θ) (U θ (t 0 0)) i x)

/-- **Per-step Gaussian Poincaré inequality with the heat-flow gradient identity** (the per-step Poincaré hypothesis `hstep`,
paper steps P0 + P2): the variance, over the fresh read `y ~ N(0,1)`, of the conditional mean
`E[g | y]` is at most the second moment of `E[V_0 | y]`. The future design is never
differentiated: by P0 (`law_tr`) the conditional mean is a Gaussian smoothing of `h`. -/
theorem step_poincare :
    ∫ y, (mfun w U h t a y - ∫ y', mfun w U h t a y' ∂(gaussianReal 0 1)) ^ 2 ∂(gaussianReal 0 1)
      ≤ ∫ y, (∫ ω', Vfun w U h t a 0 (Fin.cons y ω') ∂(μn n)) ^ 2 ∂(gaussianReal 0 1) := by
  have hd := mfun_hasDerivAt (w := w) hR ht hm hS a
  have hc' := m'fun_cont (w := w) (U := U) (t := t) hR a
  have hcont : Continuous (mfun w U h t a) :=
    continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have hmb : ∀ y, |mfun w U h t a y| ≤ ∑ θ, |w θ| * Bh := fun y =>
    abs_integral_le_of_abs_le _ fun ω' => gfun_bdd hR _ _ ω'
  have hm'b : ∀ y, |m'fun w U h t a y| ≤ BV w U Bd := fun y => by
    rw [← Wint_eq (w := w) hR ht hm hS a y]
    exact abs_integral_le_of_abs_le _ fun ω' => Vfun_bdd hR _ _ _ _
  have hP := gaussian_poincare_1d (f := mfun w U h t a) (f' := m'fun w U h t a) hd hc'
    (MemLp.of_bound hcont.aestronglyMeasurable _ (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hmb y))
    (integrable_of_abs_le (hc'.measurable.pow_const 2) (BV w U Bd ^ 2) fun y => abs_sq_le (hm'b y))
  simpa only [Wint_eq (w := w) hR ht hm hS a] using hP

end OneStep

/-! ### Adaptive Poincaré inequality: `Var g ≤ E ∑_k V_k²` -/

theorem adaptive_poincare_core (hR : Reg h Bh Bd) :
    ∀ (n : ℕ) (t : (Fin n → ℝ) → Fin n → P), Adapted t → (∀ k, Measurable fun ω => t ω k) →
    ∀ (S : Θ → Fin d → Fin d → ℝ), (∀ θ ω i j, ∑ k, U θ (t ω k) i * U θ (t ω k) j = S θ i j) →
    ∀ (a : Θ → Fin d → ℝ),
      ∫ ω, (gfun w U h t a ω - ∫ ω', gfun w U h t a ω' ∂(μn n)) ^ 2 ∂(μn n) ≤
        ∫ ω, ∑ k, Vfun w U h t a k ω ^ 2 ∂(μn n)
  | 0, t, _, _, _, _, a => by
      have hc : ∀ ω : Fin 0 → ℝ, gfun w U h t a ω = gfun w U h t a 0 := fun ω => by
        rw [Subsingleton.elim ω 0]
      have h1 : ∫ ω', gfun w U h t a ω' ∂(μn 0) = gfun w U h t a 0 := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hc)]; simp
      have h2 : (fun ω => (gfun w U h t a ω - ∫ ω', gfun w U h t a ω' ∂(μn 0)) ^ 2) =
          fun _ => (0 : ℝ) := by
        funext ω; rw [h1, hc ω]; ring
      rw [h2]; simp
  | n + 1, t, ht, hm, S, hS, a => by
      have hS' : ∀ y θ (ω' : Fin n → ℝ) i j,
          ∑ k, U θ (tailD t y ω' k) i * U θ (tailD t y ω' k) j =
            S θ i j - U θ (t 0 0) i * U θ (t 0 0) j :=
        fun y θ ω' i j => cov_tail U ht θ (hS θ) y ω' i j
      have hG_int : Integrable (gfun w U h t a) (μn (n + 1)) :=
        integrable_of_abs_le (gfun_meas hR hm a) _ (gfun_bdd hR t a)
      have hMm : ∫ ω, gfun w U h t a ω ∂(μn (n + 1)) =
          ∫ y, mfun w U h t a y ∂(gaussianReal 0 1) := by
        rw [(integral_split _ hG_int).2]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        exact integral_congr_ae (ae_of_all _ fun ω' => gfun_cons ht a y ω')
      obtain ⟨M, hMdef⟩ : ∃ M, M = ∫ ω, gfun w U h t a ω ∂(μn (n + 1)) := ⟨_, rfl⟩
      rw [← hMdef]
      have hA_int : Integrable (fun ω => (gfun w U h t a ω - M) ^ 2) (μn (n + 1)) :=
        integrable_of_abs_le (((gfun_meas hR hm a).sub_const M).pow_const 2)
          ((∑ θ, |w θ| * Bh + |M|) ^ 2) fun ω =>
            abs_sq_le ((abs_sub _ _).trans (add_le_add (gfun_bdd hR t a ω) le_rfl))
      have hB_int : Integrable (fun ω => ∑ k, Vfun w U h t a k ω ^ 2) (μn (n + 1)) :=
        integrable_finsetSum _ fun k _ => integrable_of_abs_le
          ((Vfun_meas hR hm a k).pow_const 2) _ fun ω => abs_sq_le (Vfun_bdd hR t a k ω)
      rw [(integral_split _ hA_int).2, (integral_split _ hB_int).2]
      -- pointwise in the first value `y`
      have hpt : ∀ y, ∫ ω', (gfun w U h t a (Fin.cons y ω') - M) ^ 2 ∂(μn n) ≤
          (∫ ω', ∑ k, Vfun w U h t a k (Fin.cons y ω') ^ 2 ∂(μn n))
            - (∫ ω', Vfun w U h t a 0 (Fin.cons y ω') ∂(μn n)) ^ 2
            + (mfun w U h t a y - M) ^ 2 := by
        intro y
        have hgm := gfun_meas hR (tail_meas hm y) (tailA U t a y) (w := w) (U := U) (h := h)
        have hgi : Integrable (gfun w U h (tailD t y) (tailA U t a y)) (μn n) :=
          integrable_of_abs_le hgm _ (gfun_bdd hR _ _)
        have hgi2 : Integrable (fun ω' => gfun w U h (tailD t y) (tailA U t a y) ω' ^ 2) (μn n) :=
          integrable_of_abs_le (hgm.pow_const 2) _ fun ω' => abs_sq_le (gfun_bdd hR _ _ ω')
        have hWm : Measurable fun ω' : Fin n → ℝ => Vfun w U h t a 0 (Fin.cons y ω') :=
          (Vfun_meas hR hm a 0).comp (measurable_cons y)
        have hWi : Integrable (fun ω' : Fin n → ℝ => Vfun w U h t a 0 (Fin.cons y ω')) (μn n) :=
          integrable_of_abs_le hWm _ fun ω' => Vfun_bdd hR t a 0 _
        have hWi2 : Integrable (fun ω' : Fin n → ℝ => Vfun w U h t a 0 (Fin.cons y ω') ^ 2)
            (μn n) :=
          integrable_of_abs_le (hWm.pow_const 2) _ fun ω' => abs_sq_le (Vfun_bdd hR t a 0 _)
        have hVi : Integrable
            (fun ω' => ∑ k, Vfun w U h (tailD t y) (tailA U t a y) k ω' ^ 2) (μn n) :=
          integrable_finsetSum _ fun k _ => integrable_of_abs_le
            ((Vfun_meas hR (tail_meas hm y) _ k).pow_const 2) _
            fun ω' => abs_sq_le (Vfun_bdd hR _ _ k ω')
        have eA : ∫ ω', (gfun w U h t a (Fin.cons y ω') - M) ^ 2 ∂(μn n) =
            ∫ ω', gfun w U h (tailD t y) (tailA U t a y) ω' ^ 2 ∂(μn n)
              - 2 * M * mfun w U h t a y + M ^ 2 := by
          have e : (fun ω' => (gfun w U h t a (Fin.cons y ω') - M) ^ 2) =
              fun ω' => (gfun w U h (tailD t y) (tailA U t a y) ω' - M) ^ 2 := by
            funext ω'; rw [gfun_cons ht a y ω']
          rw [e, integral_sub_const_sq hgi hgi2 M] <;> rfl
        have eV : ∫ ω', (gfun w U h (tailD t y) (tailA U t a y) ω' - mfun w U h t a y) ^ 2
              ∂(μn n) =
            ∫ ω', gfun w U h (tailD t y) (tailA U t a y) ω' ^ 2 ∂(μn n)
              - 2 * mfun w U h t a y * mfun w U h t a y + mfun w U h t a y ^ 2 := by
          rw [integral_sub_const_sq hgi hgi2] <;> rfl
        have hIH : ∫ ω', (gfun w U h (tailD t y) (tailA U t a y) ω' - mfun w U h t a y) ^ 2
              ∂(μn n) ≤
            ∫ ω', ∑ k, Vfun w U h (tailD t y) (tailA U t a y) k ω' ^ 2 ∂(μn n) :=
          adaptive_poincare_core hR n (tailD t y) (ht.tail y) (tail_meas hm y)
            (fun θ i j => S θ i j - U θ (t 0 0) i * U θ (t 0 0) j) (hS' y) (tailA U t a y)
        have eB : ∫ ω', ∑ k, Vfun w U h t a k (Fin.cons y ω') ^ 2 ∂(μn n) =
            ∫ ω', Vfun w U h t a 0 (Fin.cons y ω') ^ 2 ∂(μn n) +
              ∫ ω', ∑ k, Vfun w U h (tailD t y) (tailA U t a y) k ω' ^ 2 ∂(μn n) := by
          rw [← integral_add hWi2 hVi]
          congr 1; funext ω'
          rw [Fin.sum_univ_succ]
          simp only [Vfun_cons_succ ht a y ω']
        have hJ := sq_integral_le hWi hWi2
        rw [eA, eB]
        rw [eV] at hIH
        nlinarith [hIH, hJ]
      have hAi : Integrable (fun y => ∫ ω', (gfun w U h t a (Fin.cons y ω') - M) ^ 2 ∂(μn n))
          (gaussianReal 0 1) := (integral_split _ hA_int).1.integral_prod_left
      have hBi : Integrable (fun y => ∫ ω', ∑ k, Vfun w U h t a k (Fin.cons y ω') ^ 2 ∂(μn n))
          (gaussianReal 0 1) := (integral_split _ hB_int).1.integral_prod_left
      have hm'b : ∀ y, |m'fun w U h t a y| ≤ BV w U Bd := fun y => by
        rw [← Wint_eq (w := w) hR ht hm hS a y]
        exact abs_integral_le_of_abs_le _ fun ω' => Vfun_bdd hR _ _ _ _
      have hWi : Integrable (fun y => (∫ ω', Vfun w U h t a 0 (Fin.cons y ω') ∂(μn n)) ^ 2)
          (gaussianReal 0 1) := by
        simp only [Wint_eq (w := w) hR ht hm hS a]
        exact integrable_of_abs_le ((m'fun_cont (w := w) (U := U) (t := t) hR a).measurable.pow_const 2)
          (BV w U Bd ^ 2) fun y => abs_sq_le (hm'b y)
      have hcont : Continuous (mfun w U h t a) :=
        continuous_iff_continuousAt.2 fun y => (mfun_hasDerivAt (w := w) hR ht hm hS a y).continuousAt
      have hmi : Integrable (fun y => (mfun w U h t a y - M) ^ 2) (gaussianReal 0 1) :=
        integrable_of_abs_le ((hcont.measurable.sub_const M).pow_const 2)
          ((∑ θ, |w θ| * Bh + |M|) ^ 2) fun y => abs_sq_le ((abs_sub _ _).trans
            (add_le_add (abs_integral_le_of_abs_le _ fun ω' => gfun_bdd hR _ _ ω') le_rfl))
      have hP := step_poincare (w := w) hR ht hm hS a
      rw [← hMm, ← hMdef] at hP
      calc ∫ y, ∫ ω', (gfun w U h t a (Fin.cons y ω') - M) ^ 2 ∂(μn n) ∂(gaussianReal 0 1)
          ≤ ∫ y, ((∫ ω', ∑ k, Vfun w U h t a k (Fin.cons y ω') ^ 2 ∂(μn n))
              - (∫ ω', Vfun w U h t a 0 (Fin.cons y ω') ∂(μn n)) ^ 2
              + (mfun w U h t a y - M) ^ 2) ∂(gaussianReal 0 1) :=
            integral_mono hAi ((hBi.sub hWi).add hmi) hpt
        _ = (∫ y, ∫ ω', ∑ k, Vfun w U h t a k (Fin.cons y ω') ^ 2 ∂(μn n) ∂(gaussianReal 0 1))
              - (∫ y, (∫ ω', Vfun w U h t a 0 (Fin.cons y ω') ∂(μn n)) ^ 2 ∂(gaussianReal 0 1))
              + ∫ y, (mfun w U h t a y - M) ^ 2 ∂(gaussianReal 0 1) := by
            rw [integral_add (f := fun y => (∫ ω', ∑ k, Vfun w U h t a k (Fin.cons y ω') ^ 2 ∂(μn n))
                - (∫ ω', Vfun w U h t a 0 (Fin.cons y ω') ∂(μn n)) ^ 2)
                (g := fun y => (mfun w U h t a y - M) ^ 2) (hBi.sub hWi) hmi,
              integral_sub (f := fun y => ∫ ω', ∑ k, Vfun w U h t a k (Fin.cons y ω') ^ 2 ∂(μn n))
                (g := fun y => (∫ ω', Vfun w U h t a 0 (Fin.cons y ω') ∂(μn n)) ^ 2) hBi hWi]
        _ ≤ ∫ y, ∫ ω', ∑ k, Vfun w U h t a k (Fin.cons y ω') ^ 2 ∂(μn n) ∂(gaussianReal 0 1) := by
            linarith [hP]

/-! ### Theorem P without `hstep` and `hE` -/

section Main

variable [DecidableEq P]

/-- Design invariance of the mean (Lemma A1): `E₀ g = E h(ζ)`, `ζ ~ N(0, I_d)`. -/
theorem theoremP_mean {C : ℕ} (hw1 : ∑ θ, w θ = 1) (t : (Fin C → ℝ) → Fin C → P)
    (ht : Adapted t) (hm : ∀ k, Measurable fun ω => t ω k)
    (hM1 : ∀ θ ω i j, ∑ k, U θ (t ω k) i * U θ (t ω k) j = if i = j then 1 else 0)
    (hR : Reg h Bh Bd) :
    ∫ ω, gfun w U h t 0 ω ∂(μn C) = ∫ z, h z ∂(μn d) := by
  have hX : ∀ θ, (μn C).map (tr U t θ) = μn d := fun θ =>
    law_tr U θ ht hm (hM1 θ) (μn d) cf_std
  have hint : ∀ θ ∈ (Finset.univ : Finset Θ),
      Integrable (fun ω => w θ * h ((0 : Θ → Fin d → ℝ) θ + tr U t θ ω)) (μn C) :=
    fun θ _ => integrable_of_abs_le (measurable_const.mul (hR.cont.measurable.comp
      (measurable_const.add (tr_meas U hm θ)))) (|w θ| * Bh) fun ω => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR.bdd _) (abs_nonneg _)
  show ∫ ω, ∑ θ, w θ * h ((0 : Θ → Fin d → ℝ) θ + tr U t θ ω) ∂(μn C) = _
  rw [integral_finsetSum _ hint]
  have he : ∀ θ, ∫ ω, w θ * h ((0 : Θ → Fin d → ℝ) θ + tr U t θ ω) ∂(μn C) =
      w θ * ∫ z, h z ∂(μn d) := by
    intro θ
    rw [integral_const_mul, ← hX θ,
      integral_map (tr_meas U hm θ).aemeasurable hR.cont.aestronglyMeasurable]
    simp
  simp_rw [he]
  rw [← Finset.sum_mul, hw1, one_mul]

/-- **Theorem P (variance form), with `hstep` and `hE` proved.** For EVERY adaptive design with
`C` reads in model M1 (`hM1`) and frame bound M2 (`hF`, constant `c = 4Λ/C`), and every `C¹`
function `h` that is bounded with bounded gradient (`Reg h Bh Bd`):
`Var₀ g ≤ c · E|∇h(ζ)|²`, `ζ ~ N(0, I_d)`. -/
theorem theoremP_variance {C : ℕ} (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : P → ℝ, ∑ θ, w θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (t : (Fin C → ℝ) → Fin C → P) (ht : Adapted t) (hm : ∀ k, Measurable fun ω => t ω k)
    (hinj : ∀ ω, Function.Injective (t ω))
    (hM1 : ∀ θ ω i j, ∑ k, U θ (t ω k) i * U θ (t ω k) j = if i = j then 1 else 0)
    (hR : Reg h Bh Bd) :
    ∫ ω, (gfun w U h t 0 ω - ∫ ω', gfun w U h t 0 ω' ∂(μn C)) ^ 2 ∂(μn C) ≤
      c * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d) := by
  have hcore := adaptive_poincare_core (w := w) hR C t ht hm _ hM1 (0 : Θ → Fin d → ℝ)
  refine hcore.trans ?_
  have hpath : ∀ ω, ∑ k, Vfun w U h t 0 k ω ^ 2 ≤
      c * ∑ θ, w θ * ∑ i, grad h ((0 : Θ → Fin d → ℝ) θ + tr U t θ ω) i ^ 2 := fun ω =>
    frame_bessel_steps w hw U hc hF (t ω) (hinj ω)
      (fun θ => grad h ((0 : Θ → Fin d → ℝ) θ + tr U t θ ω))
  have hX : ∀ θ, (μn C).map (tr U t θ) = μn d := fun θ =>
    law_tr U θ ht hm (hM1 θ) (μn d) cf_std
  have hgi : ∀ θ, Integrable
      (fun ω => ∑ i, grad h ((0 : Θ → Fin d → ℝ) θ + tr U t θ ω) i ^ 2) (μn C) := fun θ =>
    int_grad_sq hR (measurable_const.add (tr_meas U hm θ))
  have he : ∀ θ, ∫ ω, ∑ i, grad h ((0 : Θ → Fin d → ℝ) θ + tr U t θ ω) i ^ 2 ∂(μn C) =
      ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d) := by
    intro θ
    rw [← hX θ, integral_map (f := fun z => ∑ i, grad h z i ^ 2) (tr_meas U hm θ).aemeasurable
      (continuous_finsetSum _ fun i _ => (hR.grad_cont i).pow 2).aestronglyMeasurable]
    simp
  have hB : Integrable (fun ω => ∑ k, Vfun w U h t 0 k ω ^ 2) (μn C) :=
    integrable_finsetSum _ fun k _ => integrable_of_abs_le
      ((Vfun_meas hR hm 0 k).pow_const 2) _ fun ω => abs_sq_le (Vfun_bdd hR t 0 k ω)
  calc ∫ ω, ∑ k, Vfun w U h t 0 k ω ^ 2 ∂(μn C)
      ≤ ∫ ω, c * ∑ θ, w θ * ∑ i, grad h ((0 : Θ → Fin d → ℝ) θ + tr U t θ ω) i ^ 2 ∂(μn C) :=
        integral_mono hB ((integrable_finsetSum _ fun θ _ => (hgi θ).const_mul (w θ)).const_mul c)
          hpath
    _ = c * ∑ θ, w θ * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d) := by
        rw [integral_const_mul, integral_finsetSum _ fun θ _ => (hgi θ).const_mul (w θ)]
        congr 1
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [integral_const_mul, he θ]
    _ = c * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d) := by
        rw [← Finset.sum_mul, hw1, one_mul]

/-- **Theorem P (power form), with `hstep` and `hE` proved.** `f` is the transcript likelihood
ratio of the adaptive algorithm (`∫ f = 1`), `g ≤ f` (design ignorability, design ignorability, enters as
the hypothesis `hg_le` as in the adaptive frame bound), `φ` any level-`α` test of the transcript. -/
theorem theoremP_power {C : ℕ} (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : P → ℝ, ∑ θ, w θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (t : (Fin C → ℝ) → Fin C → P) (ht : Adapted t) (hm : ∀ k, Measurable fun ω => t ω k)
    (hinj : ∀ ω, Function.Injective (t ω))
    (hM1 : ∀ θ ω i j, ∑ k, U θ (t ω k) i * U θ (t ω k) j = if i = j then 1 else 0)
    (hR : Reg h Bh Bd) (hh0 : ∀ x, 0 ≤ h x)
    {f : (Fin C → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f (μn C)) (hf_int : ∫ x, f x ∂(μn C) = 1)
    (hg_le : ∀ ω, gfun w U h t 0 ω ≤ f ω)
    {φ : (Fin C → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα : 0 ≤ α) (hlevel : ∫ x, φ x ∂(μn C) ≤ α) :
    ∫ x, φ x ∂((μn C).withDensity fun x => ENNReal.ofReal (f x)) ≤
      (1 - ∫ z, h z ∂(μn d)) + α * (∫ z, h z ∂(μn d)) +
        varCoeff α * Real.sqrt (c * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d)) := by
  have hV := theoremP_variance hw hw1 hc hF t ht hm hinj hM1 hR
  have hg_sq : Integrable (fun ω => gfun w U h t 0 ω ^ 2) (μn C) :=
    integrable_of_abs_le ((gfun_meas hR hm 0).pow_const 2) _ fun ω => abs_sq_le (gfun_bdd hR t 0 ω)
  have hpow := adaptive_poincare_power_le hf_meas hf_nonneg hf_intble hf_int (gfun_meas hR hm 0)
    (fun ω => Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ) (hh0 _)) hg_le hg_sq hφ hα hlevel hV
  rwa [theoremP_mean hw1 t ht hm hM1 hR] at hpow

end Main

end GWCeiling.Q10
