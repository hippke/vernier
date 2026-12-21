-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q7: the conditional-Gaussian martingale lemma and Lemma A1 (design invariance).

* `cf_martingale`: for `z ~ N(0, I_n)` and predictable coefficients `a k` (functions of
 `z_0, …, z_{k-1}` only) with bounded quadratic variation,
 `E exp(i ∑_k a_k z_k + ∑_k a_k^2 / 2) = 1` (iterated conditioning, peeling off `z_0`).
* `cf_const_qv`: if the quadratic variation `∑_k a_k^2 = Q` is deterministic then
 `E exp(i ∑_k a_k z_k) = exp(-Q/2)`, i.e. `∑_k a_k z_k ~ N(0, Q)`.
* `Design.stat_law_null` (Lemma A1, H0): if the read set of every transcript is a frame
 (`∑_k w(t_k) w(t_k)^T = I_D`), the transcript statistic `X = ∑_k w(t_k) z_k` is exactly
 `N(0, I_D)`, whatever the adaptive design.
* `Design.stat_law_alt` (Lemma A1, H1): under the signal `s(t) = ⟨w t, m⟩` the statistic is
 exactly `N(m, I_D)`, and `Design.lik_signal`: the transcript likelihood ratio is
 `exp(⟨m, X⟩ - |m|^2/2)`, a function of `X` only.
-/
import GwQ7.Transcript

noncomputable section

namespace GwQ7

open MeasureTheory ProbabilityTheory Finset TauCeti Complex
open scoped ENNReal

/-- Predictable coefficients: `a k z` depends only on `z j` for `j < k`. -/
def Predictable {n : ℕ} (a : Fin n → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ k z z', (∀ j, j < k → z j = z' j) → a k z = a k z'

theorem measurable_cons (x0 : ℝ) {n : ℕ} :
    Measurable fun z' : Fin n → ℝ => (Fin.cons x0 z' : Fin (n + 1) → ℝ) := by
  refine measurable_pi_iff.mpr fun k => ?_
  induction k using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_const
  | succ j => simp only [Fin.cons_succ]; exact measurable_pi_apply j

theorem cons_eq_symm (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := by
  funext k
  induction k using Fin.cases with
  | zero => simp [MeasurableEquiv.piFinSuccAbove]
  | succ j => simp [MeasurableEquiv.piFinSuccAbove]

/-- **The characteristic-function martingale.** -/
theorem cf_martingale : ∀ (n : ℕ) (a : Fin n → (Fin n → ℝ) → ℝ), Predictable a →
    (∀ k, Measurable (a k)) → ∀ K : ℝ, (∀ z, ∑ k, a k z ^ 2 ≤ K) →
    ∫ z, cexp (((∑ k, a k z * z k : ℝ) : ℂ) * I + (((∑ k, a k z ^ 2) / 2 : ℝ) : ℂ))
      ∂gaussC n = 1
  | 0, a, _, _, K, _ => by simp
  | n + 1, a, ha, hm, K, hK => by
    have hc : ∀ z, a 0 z = a 0 0 := fun z => ha 0 z 0 (fun j hj => absurd hj (Fin.not_lt_zero j))
    set c := a 0 0 with hc_def
    set f : (Fin (n + 1) → ℝ) → ℂ := fun z =>
      cexp (((∑ k, a k z * z k : ℝ) : ℂ) * I + (((∑ k, a k z ^ 2) / 2 : ℝ) : ℂ)) with hf
    have hfm : Measurable f := by
      refine Complex.measurable_exp.comp ?_
      refine ((Complex.measurable_ofReal.comp ?_).mul_const I).add
        (Complex.measurable_ofReal.comp ?_)
      · exact Finset.measurable_sum _ fun k _ => (hm k).mul (measurable_pi_apply k)
      · exact (Finset.measurable_sum _ fun k _ => (hm k).pow_const 2).div_const 2
    have hbound : ∀ z, ‖f z‖ ≤ Real.exp (K / 2) := by
      intro z
      simp only [hf, Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add]
      exact Real.exp_le_exp.mpr (by have := hK z; linarith)
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with he_def
    have hmp : MeasurePreserving e (gaussC (n + 1)) ((gaussianReal 0 1).prod (gaussC n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
    have hint : Integrable (fun p => f (e.symm p)) ((gaussianReal 0 1).prod (gaussC n)) :=
      Integrable.of_bound (hfm.comp e.symm.measurable).aestronglyMeasurable (Real.exp (K / 2))
        (ae_of_all _ fun p => hbound _)
    have hinner : ∀ x0 : ℝ, ∫ z', f (e.symm (x0, z')) ∂gaussC n =
        cexp (((c * x0 : ℝ) : ℂ) * I + ((c ^ 2 / 2 : ℝ) : ℂ)) := by
      intro x0
      have ha' : Predictable (fun (j : Fin n) (z' : Fin n → ℝ) => a j.succ (Fin.cons x0 z')) := by
        intro j z' z'' h
        apply ha
        intro k hk
        induction k using Fin.cases with
        | zero => simp
        | succ i =>
          simp only [Fin.cons_succ]
          exact h i (Fin.succ_lt_succ_iff.mp hk)
      have hm' : ∀ j : Fin n, Measurable fun z' : Fin n → ℝ => a j.succ (Fin.cons x0 z') :=
        fun j => (hm j.succ).comp (measurable_cons x0)
      have hK' : ∀ z' : Fin n → ℝ, ∑ j : Fin n, a j.succ (Fin.cons x0 z') ^ 2 ≤ K := by
        intro z'
        have := hK (Fin.cons x0 z')
        rw [Fin.sum_univ_succ] at this
        nlinarith [sq_nonneg (a 0 (Fin.cons x0 z'))]
      have IH := cf_martingale n _ ha' hm' K hK'
      have hsplit : ∀ z' : Fin n → ℝ, f (e.symm (x0, z')) =
          cexp (((c * x0 : ℝ) : ℂ) * I + ((c ^ 2 / 2 : ℝ) : ℂ)) *
          cexp (((∑ j : Fin n, a j.succ (Fin.cons x0 z') * z' j : ℝ) : ℂ) * I +
            (((∑ j : Fin n, a j.succ (Fin.cons x0 z') ^ 2) / 2 : ℝ) : ℂ)) := by
        intro z'
        rw [he_def, cons_eq_symm]
        simp only [hf, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [hc (Fin.cons x0 z'), ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [integral_congr_ae (ae_of_all _ hsplit), integral_const_mul, IH, mul_one]
    calc ∫ z, f z ∂gaussC (n + 1)
        = ∫ p, f (e.symm p) ∂((gaussianReal 0 1).prod (gaussC n)) :=
          (MeasurePreserving.integral_comp' (MeasurePreserving.symm e hmp) f).symm
      _ = ∫ x0, ∫ z', f (e.symm (x0, z')) ∂gaussC n ∂gaussianReal 0 1 := integral_prod _ hint
      _ = ∫ x0, cexp (((c * x0 : ℝ) : ℂ) * I + ((c ^ 2 / 2 : ℝ) : ℂ)) ∂gaussianReal 0 1 :=
          integral_congr_ae (ae_of_all _ hinner)
      _ = 1 := by
          have h1 : ∀ x0 : ℝ, cexp (((c * x0 : ℝ) : ℂ) * I + ((c ^ 2 / 2 : ℝ) : ℂ)) =
              cexp ((c ^ 2 / 2 : ℝ) : ℂ) * cexp ((c : ℂ) * (x0 : ℂ) * I) := by
            intro x0
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul, ← charFun_apply_real,
            charFun_gaussianReal, ← Complex.exp_add]
          convert Complex.exp_zero using 2
          push_cast
          ring

/-- Deterministic quadratic variation: the predictable Gaussian sum is exactly `N(0, Q)`. -/
theorem cf_const_qv (n : ℕ) (a : Fin n → (Fin n → ℝ) → ℝ) (ha : Predictable a)
    (hm : ∀ k, Measurable (a k)) (Q : ℝ) (hQ : ∀ z, ∑ k, a k z ^ 2 = Q) :
    ∫ z, cexp (((∑ k, a k z * z k : ℝ) : ℂ) * I) ∂gaussC n = cexp (-((Q / 2 : ℝ) : ℂ)) := by
  have h := cf_martingale n a ha hm Q (fun z => (hQ z).le)
  have h2 : ∀ z : Fin n → ℝ,
      cexp (((∑ k, a k z * z k : ℝ) : ℂ) * I + (((∑ k, a k z ^ 2) / 2 : ℝ) : ℂ)) =
      cexp ((Q / 2 : ℝ) : ℂ) * cexp (((∑ k, a k z * z k : ℝ) : ℂ) * I) := by
    intro z
    rw [hQ z, ← Complex.exp_add, add_comm]
  rw [integral_congr_ae (ae_of_all _ h2), integral_const_mul] at h
  calc ∫ z, cexp (((∑ k, a k z * z k : ℝ) : ℂ) * I) ∂gaussC n
      = cexp (-((Q / 2 : ℝ) : ℂ)) * (cexp ((Q / 2 : ℝ) : ℂ) *
          ∫ z, cexp (((∑ k, a k z * z k : ℝ) : ℂ) * I) ∂gaussC n) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = cexp (-((Q / 2 : ℝ) : ℂ)) := by rw [h, mul_one]

variable {T : Type*} [Fintype T] [DecidableEq T] {C D : ℕ}

/-- The signal of amplitude `m ∈ ℝ^D` at position `t`: `s(t) = ⟨w t, m⟩`. -/
def signal (w : T → Fin D → ℝ) (m : Fin D → ℝ) : T → ℝ := fun t => ∑ i, w t i * m i

/-- The oracle observation `N(m, I_D)`. -/
def gaussVec (m : Fin D → ℝ) : Measure (Fin D → ℝ) := Measure.pi fun i => gaussianReal (m i) 1

instance (m : Fin D → ℝ) : IsProbabilityMeasure (gaussVec m) := by
  unfold gaussVec; infer_instance

/-- Likelihood ratio of `N(m, I_D)` against `N(0, I_D)`. -/
def oracleLik (m y : Fin D → ℝ) : ℝ := Real.exp (∑ i, (m i * y i - m i ^ 2 / 2))

theorem measurable_oracleLik (m : Fin D → ℝ) : Measurable (oracleLik m) :=
  Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ =>
    (measurable_const.mul (measurable_pi_apply i)).sub measurable_const)

theorem gaussVec_hasDensity (m : Fin D → ℝ) :
    HasDensity (gaussVec m) (gaussC D) (oracleLik m) := by
  have h := HasDensity.pi (P := fun i => gaussianReal (m i) 1)
    (μ := fun _ : Fin D => gaussianReal 0 1) (fun i => gauss_shift (m i))
  unfold gaussVec gaussC oracleLik
  simp_rw [Real.exp_sum]
  exact h

namespace Design

variable (d : Design T C) (w : T → Fin D → ℝ)

/-- The transcript statistic `X_i = ∑_k w(t_k)_i z_k`. -/
def stat (z : Fin C → ℝ) : Fin D → ℝ := fun i => ∑ k, w (d.pos k z) i * z k

/-- Model condition M1(a) on realised read sets: `∑_k w(t_k) w(t_k)^T = I_D`. -/
def IsFrame : Prop :=
  ∀ z i j, ∑ k, w (d.pos k z) i * w (d.pos k z) j = if i = j then 1 else 0

theorem measurable_stat : Measurable (d.stat w) :=
  measurable_pi_iff.mpr fun i => Finset.measurable_sum _ fun k _ =>
    (d.measurable_fun_pos k (fun t => w t i)).mul (measurable_pi_apply k)

variable {d w}

theorem frame_quad (hframe : d.IsFrame w) (u : Fin D → ℝ) (z : Fin C → ℝ) :
    ∑ k, (∑ i, w (d.pos k z) i * u i) ^ 2 = ∑ i, u i ^ 2 := by
  calc ∑ k, (∑ i, w (d.pos k z) i * u i) ^ 2
      = ∑ k, ∑ i, ∑ j, u i * u j * (w (d.pos k z) i * w (d.pos k z) j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ j, u i * u j * ∑ k, w (d.pos k z) i * w (d.pos k z) j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i, u i ^ 2 := by
        simp_rw [hframe z]
        simp [sq]

/-- **Lemma A1 under H0.** The transcript statistic is exactly `N(0, I_D)` for every
adaptive design whose realised read sets are frames. -/
theorem stat_law_null (hframe : d.IsFrame w) : (gaussC C).map (d.stat w) = gaussC D := by
  haveI : IsProbabilityMeasure ((gaussC C).map (d.stat w)) :=
    (Measure.isProbabilityMeasure_map_iff (d.measurable_stat w).aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFunDual
  funext L
  have hcont : Continuous fun v : Fin D → ℝ => cexp ((L v : ℂ) * I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul
      continuous_const)
  rw [charFunDual_apply, charFunDual_apply,
    integral_map (d.measurable_stat w).aemeasurable hcont.aestronglyMeasurable]
  set u : Fin D → ℝ := fun i => L (fun j => if i = j then 1 else 0) with hu
  have hL : ∀ y : Fin D → ℝ, L y = ∑ i, y i * u i := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ y]
    rw [map_sum]
    simp [hu]
  -- left side: the adaptive statistic
  have hpred : Predictable fun (k : Fin C) (z : Fin C → ℝ) => ∑ i, w (d.pos k z) i * u i := by
    intro k z z' h
    dsimp only
    rw [d.predictable k z z' h]
  have hmeas : ∀ k : Fin C, Measurable fun z : Fin C → ℝ => ∑ i, w (d.pos k z) i * u i :=
    fun k => Finset.measurable_sum _ fun i _ =>
      (d.measurable_fun_pos k (fun t => w t i)).mul measurable_const
  have hLX : ∀ z, L (d.stat w z) = ∑ k, (∑ i, w (d.pos k z) i * u i) * z k := by
    intro z
    rw [hL]
    simp only [stat, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hLX]
  rw [cf_const_qv C _ hpred hmeas (∑ i, u i ^ 2) (frame_quad hframe u)]
  -- right side: the oracle `N(0, I_D)`
  have hpred' : Predictable fun (k : Fin D) (_ : Fin D → ℝ) => u k := fun _ _ _ _ => rfl
  have hcomm : ∀ v : Fin D → ℝ, ∑ i, v i * u i = ∑ i, u i * v i :=
    fun v => Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [hL, hcomm]
  rw [cf_const_qv D _ hpred' (fun _ => measurable_const) (∑ i, u i ^ 2) (fun _ => rfl)]

/-- The transcript likelihood ratio of the signal `⟨w ·, m⟩` is `exp(⟨m, X⟩ - |m|^2/2)`. -/
theorem lik_signal (hframe : d.IsFrame w) (m : Fin D → ℝ) (z : Fin C → ℝ) :
    d.lik (signal w m) z = oracleLik m (d.stat w z) := by
  unfold lik oracleLik
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  congr 1
  · simp only [signal, stat, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · congr 1
    exact frame_quad hframe m z

/-- **Lemma A1 under H1.** Under the signal `⟨w ·, m⟩` the statistic is exactly `N(m, I_D)`. -/
theorem stat_law_alt (hframe : d.IsFrame w) (m : Fin D → ℝ) :
    ((dataLaw (signal w m)).map d.tr).map (d.stat w) = gaussVec m := by
  have h1 := d.tr_hasDensity (signal w m)
  have h2 : HasDensity ((dataLaw (signal w m)).map d.tr) (gaussC C) (oracleLik m ∘ d.stat w) :=
    h1.congr_ae ((measurable_oracleLik m).comp (d.measurable_stat w))
      (ae_of_all _ fun z => lik_signal hframe m z)
  have h3 := h2.map (d.measurable_stat w) (measurable_oracleLik m)
  rw [stat_law_null hframe] at h3
  rw [h3.eq_withDensity, (gaussVec_hasDensity m).eq_withDensity]

end Design

end GwQ7
