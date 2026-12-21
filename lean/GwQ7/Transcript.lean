-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q7 : adaptive reading of a finite Gaussian sample vector.

Sample positions form a finite type `T`; the data are `x : T → ℝ`, independent coordinates.
An adaptive design reads exactly `C` distinct positions; the position of read `k` is any
(measurable) function of the values read before. The transcript `tr x : Fin C → ℝ` is the list
of values read.

Main results of this file:
* `Design.tr_fix`, `Design.fix_unique`: the transcript is the unique solution of
 `z k = x (pos k z)`.
* `Design.lintegral_tr`: for any product law `⊗_t ν t`, the transcript law is the sum over the
 realised position sequences `σ` of the product law `⊗_k ν (σ k)` restricted to `{pos = σ}`
 (fresh-sample / design-ignorability identity).
* `Design.tr_hasDensity`: for Gaussian data `x_t ~ N(s t, 1)`, the transcript law has density
 `exp (∑_k s(t_k) z_k - s(t_k)^2/2)` with respect to `N(0, I_C)` (design kernels cancel).
* `Design.map_tr_null`: under pure noise the transcript is exactly `N(0, I_C)` for every design.
-/
import Mathlib
import TauCeti.Statistics.Experiments.Density
import TauCeti.Statistics.Experiments.Tests

noncomputable section

namespace GwQ7

open MeasureTheory ProbabilityTheory Finset TauCeti
open scoped ENNReal

/-- An adaptive design with exactly `C` reads out of the finite set of sample positions `T`.
`pos k z` is the position of read `k`; it may depend on the values `z j` read before (`j < k`)
only (predictability). Along every transcript the positions are distinct. The fibres
`{z | pos k z = t}` are measurable. -/
structure Design (T : Type*) (C : ℕ) where
  pos : Fin C → (Fin C → ℝ) → T
  predictable : ∀ k z z', (∀ j, j < k → z j = z' j) → pos k z = pos k z'
  distinct : ∀ z, Function.Injective fun k => pos k z
  meas : ∀ k t, MeasurableSet {z | pos k z = t}

/-- Standard Gaussian law on `Fin n → ℝ` (iid `N(0,1)` coordinates). -/
def gaussC (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (gaussC n) := by unfold gaussC; infer_instance

/-- Law of the data: independent coordinates `x t ~ N(s t, 1)`. -/
def dataLaw {T : Type*} [Fintype T] (s : T → ℝ) : Measure (T → ℝ) :=
  Measure.pi fun t => gaussianReal (s t) 1

instance {T : Type*} [Fintype T] (s : T → ℝ) : IsProbabilityMeasure (dataLaw s) := by
  unfold dataLaw; infer_instance

/-- One-dimensional Gaussian shift: `N(m,1)` has density `exp (m y - m^2/2)` w.r.t. `N(0,1)`. -/
theorem gauss_shift (m : ℝ) :
    HasDensity (gaussianReal m 1) (gaussianReal 0 1) (fun y => Real.exp (m * y - m ^ 2 / 2)) := by
  refine ⟨by fun_prop, ae_of_all _ fun y => (Real.exp_pos _).le, ?_⟩
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext y
  simp only [gaussianPDF, Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

variable {T : Type*} [Fintype T] [DecidableEq T] {C : ℕ}

namespace Design

variable (d : Design T C)

/-- Transcript after `m` steps (entries with index `≥ m` are `0`). -/
def trAux (x : T → ℝ) : ℕ → Fin C → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun k => if (k : ℕ) < m then trAux x m k
      else if (k : ℕ) = m then x (d.pos k (trAux x m)) else 0

/-- The transcript: the `C` values read by the design from the data `x`. -/
def tr (x : T → ℝ) : Fin C → ℝ := d.trAux x C

theorem trAux_add (x : T → ℝ) (k : Fin C) (m : ℕ) (hk : (k : ℕ) < m) :
    ∀ n, d.trAux x (m + n) k = d.trAux x m k
  | 0 => rfl
  | n + 1 => by
      show d.trAux x (m + n + 1) k = _
      simp only [trAux]
      rw [if_pos (by omega)]
      exact trAux_add x k m hk n

theorem trAux_stable (x : T → ℝ) (k : Fin C) {m m' : ℕ} (hk : (k : ℕ) < m) (hm : m ≤ m') :
    d.trAux x m' k = d.trAux x m k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact d.trAux_add x k m hk n

theorem trAux_self (x : T → ℝ) (k : Fin C) :
    d.trAux x ((k : ℕ) + 1) k = x (d.pos k (d.trAux x k)) := by
  simp [trAux]

/-- The transcript solves `z k = x (pos k z)`. -/
theorem tr_fix (x : T → ℝ) (k : Fin C) : d.tr x k = x (d.pos k (d.tr x)) := by
  have h1 : d.tr x k = d.trAux x ((k : ℕ) + 1) k :=
    d.trAux_stable x k (by omega) (by have := k.isLt; omega)
  rw [h1, trAux_self]
  congr 1
  apply d.predictable
  intro j hj
  have hj' := Fin.lt_iff_val_lt_val.mp hj
  exact (d.trAux_stable x j hj' (by have := k.isLt; omega)).symm

/-- ... and it is the unique solution. -/
theorem fix_unique (x : T → ℝ) (z : Fin C → ℝ) (hz : ∀ k, z k = x (d.pos k z)) :
    z = d.tr x := by
  have key : ∀ n : ℕ, ∀ k : Fin C, (k : ℕ) < n → z k = d.tr x k := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rw [hz k, d.tr_fix x k]
      congr 1
      apply d.predictable
      intro j hj
      have hj' := Fin.lt_iff_val_lt_val.mp hj
      exact ih j (by omega)
  funext k
  exact key ((k : ℕ) + 1) k (by omega)

/-- Composition of a function of the position with the design is measurable. -/
theorem measurable_comp_pos {g : (T → ℝ) → Fin C → ℝ} (hg : Measurable g) (k : Fin C)
    (f : T → (T → ℝ) → ℝ) (hf : ∀ t, Measurable (f t)) :
    Measurable fun x => f (d.pos k (g x)) x := by
  have : (fun x => f (d.pos k (g x)) x) =
      fun x => ∑ t, if d.pos k (g x) = t then f t x else 0 := by
    funext x
    simp [Finset.sum_ite_eq]
  rw [this]
  refine Finset.measurable_sum _ (fun t _ => ?_)
  exact Measurable.ite (hg (d.meas k t)) (hf t) measurable_const

theorem measurable_fun_pos (k : Fin C) (f : T → ℝ) : Measurable fun z => f (d.pos k z) := by
  have : (fun z => f (d.pos k z)) = fun z => ∑ t, if d.pos k z = t then f t else 0 := by
    funext z
    simp [Finset.sum_ite_eq]
  rw [this]
  exact Finset.measurable_sum _ fun t _ =>
    Measurable.ite (d.meas k t) measurable_const measurable_const

theorem measurable_trAux : ∀ m, Measurable fun x => d.trAux x m
  | 0 => measurable_const
  | m + 1 => by
    refine measurable_pi_iff.mpr (fun k => ?_)
    simp only [trAux]
    by_cases h1 : (k : ℕ) < m
    · simp only [if_pos h1]
      exact (measurable_pi_apply k).comp (measurable_trAux m)
    · by_cases h2 : (k : ℕ) = m
      · simp only [if_neg h1, if_pos h2]
        exact d.measurable_comp_pos (measurable_trAux m) k (fun t x => x t)
          (fun t => measurable_pi_apply t)
      · simp only [if_neg h1, if_neg h2]
        exact measurable_const

theorem measurable_tr : Measurable d.tr := d.measurable_trAux C

theorem measurableSet_posEq (σ : Fin C → T) :
    MeasurableSet {z : Fin C → ℝ | (fun k => d.pos k z) = σ} := by
  have : {z : Fin C → ℝ | (fun k => d.pos k z) = σ} = ⋂ k, {z | d.pos k z = σ k} := by
    ext z
    constructor
    · intro h
      have h' : (fun k => d.pos k z) = σ := h
      exact Set.mem_iInter.mpr fun k => congrFun h' k
    · intro h
      funext k
      exact Set.mem_iInter.mp h k
  rw [this]
  exact MeasurableSet.iInter fun k => d.meas k (σ k)

theorem tr_eq_of_pos {x : T → ℝ} {σ : Fin C → T} (h : (fun k => d.pos k (d.tr x)) = σ) :
    d.tr x = fun j => x (σ j) := by
  funext k
  rw [d.tr_fix x k]
  exact congrArg x (congrFun h k)

theorem pos_tr_iff (x : T → ℝ) (σ : Fin C → T) :
    (fun k => d.pos k (d.tr x)) = σ ↔ (fun k => d.pos k (fun j => x (σ j))) = σ := by
  constructor
  · intro h
    have h' := d.tr_eq_of_pos h
    rw [h'] at h
    exact h
  · intro h
    have hz : (fun j => x (σ j)) = d.tr x := by
      refine d.fix_unique x _ (fun k => ?_)
      have := congrFun h k
      rw [this]
    rw [← hz]
    exact h

/-- The marginal of a product law on an injective sequence of coordinates. -/
theorem pi_map_comp_injective (ν : T → Measure ℝ) [∀ t, IsProbabilityMeasure (ν t)]
    (σ : Fin C → T) (hσ : Function.Injective σ) :
    (Measure.pi ν).map (fun x j => x (σ j)) = Measure.pi fun j => ν (σ j) := by
  have hm : Measurable fun (x : T → ℝ) (j : Fin C) => x (σ j) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply _
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  set B : T → Set ℝ := fun t => {y | ∀ j, σ j = t → y ∈ s j} with hB
  have hpre : (fun (x : T → ℝ) (j : Fin C) => x (σ j)) ⁻¹' Set.univ.pi s = Set.univ.pi B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, hB, Set.mem_setOf_eq]
    constructor
    · intro h t j hj
      subst hj
      exact h j
    · intro h j
      exact h (σ j) j rfl
  rw [hpre, Measure.pi_pi]
  have hBσ : ∀ j, B (σ j) = s j := by
    intro j
    ext y
    simp only [hB, Set.mem_setOf_eq]
    constructor
    · intro h; exact h j rfl
    · intro h j' hj'
      rw [hσ hj'] at *
      exact h
  have hout : ∀ t ∉ Finset.univ.image σ, B t = Set.univ := by
    intro t ht
    ext y
    simp only [hB, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    intro j hj
    exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩) ht
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image σ))
      (fun t _ ht => by rw [hout t ht, measure_univ]),
    Finset.prod_image (fun a _ b _ h => hσ h)]
  exact Finset.prod_congr rfl fun j _ => by rw [hBσ j]

/-- **Transcript law for an arbitrary product law** (fresh-sample identity). -/
theorem lintegral_tr (ν : T → Measure ℝ) [∀ t, IsProbabilityMeasure (ν t)]
    (F : (Fin C → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (d.tr x) ∂Measure.pi ν =
      ∑ σ : Fin C → T, ∫⁻ z, (if (fun k => d.pos k z) = σ then F z else 0)
        ∂Measure.pi fun j => ν (σ j) := by
  have h1 : ∀ x, F (d.tr x) =
      ∑ σ : Fin C → T, if (fun k => d.pos k (d.tr x)) = σ then F (d.tr x) else 0 := by
    intro x
    rw [Finset.sum_ite_eq]
    simp
  rw [lintegral_congr fun x => h1 x]
  rw [lintegral_finsetSum]
  swap
  · intro σ _
    exact Measurable.ite (d.measurable_tr (d.measurableSet_posEq σ)) (hF.comp d.measurable_tr)
      measurable_const
  refine Finset.sum_congr rfl fun σ _ => ?_
  set H : (Fin C → ℝ) → ℝ≥0∞ := fun z => if (fun k => d.pos k z) = σ then F z else 0 with hH
  have hHm : Measurable H := Measurable.ite (d.measurableSet_posEq σ) hF measurable_const
  have h2 : ∀ x, (if (fun k => d.pos k (d.tr x)) = σ then F (d.tr x) else 0) =
      H (fun j => x (σ j)) := by
    intro x
    by_cases h : (fun k => d.pos k (d.tr x)) = σ
    · rw [if_pos h, hH]
      simp only
      rw [if_pos ((d.pos_tr_iff x σ).mp h), d.tr_eq_of_pos h]
    · rw [if_neg h, hH]
      simp only
      rw [if_neg (fun h' => h ((d.pos_tr_iff x σ).mpr h'))]
  rw [lintegral_congr fun x => h2 x]
  by_cases hσ : Function.Injective σ
  · have hm : Measurable fun (x : T → ℝ) (j : Fin C) => x (σ j) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply _
    rw [← lintegral_map hHm hm, pi_map_comp_injective ν σ hσ]
  · have h0 : ∀ z, H z = 0 := by
      intro z
      simp only [hH]
      rw [if_neg]
      intro h
      apply hσ
      rw [← h]
      exact d.distinct z
    have hH0 : H = fun _ => 0 := funext h0
    simp [hH0]

/-- The transcript likelihood of the signal `s`: `exp (∑_k s(t_k) z_k - s(t_k)^2/2)`. -/
def lik (s : T → ℝ) (z : Fin C → ℝ) : ℝ :=
  Real.exp (∑ k, (s (d.pos k z) * z k - s (d.pos k z) ^ 2 / 2))

theorem measurable_lik (s : T → ℝ) : Measurable (d.lik s) := by
  unfold lik
  refine Measurable.exp (Finset.measurable_sum _ fun k _ => ?_)
  have h1 := d.measurable_fun_pos k s
  exact (h1.mul (measurable_pi_apply k)).sub (h1.pow_const 2 |>.div_const 2)

/-- **Design ignorability.** For Gaussian data `x_t ~ N(s t, 1)`, the transcript law has
density `lik s` with respect to `N(0, I_C)`, whatever the adaptive design. -/
theorem lintegral_tr_gauss (s : T → ℝ) (F : (Fin C → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (d.tr x) ∂dataLaw s = ∫⁻ z, ENNReal.ofReal (d.lik s z) * F z ∂gaussC C := by
  unfold dataLaw
  rw [d.lintegral_tr _ F hF]
  have hden : ∀ σ : Fin C → T, HasDensity (Measure.pi fun j => gaussianReal (s (σ j)) 1)
      (gaussC C) (fun z => ∏ j, Real.exp (s (σ j) * z j - s (σ j) ^ 2 / 2)) :=
    fun σ => HasDensity.pi fun j => gauss_shift (s (σ j))
  have h3 : ∀ σ : Fin C → T, ∀ z, ENNReal.ofReal (∏ j, Real.exp (s (σ j) * z j - s (σ j) ^ 2 / 2)) *
      (if (fun k => d.pos k z) = σ then F z else 0) =
      if (fun k => d.pos k z) = σ then ENNReal.ofReal (d.lik s z) * F z else 0 := by
    intro σ z
    by_cases h : (fun k => d.pos k z) = σ
    · rw [if_pos h, if_pos h, lik, Real.exp_sum]
      subst h
      rfl
    · rw [if_neg h, if_neg h, mul_zero]
  simp_rw [fun σ => (hden σ).lintegral_eq, h3]
  rw [← lintegral_finsetSum]
  · congr 1
    funext z
    rw [Finset.sum_ite_eq]
    simp
  · intro σ _
    exact Measurable.ite (d.measurableSet_posEq σ)
      ((d.measurable_lik s).ennreal_ofReal.mul hF) measurable_const

theorem tr_hasDensity (s : T → ℝ) :
    HasDensity ((dataLaw s).map d.tr) (gaussC C) (d.lik s) := by
  refine ⟨d.measurable_lik s, ae_of_all _ fun z => (Real.exp_pos _).le, ?_⟩
  rw [Measure.ext_iff_lintegral]
  intro F hF
  rw [lintegral_map hF d.measurable_tr, d.lintegral_tr_gauss s F hF,
    lintegral_withDensity_eq_lintegral_mul _ (d.measurable_lik s).ennreal_ofReal hF]
  rfl

/-- Under pure noise the transcript is exactly `N(0, I_C)`, for every adaptive design. -/
theorem map_tr_null : (dataLaw (0 : T → ℝ)).map d.tr = gaussC C := by
  have h := (d.tr_hasDensity 0).eq_withDensity
  have h1 : (fun z => ENNReal.ofReal (d.lik 0 z)) = fun _ => 1 := by
    funext z
    simp [lik]
  rw [h, h1]
  exact withDensity_one

end Design

end GwQ7
