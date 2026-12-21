-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q7: Theorem A' (no frame condition, only the energy bound), proved by padding instead of the
Brownian embedding argument.

Setting: data `x_t ~ N(s t, 1)` independent (model M0), arbitrary known signal `s : T → ℝ`, any
adaptive design with `C` distinct reads whose read energy `∑_k s(t_k)^2` is at most `V` on EVERY
transcript. Then every level-`α` test of the transcript has power at most the best level-`α`
power for `N(0,1)` against `N(√V, 1)` (`oraclePower 1 α (dirac √V)`, = `Φ(√V - z_α)` by the
classical one-dimensional Neyman–Pearson lemma, not formalised here).

Proof: append one auxiliary read `ζ ~ N(0,1)` (independent of everything) whose predictable
coefficient is `c = √(V - ∑_k s(t_k)^2)`. The padded martingale `M' = ∑_k s(t_k) z_k + c ζ` has
deterministic quadratic variation `V`, so `M'/√V ~ N(0,1)` (`predStat_law`, from the
characteristic-function martingale), and the padded likelihood ratio is `exp(M' - V/2)`, a
function of `M'` alone; integrating `ζ` out returns the transcript likelihood ratio. A test of
the transcript is a test of the padded data; reduce it to a test of `M'/√V`
(`reduction_kernel`).
-/
import GwQ7.Oracle

noncomputable section

namespace GwQ7

open MeasureTheory ProbabilityTheory Finset TauCeti Complex
open scoped ENNReal

/-- Frame identity for general predictable vectors. -/
theorem frame_quad' {n D : ℕ} (v : Fin n → (Fin n → ℝ) → Fin D → ℝ)
    (hframe : ∀ z i j, ∑ k, v k z i * v k z j = if i = j then 1 else 0)
    (u : Fin D → ℝ) (z : Fin n → ℝ) :
    ∑ k, (∑ i, v k z i * u i) ^ 2 = ∑ i, u i ^ 2 := by
  calc ∑ k, (∑ i, v k z i * u i) ^ 2
      = ∑ k, ∑ i, ∑ j, u i * u j * (v k z i * v k z j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ j, u i * u j * ∑ k, v k z i * v k z j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i, u i ^ 2 := by
        simp_rw [hframe z]
        simp [sq]

/-- **Lemma A1 for general predictable vectors.** If `v k` depends on `z_0..z_{k-1}` only and
`∑_k v_k v_k^T = I_D` on every path, then `∑_k v_k z_k ~ N(0, I_D)` under `z ~ N(0, I_n)`. -/
theorem predStat_law {n D : ℕ} (v : Fin n → (Fin n → ℝ) → Fin D → ℝ)
    (hpred : ∀ k z z', (∀ j, j < k → z j = z' j) → v k z = v k z')
    (hmeas : ∀ k i, Measurable fun z => v k z i)
    (hframe : ∀ z i j, ∑ k, v k z i * v k z j = if i = j then 1 else 0) :
    (gaussC n).map (fun z i => ∑ k, v k z i * z k) = gaussC D := by
  have hXm : Measurable fun (z : Fin n → ℝ) (i : Fin D) => ∑ k, v k z i * z k :=
    measurable_pi_iff.mpr fun i => Finset.measurable_sum _ fun k _ =>
      (hmeas k i).mul (measurable_pi_apply k)
  haveI : IsProbabilityMeasure ((gaussC n).map fun z i => ∑ k, v k z i * z k) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFunDual
  funext L
  have hcont : Continuous fun y : Fin D → ℝ => cexp ((L y : ℂ) * I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul
      continuous_const)
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hXm.aemeasurable hcont.aestronglyMeasurable]
  set u : Fin D → ℝ := fun i => L (fun j => if i = j then 1 else 0) with hu
  have hL : ∀ y : Fin D → ℝ, L y = ∑ i, y i * u i := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ y]
    rw [map_sum]
    simp [hu]
  have hpa : Predictable fun (k : Fin n) (z : Fin n → ℝ) => ∑ i, v k z i * u i := by
    intro k z z' h
    dsimp only
    rw [hpred k z z' h]
  have hma : ∀ k : Fin n, Measurable fun z : Fin n → ℝ => ∑ i, v k z i * u i :=
    fun k => Finset.measurable_sum _ fun i _ => (hmeas k i).mul measurable_const
  have hLX : ∀ z : Fin n → ℝ, L (fun i => ∑ k, v k z i * z k) =
      ∑ k, (∑ i, v k z i * u i) * z k := by
    intro z
    rw [hL]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hLX]
  rw [cf_const_qv n _ hpa hma (∑ i, u i ^ 2) (frame_quad' v hframe u)]
  have hpred' : Predictable fun (k : Fin D) (_ : Fin D → ℝ) => u k := fun _ _ _ _ => rfl
  have hcomm : ∀ y : Fin D → ℝ, ∑ i, y i * u i = ∑ i, u i * y i :=
    fun y => Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [hL, hcomm]
  rw [cf_const_qv D _ hpred' (fun _ => measurable_const) (∑ i, u i ^ 2) (fun _ => rfl)]

theorem measurable_init {n : ℕ} :
    Measurable (fun z : Fin (n + 1) → ℝ => (Fin.init z : Fin n → ℝ)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- Integrating out the last coordinate of `N(0, I_{n+1})`. -/
theorem lintegral_split_last (n : ℕ) (g : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂gaussC (n + 1) =
      ∫⁻ y, ∫⁻ ζ, g (Fin.snoc y ζ) ∂gaussianReal 0 1 ∂gaussC n := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n) with he_def
  have hmp : MeasurePreserving e (gaussC (n + 1)) ((gaussianReal 0 1).prod (gaussC n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) (Fin.last n)
  have he : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.snoc p.2 p.1 := by
    intro p
    funext k
    induction k using Fin.lastCases with
    | last => simp [e, MeasurableEquiv.piFinSuccAbove]
    | cast j => simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [← (MeasurePreserving.symm e hmp).lintegral_comp_emb e.symm.measurableEmbedding g,
    lintegral_prod_symm' (fun p => g (e.symm p)) (hg.comp e.symm.measurable)]
  simp_rw [he]

/-- `∫ exp(c ζ - c^2/2) dN(0,1)(ζ) = 1`. -/
theorem lintegral_shift_one (c : ℝ) :
    ∫⁻ ζ, ENNReal.ofReal (Real.exp (c * ζ - c ^ 2 / 2)) ∂gaussianReal 0 1 = 1 := by
  have h := (gauss_shift c).lintegral_eq (fun _ => 1)
  rw [lintegral_const, measure_univ, one_mul] at h
  simp_rw [mul_one] at h
  exact h.symm

variable {T : Type*} [Fintype T] [DecidableEq T] {C : ℕ}

namespace Design

variable (d : Design T C) (s : T → ℝ) (V : ℝ)

/-- Read energy of a transcript: `∑_k s(t_k)^2`. -/
def qv (y : Fin C → ℝ) : ℝ := ∑ k, s (d.pos k y) ^ 2

theorem measurable_qv : Measurable (d.qv s) :=
  Finset.measurable_sum _ fun k _ => (d.measurable_fun_pos k s).pow_const 2

/-- Predictable coefficients of the padded martingale: `s(t_k)` for the `C` real reads, then
`√(V - ∑_k s(t_k)^2)` for the auxiliary read. -/
def padCoef (k : Fin (C + 1)) (z : Fin (C + 1) → ℝ) : ℝ :=
  if h : (k : ℕ) < C then s (d.pos ⟨k, h⟩ (Fin.init z)) else Real.sqrt (V - d.qv s (Fin.init z))

theorem padCoef_cast (j : Fin C) (z : Fin (C + 1) → ℝ) :
    d.padCoef s V (Fin.castSucc j) z = s (d.pos j (Fin.init z)) := by
  unfold padCoef
  rw [dif_pos (by simp)]
  rfl

theorem padCoef_last (z : Fin (C + 1) → ℝ) :
    d.padCoef s V (Fin.last C) z = Real.sqrt (V - d.qv s (Fin.init z)) := by
  unfold padCoef
  rw [dif_neg (by simp)]

theorem padCoef_pred : Predictable (d.padCoef s V) := by
  intro k z z' h
  have hinit : ∀ j : Fin C, (j : ℕ) < k → Fin.init z j = Fin.init z' j := fun j hj =>
    h (Fin.castSucc j) (Fin.lt_iff_val_lt_val.mpr (by simpa using hj))
  unfold padCoef
  by_cases hk : (k : ℕ) < C
  · rw [dif_pos hk, dif_pos hk]
    congr 1
    apply d.predictable
    intro j hj
    exact hinit j (Fin.lt_iff_val_lt_val.mp hj)
  · rw [dif_neg hk, dif_neg hk]
    have : Fin.init z = Fin.init z' := funext fun j => hinit j (by have := j.isLt; omega)
    rw [this]

theorem padCoef_meas (k : Fin (C + 1)) : Measurable (d.padCoef s V k) := by
  unfold padCoef
  by_cases hk : (k : ℕ) < C
  · simp only [dif_pos hk]
    exact (d.measurable_fun_pos _ s).comp measurable_init
  · simp only [dif_neg hk]
    exact Real.continuous_sqrt.measurable.comp
      (measurable_const.sub ((d.measurable_qv s).comp measurable_init))

theorem padCoef_sq (hqv : ∀ y, d.qv s y ≤ V) (z : Fin (C + 1) → ℝ) :
    ∑ k, d.padCoef s V k z ^ 2 = V := by
  rw [Fin.sum_univ_castSucc]
  simp only [padCoef_cast, padCoef_last]
  rw [Real.sq_sqrt (sub_nonneg.mpr (hqv _))]
  unfold qv
  ring

/-- Normalised padded coefficients (a one-dimensional frame). -/
def padVec (k : Fin (C + 1)) (z : Fin (C + 1) → ℝ) (_ : Fin 1) : ℝ :=
  d.padCoef s V k z / Real.sqrt V

/-- The normalised padded statistic `M'/√V` is exactly `N(0,1)` under pure noise. -/
theorem padStat_law (hV : 0 < V) (hqv : ∀ y, d.qv s y ≤ V) :
    (gaussC (C + 1)).map (fun z i => ∑ k, d.padVec s V k z i * z k) = gaussC 1 := by
  refine predStat_law _ (fun k z z' h => ?_) (fun k i => (d.padCoef_meas s V k).div_const _)
    (fun z i j => ?_)
  · funext i
    simp only [padVec]
    rw [d.padCoef_pred s V k z z' h]
  · have hij : i = j := Subsingleton.elim _ _
    rw [if_pos hij]
    calc ∑ k, d.padVec s V k z i * d.padVec s V k z j
        = (∑ k, d.padCoef s V k z ^ 2) / V := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [padVec]
          rw [div_mul_div_comm, Real.mul_self_sqrt hV.le, ← sq]
      _ = 1 := by rw [d.padCoef_sq s V hqv, div_self hV.ne']

end Design

/-- **Theorem A'.** Any adaptive design whose read energy is at most `V` on every transcript, and
any level-`α` test of the transcript: the power against the known signal `s` is at most the best
level-`α` power of `N(0,1)` against `N(√V, 1)`. -/
theorem theoremA' (d : Design T C) (s : T → ℝ) (V : ℝ) (hV : 0 < V)
    (hqv : ∀ y, d.qv s y ≤ V) (α : ℝ) (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ α) :
    ∫ x, φ (d.tr x) ∂dataLaw s ≤ oraclePower 1 α (Measure.dirac fun _ => Real.sqrt V) := by
  set X : (Fin (C + 1) → ℝ) → Fin 1 → ℝ := fun z i => ∑ k, d.padVec s V k z i * z k with hXdef
  have hXm : Measurable X :=
    measurable_pi_iff.mpr fun i => Finset.measurable_sum _ fun k _ =>
      ((d.padCoef_meas s V k).div_const _).mul (measurable_pi_apply k)
  have hφ' : IsStatisticalTest fun z : Fin (C + 1) → ℝ => φ (Fin.init z) :=
    ⟨hφ.1.comp measurable_init, fun z => hφ.2 _⟩
  obtain ⟨ψ, hψ, hkey⟩ := reduction_kernel (gaussC (C + 1)) X hXm _ hφ'
  rw [d.padStat_law s V hV hqv] at hkey
  have hsizeEq : ∫ y, ψ y ∂gaussC 1 = ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) := by
    have e1 : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) = ∫ z, φ z ∂gaussC C := by
      rw [← d.map_tr_null, integral_map d.measurable_tr.aemeasurable
        hφ.1.aestronglyMeasurable]
    rw [e1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (hψ.2 y).1)
        hψ.1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (hφ.2 z).1)
        hφ.1.aestronglyMeasurable]
    congr 1
    have h := hkey (fun _ => 1) measurable_const
    simp only [one_mul] at h
    rw [← h, lintegral_split_last C (fun z => ENNReal.ofReal (φ (Fin.init z)))
      (hφ.1.ennreal_ofReal.comp measurable_init)]
    refine lintegral_congr fun y => ?_
    simp only [Fin.init_snoc]
    rw [lintegral_const, measure_univ, mul_one]
  have hpowEq : ∫ y, ψ y ∂gaussVec (fun _ => Real.sqrt V) = ∫ x, φ (d.tr x) ∂dataLaw s := by
    rw [← integral_map d.measurable_tr.aemeasurable hφ.1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (hψ.2 y).1)
        hψ.1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (hφ.2 z).1)
        hφ.1.aestronglyMeasurable]
    congr 1
    rw [(gaussVec_hasDensity _).lintegral_eq, (d.tr_hasDensity s).lintegral_eq,
      ← hkey _ (measurable_oracleLik _).ennreal_ofReal,
      lintegral_split_last C (fun z => ENNReal.ofReal (oracleLik (fun _ => Real.sqrt V) (X z)) *
        ENNReal.ofReal (φ (Fin.init z))) (((measurable_oracleLik _).comp hXm).ennreal_ofReal.mul
        (hφ.1.ennreal_ofReal.comp measurable_init))]
    refine lintegral_congr fun y => ?_
    have hs : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
    have hX : ∀ ζ : ℝ, oracleLik (fun _ => Real.sqrt V) (X (Fin.snoc y ζ)) =
        d.lik s y * Real.exp (Real.sqrt (V - d.qv s y) * ζ - Real.sqrt (V - d.qv s y) ^ 2 / 2) := by
      intro ζ
      unfold oracleLik Design.lik
      rw [← Real.exp_add]
      congr 1
      simp only [hXdef, Design.padVec, Fin.sum_univ_one, Fin.sum_univ_castSucc,
        Design.padCoef_cast, Design.padCoef_last, Fin.init_snoc, Fin.snoc_castSucc,
        Fin.snoc_last]
      have e1 : ∀ a b : ℝ, Real.sqrt V * (a / Real.sqrt V * b) = a * b := fun a b => by
        field_simp
      rw [Real.sq_sqrt hV.le, Real.sq_sqrt (sub_nonneg.mpr (hqv y)), mul_add, Finset.mul_sum]
      simp_rw [e1]
      have hsum : ∑ x, (s (d.pos x y) * y x - s (d.pos x y) ^ 2 / 2) =
          ∑ x, s (d.pos x y) * y x - (∑ x, s (d.pos x y) ^ 2) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_div]
      rw [hsum]
      unfold Design.qv
      ring
    simp_rw [hX, Fin.init_snoc]
    have h2 : ∀ ζ : ℝ, ENNReal.ofReal (d.lik s y * Real.exp (Real.sqrt (V - d.qv s y) * ζ -
        Real.sqrt (V - d.qv s y) ^ 2 / 2)) * ENNReal.ofReal (φ y) =
        (ENNReal.ofReal (d.lik s y) * ENNReal.ofReal (φ y)) *
          ENNReal.ofReal (Real.exp (Real.sqrt (V - d.qv s y) * ζ -
            Real.sqrt (V - d.qv s y) ^ 2 / 2)) := by
      intro ζ
      rw [ENNReal.ofReal_mul (show 0 ≤ d.lik s y from (Real.exp_pos _).le)]
      ring
    simp_rw [h2]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_shift_one, mul_one]
  have hmem : ∫ m, (∫ y, ψ y ∂gaussVec m) ∂Measure.dirac (fun _ : Fin 1 => Real.sqrt V) ∈
      {β | ∃ ψ : (Fin 1 → ℝ) → ℝ, IsStatisticalTest ψ ∧ ∫ y, ψ y ∂gaussC 1 ≤ α ∧
        β = ∫ m, (∫ y, ψ y ∂gaussVec m) ∂Measure.dirac (fun _ : Fin 1 => Real.sqrt V)} :=
    ⟨ψ, hψ, by rw [hsizeEq]; exact hsize, rfl⟩
  have h := le_csSup (oracle_bddAbove 1 α _) hmem
  rw [MeasureTheory.integral_dirac] at h
  rw [← hpowEq]
  exact h

end GwQ7
