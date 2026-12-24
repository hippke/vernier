-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaJetDiff
import GwPaper.CaJetCov
import GwPaper.CaGLim

/-!
# Ca: every linear functional of the jet is a centred Gaussian with variance `tᵀ J t`

**Plan.**
* `ca_jetVec_meas`: `jetVec X` is the pointwise limit of the measurable `caJetQ X (1/(n+1))` (`ca_jetQ_tendsto`
  composed with `1/(n+1) → 0`, `≠ 0`: `tendsto_one_div_add_atTop_nhds_zero_nat` + `tendsto_nhdsWithin_iff`);
  `measurable_of_tendsto_metrizable`, `measurable_pi_lambda`.
* `ca_jet_lin_law`: for `h ≠ 0`, `Y_h = Σ_p t p · caJetQ X h · p` is a finite linear combination of field values at
  the finitely many points `0, h e_k, h e_k + h e_l`: by `hX.gaussian.hasGaussianLaw` on that finset and
  `HasGaussianLaw.map` with a linear functional, `Y_h` is Gaussian (`HasGaussianLaw.map_eq_gaussianReal`) with mean 0
  (`hX.mean_zero`, linearity) and variance `v_h = Σ_{p,q} t p t q E[Q_p Q_q]` (`variance` = second moment). Along
  `h_n = 1/(n+1)`: `Y_{h_n} → Σ t p jetVec p` pointwise (`ca_jetQ_tendsto`), `v_{h_n} → Σ t t jetCov`
  (`ca_jetQ_cov_tendsto`, finite sums of limits); `ca_gauss_lim` (with `v0 = (Σ t t J).toNNReal`, the limit is
  `≥ 0` as a limit of variances: `ge_of_tendsto'`). About 150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

/-- Index of the field evaluations entering the difference-quotient jet. -/
abbrev cajl1Idx := Σ p : JetIdx, Finset (Fin (jetOrd p.2))

/-- Evaluation point. -/
def cajl1Pt (h : ℝ) (u : cajl1Idx) : Θ := h • ∑ k ∈ u.2, jetDirs u.1.2 k

/-- Coefficient of the evaluation. -/
def cajl1Coef (t : JetIdx → ℝ) (h : ℝ) (u : cajl1Idx) : ℝ :=
  t u.1 * ((h ^ jetOrd u.1.2)⁻¹ * (-1 : ℝ) ^ (jetOrd u.1.2 - u.2.card))

lemma cajl1_rep {Ω : Type*} (X : Θ → Ω → V4) (h : ℝ) (ω : Ω) (p : JetIdx) :
    caJetQ X h ω p = (h ^ jetOrd p.2)⁻¹ * ∑ s : Finset (Fin (jetOrd p.2)),
      (-1 : ℝ) ^ (jetOrd p.2 - s.card) * X (h • ∑ k ∈ s, jetDirs p.2 k) ω p.1 := by
  obtain ⟨c, a⟩ := p
  rcases a with u | k | ⟨k, l⟩
  · have hs : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    show X 0 ω c = (h ^ 0)⁻¹ * ∑ s : Finset (Fin 0),
      (-1 : ℝ) ^ (0 - s.card) * X (h • ∑ k ∈ s, (Fin.elim0 : Fin 0 → Θ) k) ω c
    rw [hs]
    simp
  · have hs : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    show (X (h • Pi.single k 1) ω c - X 0 ω c) / h = (h ^ 1)⁻¹ * ∑ s : Finset (Fin 1),
      (-1 : ℝ) ^ (1 - s.card) * X (h • ∑ k' ∈ s, (fun _ => Pi.single k 1 : Fin 1 → Θ) k') ω c
    rw [hs, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Finset.sum_singleton,
      smul_zero, pow_one, pow_zero, Nat.sub_zero, Nat.sub_self, one_mul, neg_one_mul]
    ring
  · have hs : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    show (X (h • Pi.single k 1 + h • Pi.single l 1) ω c - X (h • Pi.single k 1) ω c -
        X (h • Pi.single l 1) ω c + X 0 ω c) / h ^ 2 = (h ^ 2)⁻¹ * ∑ s : Finset (Fin 2),
      (-1 : ℝ) ^ (2 - s.card) * X (h • ∑ k' ∈ s, (![Pi.single k 1, Pi.single l 1] : Fin 2 → Θ) k') ω c
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [smul_add, Finset.card_insert_of_notMem]
    ring

lemma cajl1_sum {Ω : Type*} (X : Θ → Ω → V4) (t : JetIdx → ℝ) (h : ℝ) (ω : Ω) :
    ∑ p, t p * caJetQ X h ω p = ∑ u : cajl1Idx, cajl1Coef t h u * X (cajl1Pt h u) ω u.1.1 := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cajl1_rep, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [cajl1Coef, cajl1Pt]
  ring

lemma cajl1_meas {Ω : Type*} [MeasurableSpace Ω] {X : Θ → Ω → V4} (hm : ∀ θ, Measurable (X θ))
    (t : JetIdx → ℝ) (h : ℝ) : Measurable (fun ω => ∑ p, t p * caJetQ X h ω p) := by
  have : (fun ω => ∑ p, t p * caJetQ X h ω p) =
      fun ω => ∑ u : cajl1Idx, cajl1Coef t h u * X (cajl1Pt h u) ω u.1.1 :=
    funext (cajl1_sum X t h)
  rw [this]
  refine Finset.measurable_sum _ fun u _ => ?_
  exact ((measurable_pi_apply u.1.1).comp (hm _)).const_mul _

lemma cajl1_proc (hX : IsMIQField P X) (t : JetIdx → ℝ) (h : ℝ) :
    IsGaussianProcess (fun (u : cajl1Idx) ω => cajl1Coef t h u * X (cajl1Pt h u) ω u.1.1) P := by
  have h1 := (hX.gaussian.comp_right (cajl1Pt h))
  have h2 := h1.comp_left (fun u : cajl1Idx =>
    (cajl1Coef t h u) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) u.1.1))
  exact h2

lemma cajl1_gauss (hX : IsMIQField P X) (t : JetIdx → ℝ) (h : ℝ) :
    HasGaussianLaw (fun ω => ∑ p, t p * caJetQ X h ω p) P := by
  have := (cajl1_proc hX t h).hasGaussianLaw_fun_sum (I := Finset.univ)
  simpa only [cajl1_sum] using this

lemma cajl1_mean (hX : IsMIQField P X) (t : JetIdx → ℝ) (h : ℝ) :
    ∫ ω, ∑ p, t p * caJetQ X h ω p ∂P = 0 := by
  have hi : ∀ (θ : Θ) (i : Fin 4), Integrable (fun ω => X θ ω i) P := fun θ i =>
    ((hX.gaussian.hasGaussianLaw_eval θ).map_fun
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)).integrable
  simp_rw [cajl1_sum]
  rw [integral_finsetSum _ (fun u _ => (hi _ _).const_mul _)]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [integral_const_mul, hX.mean_zero, mul_zero]

lemma cajl1_Q_memLp (hX : IsMIQField P X) (h : ℝ) (p : JetIdx) :
    MemLp (fun ω => caJetQ X h ω p) 2 P := by
  have := (cajl1_gauss hX (Pi.single p 1) h).memLp_two
  simpa [Pi.single_apply] using this

lemma cajl1_var (hX : IsMIQField P X) (t : JetIdx → ℝ) (h : ℝ) :
    Var[fun ω => ∑ p, t p * caJetQ X h ω p; P] =
      ∑ p, ∑ q, t p * t q * ∫ ω, caJetQ X h ω p * caJetQ X h ω q ∂P := by
  have := hX.isProb
  have hg := cajl1_gauss hX t h
  rw [variance_eq_sub hg.memLp_two, cajl1_mean hX t h]
  have hint : ∀ p q, Integrable (fun ω => caJetQ X h ω p * caJetQ X h ω q) P :=
    fun p q => (cajl1_Q_memLp hX h p).integrable_mul (cajl1_Q_memLp hX h q)
  have : (fun ω => (∑ p, t p * caJetQ X h ω p) ^ 2) =
      fun ω => ∑ p, ∑ q, t p * t q * (caJetQ X h ω p * caJetQ X h ω q) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [Pi.pow_apply, this]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => (hint p q).const_mul _)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => (hint p q).const_mul _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]

lemma cajl1_Q_meas (hX : IsMIQField P X) (h : ℝ) (p : JetIdx) :
    Measurable (fun ω => caJetQ X h ω p) := by
  have := cajl1_meas hX.meas (Pi.single p 1) h
  simpa [Pi.single_apply] using this

lemma cajl1_seq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩

theorem ca_jetVec_meas (hX : IsMIQField P X) : Measurable (jetVec X) := by
  refine Measurable.of_eval fun p => ?_
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => caJetQ X (1 / ((n : ℝ) + 1)) ω p)
    (fun n => cajl1_Q_meas hX _ p) ?_
  refine tendsto_pi_nhds.2 fun ω => ?_
  exact (ca_jetQ_tendsto hX.smooth ω p).comp cajl1_seq

theorem ca_jet_lin_law (hX : IsMIQField P X) (t : JetIdx → ℝ) :
    P.map (fun ω => ∑ p, t p * jetVec X ω p) =
      gaussianReal 0 (∑ p, ∑ q, t p * t q * jetCov p q).toNNReal := by
  have := hX.isProb
  refine ca_gauss_lim (P := P)
    (Y := fun (n : ℕ) ω => ∑ p, t p * caJetQ X (1 / ((n : ℝ) + 1)) ω p)
    (m := fun _ => 0) (m0 := 0)
    (v := fun n => (∑ p, ∑ q, t p * t q * ∫ ω, caJetQ X (1 / ((n : ℝ) + 1)) ω p *
      caJetQ X (1 / ((n : ℝ) + 1)) ω q ∂P).toNNReal)
    (fun n => (cajl1_meas hX.meas t _).aemeasurable)
    ((Finset.measurable_sum _ fun p _ => (((measurable_pi_apply p).comp (ca_jetVec_meas hX))).const_mul _).aemeasurable)
    (Eventually.of_forall fun ω => ?_) (fun n => ?_) tendsto_const_nhds ?_
  · exact tendsto_finsetSum _ fun p _ =>
      ((ca_jetQ_tendsto hX.smooth ω p).comp cajl1_seq).const_mul _
  · rw [(cajl1_gauss hX t _).map_eq_gaussianReal, cajl1_mean hX, cajl1_var hX]
  · have hc : Tendsto (fun n : ℕ => ∑ p, ∑ q, t p * t q * ∫ ω, caJetQ X (1 / ((n : ℝ) + 1)) ω p *
        caJetQ X (1 / ((n : ℝ) + 1)) ω q ∂P) atTop (𝓝 (∑ p, ∑ q, t p * t q * jetCov p q)) :=
      tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ =>
        ((ca_jetQ_cov_tendsto hX p q).comp cajl1_seq).const_mul _
    simp only [Real.coe_toNNReal', ]
    exact hc.max tendsto_const_nhds

end GwPaper.Cr
