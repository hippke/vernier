-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaJetLaw1
import GwPaper.CaGPi

/-!
# Ca: the jet is a centred Gaussian vector with covariance `jetCov`

**Plan.**
* `ca_jet_gaussian_aux`: `ca_hasGaussianLaw_of_dual`; a functional `L` on `JetIdx → ℝ` is `Σ_p t p x p` with
  `t p = L (Pi.single p 1)` (`map_sum`, `pi_eq_sum_univ`); `ca_jet_lin_law`.
* `ca_jet_mean_aux`: `ca_jet_lin_law` with `t = Pi.single p 1`; `integral_map`, `integral_id_gaussianReal`.
* `ca_jet_cov_aux`: symmetry `jetCov p q = jetCov q p` as a limit of symmetric quantities (`ca_jetQ_cov_tendsto`,
  `mul_comm`, `tendsto_nhds_unique`); second moments from `ca_jet_lin_law` with `t = e_p`, `e_q`, `e_p + e_q`
  (`∫ x² d N(0, v) = v`: `variance_id_gaussianReal` with mean 0) and polarisation (integrability from
  `HasGaussianLaw.memLp_two` of `ca_jet_gaussian_aux` and `MemLp.integrable_mul`). For `p = q` use `t = e_p` directly.
  About 120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

/-- Index of the field evaluations entering the difference-quotient jet. -/
abbrev cajlxIdx := Σ p : JetIdx, Finset (Fin (jetOrd p.2))

/-- Evaluation point. -/
def cajlxPt (h : ℝ) (u : cajlxIdx) : Θ := h • ∑ k ∈ u.2, jetDirs u.1.2 k

/-- Coefficient of the evaluation. -/
def cajlxCoef (t : JetIdx → ℝ) (h : ℝ) (u : cajlxIdx) : ℝ :=
  t u.1 * ((h ^ jetOrd u.1.2)⁻¹ * (-1 : ℝ) ^ (jetOrd u.1.2 - u.2.card))

lemma cajlx_rep {Ω : Type*} (X : Θ → Ω → V4) (h : ℝ) (ω : Ω) (p : JetIdx) :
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

lemma cajlx_sum {Ω : Type*} (X : Θ → Ω → V4) (t : JetIdx → ℝ) (h : ℝ) (ω : Ω) :
    ∑ p, t p * caJetQ X h ω p = ∑ u : cajlxIdx, cajlxCoef t h u * X (cajlxPt h u) ω u.1.1 := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cajlx_rep, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [cajlxCoef, cajlxPt]
  ring

lemma cajlx_meas {Ω : Type*} [MeasurableSpace Ω] {X : Θ → Ω → V4} (hm : ∀ θ, Measurable (X θ))
    (t : JetIdx → ℝ) (h : ℝ) : Measurable (fun ω => ∑ p, t p * caJetQ X h ω p) := by
  have : (fun ω => ∑ p, t p * caJetQ X h ω p) =
      fun ω => ∑ u : cajlxIdx, cajlxCoef t h u * X (cajlxPt h u) ω u.1.1 :=
    funext (cajlx_sum X t h)
  rw [this]
  refine Finset.measurable_sum _ fun u _ => ?_
  exact ((measurable_pi_apply u.1.1).comp (hm _)).const_mul _

lemma cajlx_proc (hX : IsMIQField P X) (t : JetIdx → ℝ) (h : ℝ) :
    IsGaussianProcess (fun (u : cajlxIdx) ω => cajlxCoef t h u * X (cajlxPt h u) ω u.1.1) P := by
  have h1 := (hX.gaussian.comp_right (cajlxPt h))
  have h2 := h1.comp_left (fun u : cajlxIdx =>
    (cajlxCoef t h u) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) u.1.1))
  exact h2

lemma cajlx_gauss (hX : IsMIQField P X) (t : JetIdx → ℝ) (h : ℝ) :
    HasGaussianLaw (fun ω => ∑ p, t p * caJetQ X h ω p) P := by
  have := (cajlx_proc hX t h).hasGaussianLaw_fun_sum (I := Finset.univ)
  simpa only [cajlx_sum] using this

lemma cajlx_mean (hX : IsMIQField P X) (t : JetIdx → ℝ) (h : ℝ) :
    ∫ ω, ∑ p, t p * caJetQ X h ω p ∂P = 0 := by
  have hi : ∀ (θ : Θ) (i : Fin 4), Integrable (fun ω => X θ ω i) P := fun θ i =>
    ((hX.gaussian.hasGaussianLaw_eval θ).map_fun
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)).integrable
  simp_rw [cajlx_sum]
  rw [integral_finsetSum _ (fun u _ => (hi _ _).const_mul _)]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [integral_const_mul, hX.mean_zero, mul_zero]

lemma cajlx_Q_memLp (hX : IsMIQField P X) (h : ℝ) (p : JetIdx) :
    MemLp (fun ω => caJetQ X h ω p) 2 P := by
  have := (cajlx_gauss hX (Pi.single p 1) h).memLp_two
  simpa [Pi.single_apply] using this

lemma cajlx_var (hX : IsMIQField P X) (t : JetIdx → ℝ) (h : ℝ) :
    Var[fun ω => ∑ p, t p * caJetQ X h ω p; P] =
      ∑ p, ∑ q, t p * t q * ∫ ω, caJetQ X h ω p * caJetQ X h ω q ∂P := by
  have := hX.isProb
  have hg := cajlx_gauss hX t h
  rw [variance_eq_sub hg.memLp_two, cajlx_mean hX t h]
  have hint : ∀ p q, Integrable (fun ω => caJetQ X h ω p * caJetQ X h ω q) P :=
    fun p q => (cajlx_Q_memLp hX h p).integrable_mul (cajlx_Q_memLp hX h q)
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

lemma cajlx_seq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩

lemma cajl_dual (L : StrongDual ℝ (JetIdx → ℝ)) (x : JetIdx → ℝ) :
    L x = ∑ p, L (Pi.single p 1) * x p := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : (Pi.single p (x p) : JetIdx → ℝ) = x p • Pi.single p 1 := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- Quadratic form of the jet covariance is nonnegative. -/
lemma cajl_psd (hX : IsMIQField P X) (t : JetIdx → ℝ) :
    0 ≤ ∑ p, ∑ q, t p * t q * jetCov p q := by
  have := hX.isProb
  have hc : Tendsto (fun n : ℕ => ∑ p, ∑ q, t p * t q * ∫ ω, caJetQ X (1 / ((n : ℝ) + 1)) ω p *
      caJetQ X (1 / ((n : ℝ) + 1)) ω q ∂P) atTop (𝓝 (∑ p, ∑ q, t p * t q * jetCov p q)) :=
    tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ =>
      ((ca_jetQ_cov_tendsto hX p q).comp cajlx_seq).const_mul _
  refine ge_of_tendsto' hc fun n => ?_
  rw [← cajlx_var hX t]
  exact variance_nonneg _ _

theorem ca_jet_gaussian_aux (hX : IsMIQField P X) : HasGaussianLaw (jetVec X) P := by
  have := hX.isProb
  refine ca_hasGaussianLaw_of_dual (ca_jetVec_meas hX).aemeasurable fun L => ?_
  refine ⟨(∑ p, ∑ q, L (Pi.single p 1) * L (Pi.single q 1) * jetCov p q).toNNReal, ?_⟩
  have : (fun ω => L (jetVec X ω)) = fun ω => ∑ p, L (Pi.single p 1) * jetVec X ω p :=
    funext fun ω => cajl_dual L _
  rw [this]
  exact ca_jet_lin_law hX _

lemma cajl_memLp (hX : IsMIQField P X) (p : JetIdx) : MemLp (fun ω => jetVec X ω p) 2 P := by
  have := (ca_jet_gaussian_aux hX).map_fun
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx => ℝ) p)
  exact this.memLp_two

theorem ca_jet_mean_aux (hX : IsMIQField P X) (p : JetIdx) : ∫ ω, jetVec X ω p ∂P = 0 := by
  have := hX.isProb
  have h := ca_jet_lin_law hX (Pi.single p 1)
  have e : (fun ω => ∑ q, (Pi.single p 1 : JetIdx → ℝ) q * jetVec X ω q) = fun ω => jetVec X ω p := by
    funext ω; simp [Pi.single_apply]
  rw [e] at h
  have hm : Measurable (fun ω => jetVec X ω p) := (measurable_pi_apply p).comp (ca_jetVec_meas hX)
  have h1 := integral_map (μ := P) (φ := fun ω => jetVec X ω p) hm.aemeasurable
    (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [h, integral_id_gaussianReal] at h1
  exact h1.symm

/-- Second moment of a linear functional of the jet. -/
lemma cajl_sec (hX : IsMIQField P X) (t : JetIdx → ℝ) :
    ∫ ω, (∑ p, t p * jetVec X ω p) ^ 2 ∂P = ∑ p, ∑ q, t p * t q * jetCov p q := by
  have := hX.isProb
  have h := ca_jet_lin_law hX t
  have hm : Measurable (fun ω => ∑ p, t p * jetVec X ω p) :=
    Finset.measurable_sum _ fun p _ => ((measurable_pi_apply p).comp (ca_jetVec_meas hX)).const_mul _
  have h1 := integral_map (μ := P) (φ := fun ω => ∑ p, t p * jetVec X ω p) hm.aemeasurable
    (f := fun x : ℝ => x ^ 2) (by fun_prop)
  rw [h] at h1
  rw [← h1]
  have h2 : Var[id; gaussianReal 0 (∑ p, ∑ q, t p * t q * jetCov p q).toNNReal] =
      (∑ p, ∑ q, t p * t q * jetCov p q).toNNReal := variance_id_gaussianReal
  rw [variance_of_integral_eq_zero aemeasurable_id (by simpa using integral_id_gaussianReal)] at h2
  simp only [id] at h2
  rw [h2, Real.coe_toNNReal _ (cajl_psd hX t)]

theorem ca_jet_cov_aux (hX : IsMIQField P X) (p q : JetIdx) :
    ∫ ω, jetVec X ω p * jetVec X ω q ∂P = jetCov p q := by
  have := hX.isProb
  have hsym : ∀ a b, jetCov a b = jetCov b a := by
    intro a b
    refine tendsto_nhds_unique (ca_jetQ_cov_tendsto hX a b) ?_
    have := ca_jetQ_cov_tendsto hX b a
    simpa only [mul_comm] using this
  have e1 : ∀ a, ∫ ω, jetVec X ω a * jetVec X ω a ∂P = jetCov a a := by
    intro a
    have := cajl_sec hX (Pi.single a 1)
    simpa [Pi.single_apply, sq]  using this
  by_cases hpq : p = q
  · subst hpq; exact e1 p
  · have hi : ∀ a b, Integrable (fun ω => jetVec X ω a * jetVec X ω b) P :=
      fun a b => (cajl_memLp hX a).integrable_mul (cajl_memLp hX b)
    have h := cajl_sec hX (Pi.single p 1 + Pi.single q 1)
    have hs : ∀ ω : Ω, ∑ a, ((Pi.single p 1 + Pi.single q 1 : JetIdx → ℝ)) a * jetVec X ω a =
        jetVec X ω p + jetVec X ω q := by
      intro ω
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e2 : (fun ω => (∑ a, ((Pi.single p 1 + Pi.single q 1 : JetIdx → ℝ)) a * jetVec X ω a) ^ 2) =
        fun ω => (jetVec X ω p * jetVec X ω p + jetVec X ω q * jetVec X ω q) +
          2 * (jetVec X ω p * jetVec X ω q) := by
      funext ω
      rw [hs ω]
      ring
    have hI1 : Integrable (fun ω => jetVec X ω p * jetVec X ω p + jetVec X ω q * jetVec X ω q) P :=
      (hi p p).add (hi q q)
    have hI2 : Integrable (fun ω => 2 * (jetVec X ω p * jetVec X ω q)) P := (hi p q).const_mul 2
    have hI3 := integral_add (μ := P) hI1 hI2
    have hI4 := integral_add (μ := P) (hi p p) (hi q q)
    rw [e2, hI3, hI4, integral_const_mul, e1, e1] at h
    have e3 : ∑ a, ∑ b, ((Pi.single p 1 + Pi.single q 1 : JetIdx → ℝ)) a *
        ((Pi.single p 1 + Pi.single q 1 : JetIdx → ℝ)) b * jetCov a b =
        jetCov p p + jetCov q q + jetCov p q + jetCov q p := by
      simp [Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, hpq, Ne.symm hpq]
      ring
    rw [e3, hsym q p] at h
    linarith

end GwPaper.Cr
