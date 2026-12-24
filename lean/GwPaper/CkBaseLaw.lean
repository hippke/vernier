-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkFdCov
import GwPaper.CaGLim
import GwPaper.CaGPi

/-!
# CkBaseLaw: the base vector `(X(0), ∂X(0), X(Δ))` is a centred Gaussian vector with covariance `ckBaseCov Δ`

Every linear functional `Σ t_m ckBase_m` is the pointwise limit (`hX.smooth`, `h = 1/(n+1)`) of `Σ t_m ckFd_m`, which is
`N(0, v_n)` with `v_n → Σ t t ckBaseCov` (`ck_fd_lin_law`, `ck_fd_cov_tendsto`); `ca_gauss_lim` identifies the limit law,
`ca_hasGaussianLaw_of_dual` gives the joint law. Pattern: `CaJetLaw1`/`CaJetLaw` (the jet at 0).

## Plan
* `ck_base_measurable`: value slots `hX.meas`; derivative slots as limits of measurable quotients
  (`measurable_of_tendsto_metrizable` with `h = 1/(n+1)` and `hasFDerivAt` from `hX.smooth`).
* `ck_base_lin_law`: `ca_gauss_lim` with `Y n = Σ t ckFd (1/(n+1))`, limit `Σ t ckBase` (pointwise: the quotient tends to
  `fderiv … 0 e_k`, `HasFDerivAt.tendsto_slope`-type lemma composed with `1/(n+1) → 0`, `≠ 0`), `m n = 0`,
  `v n = (Σ t t E[ckFd ckFd]).toNNReal`, limit by `ck_fd_cov_tendsto` (finite sums of limits, `Real.continuous_toNNReal`).
* `ck_base_gauss`: `ca_hasGaussianLaw_of_dual` (every `L : StrongDual ℝ (ckNoise → ℝ)` is `Σ (L e_m) x_m`).
* `ck_base_mean`, `ck_base_cov`: from the one-dimensional laws: mean of `gaussianReal 0 v` is 0 (`integral_id_gaussianReal`
  pushed through `integral_map`), second moments by polarisation `t = e_m ± e_n` (`variance` of `gaussianReal`).
Expected 150-260 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

lemma ckbl_val {Ω : Type*} (X : Θ → Ω → V4) (Δ : Θ) (h : ℝ) (ω : Ω) (m : ckNoise)
    (hm : ckDirOf m.2 = none) : ckFd X Δ h ω m = X (ckPos Δ m.2) ω m.1 := by
  have hk : m.2 = 0 ∨ m.2 = 4 := by
    by_contra hc
    simp [ckDirOf, hc] at hm
  unfold ckFd ckPos
  rcases hk with hk | hk <;> simp [hk]

lemma ckbl_der {Ω : Type*} (X : Θ → Ω → V4) (Δ : Θ) (h : ℝ) (ω : Ω) (m : ckNoise) (v : Θ)
    (hm : ckDirOf m.2 = some v) :
    ckFd X Δ h ω m = (X (h • v) ω m.1 - X 0 ω m.1) / h := by
  have hk : ¬ (m.2 = 0 ∨ m.2 = 4) := by
    intro hc
    simp [ckDirOf, hc] at hm
  have hv : v = Pi.single ⟨(m.2.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩ 1 := by
    simp only [ckDirOf, hk, ite_false, Option.some.injEq] at hm
    exact hm.symm
  push Not at hk
  unfold ckFd
  simp [hk.1, hk.2, hv]

lemma ckbl_slope (G : Θ → ℝ) (hG : Differentiable ℝ G) (z v : Θ) :
    Tendsto (fun h : ℝ => (G (z + h • v) - G z) / h) (𝓝[≠] 0) (𝓝 (fderiv ℝ G z v)) := by
  have h1 : HasDerivAt (fun h : ℝ => z + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 : HasDerivAt (fun h : ℝ => G (z + h • v)) (fderiv ℝ G z v) 0 := by
    have := (hG (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simp only [zero_smul, add_zero] at this
    exact this
  have := (hasDerivAt_iff_tendsto_slope_zero.1 h2)
  refine this.congr fun h => ?_
  simp [div_eq_inv_mul]

lemma ckbl_fdMemLp (hX : IsMIQField P X) (Δ : Θ) (h : ℝ) (hh : h ≠ 0) (m : ckNoise) :
    MemLp (fun ω => ckFd X Δ h ω m) 2 P := by
  have := hX.isProb
  have hl := ck_fd_lin_law hX Δ hh (Pi.single m 1)
  have e : (fun ω => ∑ q, (Pi.single m 1 : ckNoise → ℝ) q * ckFd X Δ h ω q) =
      fun ω => ckFd X Δ h ω m := by
    funext ω; simp [Pi.single_apply]
  rw [e] at hl
  have hm : Measurable (fun ω => ckFd X Δ h ω m) := (measurable_pi_apply m).comp (ck_fd_measurable hX Δ h)
  have : MemLp (fun x : ℝ => x) 2 (P.map (fun ω => ckFd X Δ h ω m)) := by
    rw [hl]; exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).1 this

lemma ckbl_seq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩

lemma ckbl_tendsto (hX : IsMIQField P X) (Δ : Θ) (ω : Ω) (m : ckNoise) :
    Tendsto (fun h : ℝ => ckFd X Δ h ω m) (𝓝[≠] 0) (𝓝 (ckBase X Δ ω m)) := by
  rcases hm : ckDirOf m.2 with _ | v
  · have hk : m.2 = 0 ∨ m.2 = 4 := by
      by_contra hc
      simp [ckDirOf, hc] at hm
    have : ∀ h : ℝ, ckFd X Δ h ω m = ckBase X Δ ω m := by
      intro h
      rw [ckbl_val X Δ h ω m hm]
      unfold ckBase ckPos
      rcases hk with hk | hk <;> simp [hk]
    simp_rw [this]
    exact tendsto_const_nhds
  · have hk : ¬ (m.2 = 0 ∨ m.2 = 4) := by
      intro hc
      simp [ckDirOf, hc] at hm
    have hv : v = Pi.single ⟨(m.2.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩ 1 := by
      simp only [ckDirOf, hk, ite_false, Option.some.injEq] at hm
      exact hm.symm
    have hG : Differentiable ℝ (fun θ => X θ ω m.1) :=
      ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) m.1).comp (hX.smooth ω)).differentiable (by norm_num)
    have h1 := ckbl_slope _ hG 0 v
    have : ckBase X Δ ω m = fderiv ℝ (fun θ => X θ ω m.1) 0 v := by
      push Not at hk
      unfold ckBase
      simp [hk.1, hk.2, hv]
    rw [this]
    refine h1.congr fun h => ?_
    rw [ckbl_der X Δ h ω m v hm, zero_add]

theorem ck_base_measurable (hX : IsMIQField P X) (Δ : Θ) : Measurable (ckBase X Δ) := by
  refine Measurable.of_eval fun m => ?_
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => ckFd X Δ (1 / ((n : ℝ) + 1)) ω m)
    (fun n => (measurable_pi_apply m).comp (ck_fd_measurable hX Δ _)) ?_
  refine tendsto_pi_nhds.2 fun ω => ?_
  exact (ckbl_tendsto hX Δ ω m).comp ckbl_seq

lemma ckbl_sq (hX : IsMIQField P X) (Δ : Θ) (t : ckNoise → ℝ) (h : ℝ) (hh : h ≠ 0) :
    ∫ ω, (∑ m, t m * ckFd X Δ h ω m) ^ 2 ∂P =
      ∑ m, ∑ n, t m * t n * ∫ ω, ckFd X Δ h ω m * ckFd X Δ h ω n ∂P := by
  have hint : ∀ p q, Integrable (fun ω => ckFd X Δ h ω p * ckFd X Δ h ω q) P :=
    fun p q => (ckbl_fdMemLp hX Δ h hh p).integrable_mul (ckbl_fdMemLp hX Δ h hh q)
  have : (fun ω => (∑ p, t p * ckFd X Δ h ω p) ^ 2) =
      fun ω => ∑ p, ∑ q, t p * t q * (ckFd X Δ h ω p * ckFd X Δ h ω q) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [this]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => (hint p q).const_mul _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => (hint p q).const_mul _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]

lemma ckbl_psd (hX : IsMIQField P X) (Δ : Θ) (t : ckNoise → ℝ) :
    0 ≤ ∑ m, ∑ n, t m * t n * ckBaseCov Δ m n := by
  have hc : Tendsto (fun n : ℕ => ∑ p, ∑ q, t p * t q * ∫ ω, ckFd X Δ (1 / ((n : ℝ) + 1)) ω p *
      ckFd X Δ (1 / ((n : ℝ) + 1)) ω q ∂P) atTop (𝓝 (∑ p, ∑ q, t p * t q * ckBaseCov Δ p q)) :=
    tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ =>
      ((ck_fd_cov_tendsto hX Δ p q).comp ckbl_seq).const_mul _
  refine ge_of_tendsto' hc fun n => ?_
  rw [← ckbl_sq hX Δ t _ (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0)]
  exact integral_nonneg fun ω => sq_nonneg _

theorem ck_base_lin_law (hX : IsMIQField P X) (Δ : Θ) (t : ckNoise → ℝ) :
    P.map (fun ω => ∑ m, t m * ckBase X Δ ω m) =
      gaussianReal 0 (∑ m, ∑ n, t m * t n * ckBaseCov Δ m n).toNNReal := by
  have := hX.isProb
  refine ca_gauss_lim (P := P)
    (Y := fun (n : ℕ) ω => ∑ m, t m * ckFd X Δ (1 / ((n : ℝ) + 1)) ω m)
    (m := fun _ => 0) (m0 := 0)
    (v := fun n => (∑ p, ∑ q, t p * t q * ∫ ω, ckFd X Δ (1 / ((n : ℝ) + 1)) ω p *
      ckFd X Δ (1 / ((n : ℝ) + 1)) ω q ∂P).toNNReal)
    (fun n => (Finset.measurable_sum _ fun p _ =>
      ((measurable_pi_apply p).comp (ck_fd_measurable hX Δ _)).const_mul _).aemeasurable)
    ((Finset.measurable_sum _ fun p _ =>
      ((measurable_pi_apply p).comp (ck_base_measurable hX Δ)).const_mul _).aemeasurable)
    (Eventually.of_forall fun ω => ?_) (fun n => ?_) tendsto_const_nhds ?_
  · exact tendsto_finsetSum _ fun p _ =>
      ((ckbl_tendsto hX Δ ω p).comp ckbl_seq).const_mul _
  · exact ck_fd_lin_law hX Δ (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0) t
  · have hc : Tendsto (fun n : ℕ => ∑ p, ∑ q, t p * t q * ∫ ω, ckFd X Δ (1 / ((n : ℝ) + 1)) ω p *
        ckFd X Δ (1 / ((n : ℝ) + 1)) ω q ∂P) atTop (𝓝 (∑ p, ∑ q, t p * t q * ckBaseCov Δ p q)) :=
      tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ =>
        ((ck_fd_cov_tendsto hX Δ p q).comp ckbl_seq).const_mul _
    simp only [Real.coe_toNNReal', ]
    exact hc.max tendsto_const_nhds

lemma ckbl_dual (L : StrongDual ℝ (ckNoise → ℝ)) (x : ckNoise → ℝ) :
    L x = ∑ p, L (Pi.single p 1) * x p := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : (Pi.single p (x p) : ckNoise → ℝ) = x p • Pi.single p 1 := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem ck_base_gauss (hX : IsMIQField P X) (Δ : Θ) : HasGaussianLaw (ckBase X Δ) P := by
  have := hX.isProb
  refine ca_hasGaussianLaw_of_dual (ck_base_measurable hX Δ).aemeasurable fun L => ?_
  refine ⟨(∑ p, ∑ q, L (Pi.single p 1) * L (Pi.single q 1) * ckBaseCov Δ p q).toNNReal, ?_⟩
  have : (fun ω => L (ckBase X Δ ω)) = fun ω => ∑ p, L (Pi.single p 1) * ckBase X Δ ω p :=
    funext fun ω => ckbl_dual L _
  rw [this]
  exact ck_base_lin_law hX Δ _

lemma ckbl_memLp (hX : IsMIQField P X) (Δ : Θ) (p : ckNoise) :
    MemLp (fun ω => ckBase X Δ ω p) 2 P := by
  have := (ck_base_gauss hX Δ).map_fun
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ckNoise => ℝ) p)
  exact this.memLp_two

theorem ck_base_mean (hX : IsMIQField P X) (Δ : Θ) (m : ckNoise) : ∫ ω, ckBase X Δ ω m ∂P = 0 := by
  have := hX.isProb
  have h := ck_base_lin_law hX Δ (Pi.single m 1)
  have e : (fun ω => ∑ q, (Pi.single m 1 : ckNoise → ℝ) q * ckBase X Δ ω q) =
      fun ω => ckBase X Δ ω m := by
    funext ω; simp [Pi.single_apply]
  rw [e] at h
  have hm : Measurable (fun ω => ckBase X Δ ω m) := (measurable_pi_apply m).comp (ck_base_measurable hX Δ)
  have h1 := integral_map (μ := P) (φ := fun ω => ckBase X Δ ω m) hm.aemeasurable
    (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [h, integral_id_gaussianReal] at h1
  exact h1.symm

lemma ckbl_sec (hX : IsMIQField P X) (Δ : Θ) (t : ckNoise → ℝ) :
    ∫ ω, (∑ p, t p * ckBase X Δ ω p) ^ 2 ∂P = ∑ p, ∑ q, t p * t q * ckBaseCov Δ p q := by
  have := hX.isProb
  have h := ck_base_lin_law hX Δ t
  have hm : Measurable (fun ω => ∑ p, t p * ckBase X Δ ω p) :=
    Finset.measurable_sum _ fun p _ => ((measurable_pi_apply p).comp (ck_base_measurable hX Δ)).const_mul _
  have h1 := integral_map (μ := P) (φ := fun ω => ∑ p, t p * ckBase X Δ ω p) hm.aemeasurable
    (f := fun x : ℝ => x ^ 2) (by fun_prop)
  rw [h] at h1
  rw [← h1]
  have h2 : Var[id; gaussianReal 0 (∑ p, ∑ q, t p * t q * ckBaseCov Δ p q).toNNReal] =
      (∑ p, ∑ q, t p * t q * ckBaseCov Δ p q).toNNReal := variance_id_gaussianReal
  rw [variance_of_integral_eq_zero aemeasurable_id (by simpa using integral_id_gaussianReal)] at h2
  simp only [id] at h2
  rw [h2, Real.coe_toNNReal _ (ckbl_psd hX Δ t)]

theorem ck_base_cov (hX : IsMIQField P X) (Δ : Θ) (m n : ckNoise) :
    ∫ ω, ckBase X Δ ω m * ckBase X Δ ω n ∂P = ckBaseCov Δ m n := by
  have := hX.isProb
  have hsym : ∀ a b, ckBaseCov Δ a b = ckBaseCov Δ b a := by
    intro a b
    refine tendsto_nhds_unique (ck_fd_cov_tendsto hX Δ a b) ?_
    have := ck_fd_cov_tendsto hX Δ b a
    simpa only [mul_comm] using this
  have e1 : ∀ a, ∫ ω, ckBase X Δ ω a * ckBase X Δ ω a ∂P = ckBaseCov Δ a a := by
    intro a
    have := ckbl_sec hX Δ (Pi.single a 1)
    simp [Pi.single_apply, sq] at this
    exact this
  by_cases hpq : m = n
  · subst hpq; exact e1 m
  · have hi : ∀ a b, Integrable (fun ω => ckBase X Δ ω a * ckBase X Δ ω b) P :=
      fun a b => (ckbl_memLp hX Δ a).integrable_mul (ckbl_memLp hX Δ b)
    have h := ckbl_sec hX Δ (Pi.single m 1 + Pi.single n 1)
    have hs : ∀ ω : Ω, ∑ a, ((Pi.single m 1 + Pi.single n 1 : ckNoise → ℝ)) a * ckBase X Δ ω a =
        ckBase X Δ ω m + ckBase X Δ ω n := by
      intro ω
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e2 : (fun ω => (∑ a, ((Pi.single m 1 + Pi.single n 1 : ckNoise → ℝ)) a * ckBase X Δ ω a) ^ 2) =
        fun ω => (ckBase X Δ ω m * ckBase X Δ ω m + ckBase X Δ ω n * ckBase X Δ ω n) +
          2 * (ckBase X Δ ω m * ckBase X Δ ω n) := by
      funext ω
      rw [hs ω]
      ring
    have hI1 : Integrable (fun ω => ckBase X Δ ω m * ckBase X Δ ω m + ckBase X Δ ω n * ckBase X Δ ω n) P :=
      (hi m m).add (hi n n)
    have hI2 : Integrable (fun ω => 2 * (ckBase X Δ ω m * ckBase X Δ ω n)) P := (hi m n).const_mul 2
    have hI3 := integral_add (μ := P) hI1 hI2
    have hI4 := integral_add (μ := P) (hi m m) (hi n n)
    rw [e2, hI3, hI4, integral_const_mul, e1, e1] at h
    have e3 : ∑ a, ∑ b, ((Pi.single m 1 + Pi.single n 1 : ckNoise → ℝ)) a *
        ((Pi.single m 1 + Pi.single n 1 : ckNoise → ℝ)) b * ckBaseCov Δ a b =
        ckBaseCov Δ m m + ckBaseCov Δ n n + ckBaseCov Δ m n + ckBaseCov Δ n m := by
      simp [Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, hpq, Ne.symm hpq]
      ring
    rw [e3, hsym n m] at h
    linarith

end GwPaper.Cr
