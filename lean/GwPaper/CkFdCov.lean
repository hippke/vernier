-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkFdLaw
import GwPaper.CaFinDiff
import GwPaper.CaGam

/-!
# CkFdCov: convergence of the finite-difference covariances (deterministic)

`E[ckFd_m ckFd_n] → ckBaseCov Δ m n` as `h → 0`, `h ≠ 0`: each entry is `ckC` at fixed points (value-value),
a first difference quotient of `ckC` (value-derivative: derivative of `C(θ' - θ)` in one argument), or a second mixed
difference quotient (derivative-derivative), and `ckC` is `C²` (`ca_Rcov_contDiff`). Pattern: `ca_jetQ_cov_tendsto`.

## Plan
* `ck_fd_cov`: by `hX.cov` (four terms per quotient) rewrite `∫ ckFd_m ckFd_n` as an explicit expression in `ckC`
  (`ckC c c' (θ' - θ) = Rcov (gam (θ' - θ)) c c'`).
* Value-derivative: `(C(h e_k - z) - C(-z))/h → DC(-z)[e_k]` style limits by `HasFDerivAt.tendsto_slope`-type lemmas or
  `ca_iterDiff_tendsto` with `n = 1` (composition with `θ ↦ ± θ + const`, sign bookkeeping as in `ckBaseCov`).
* Derivative-derivative at the same point 0: `(C(h(e_l - e_k)) - C(h e_l) - C(-h e_k) + C 0)/h² → -D²C(0)[e_k, e_l]`
  (`ca_iterDiff_tendsto` with `n = 2` along `v = (-e_k, e_l)`, `ContDiff.iteratedFDeriv` → `fderiv (fderiv)` identity
  `iteratedFDeriv_two_apply`).
* Assemble the 25 block cases by `rcases` on `m.2, n.2` and `ckDirOf` (`decide` on `Fin 5`).
Expected 150-280 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

lemma ckfc_memLp (hX : IsMIQField P X) (θ : Θ) (i : Fin 4) : MemLp (fun ω => X θ ω i) 2 P :=
  ((hX.gaussian.hasGaussianLaw_eval θ).map_fun
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)).memLp_two

lemma ckfc_int (hX : IsMIQField P X) (θ θ' : Θ) (i j : Fin 4) :
    Integrable (fun ω => X θ ω i * X θ' ω j) P :=
  (ckfc_memLp hX θ i).integrable_mul (ckfc_memLp hX θ' j)

lemma ckfc_cov (hX : IsMIQField P X) (θ θ' : Θ) (i j : Fin 4) :
    ∫ ω, X θ ω i * X θ' ω j ∂P = ckC i j (θ' - θ) := hX.cov θ θ' i j

lemma ckfc_vd (hX : IsMIQField P X) (h : ℝ) (c c' : Fin 4) (v p : Θ) :
    ∫ ω, ((X (h • v) ω c - X 0 ω c) / h) * X p ω c' ∂P =
      (ckC c c' (p - h • v) - ckC c c' (p - 0)) / h := by
  have := hX.isProb
  have : (fun ω => ((X (h • v) ω c - X 0 ω c) / h) * X p ω c') =
      fun ω => h⁻¹ * (X (h • v) ω c * X p ω c' - X 0 ω c * X p ω c') := by
    funext ω; ring
  rw [this, integral_const_mul, integral_sub (ckfc_int hX _ _ _ _) (ckfc_int hX _ _ _ _),
    ckfc_cov hX, ckfc_cov hX]
  ring

lemma ckfc_dv (hX : IsMIQField P X) (h : ℝ) (c c' : Fin 4) (w p : Θ) :
    ∫ ω, X p ω c * ((X (h • w) ω c' - X 0 ω c') / h) ∂P =
      (ckC c c' (h • w - p) - ckC c c' (0 - p)) / h := by
  have := hX.isProb
  have : (fun ω => X p ω c * ((X (h • w) ω c' - X 0 ω c') / h)) =
      fun ω => h⁻¹ * (X p ω c * X (h • w) ω c' - X p ω c * X 0 ω c') := by
    funext ω; ring
  rw [this, integral_const_mul, integral_sub (ckfc_int hX _ _ _ _) (ckfc_int hX _ _ _ _),
    ckfc_cov hX, ckfc_cov hX]
  ring

lemma ckfc_comb {f1 f2 f3 f4 : Ω → ℝ} (h1 : Integrable f1 P) (h2 : Integrable f2 P)
    (h3 : Integrable f3 P) (h4 : Integrable f4 P) :
    ∫ ω, (f1 ω - f2 ω - f3 ω + f4 ω) ∂P = ∫ ω, f1 ω ∂P - ∫ ω, f2 ω ∂P - ∫ ω, f3 ω ∂P + ∫ ω, f4 ω ∂P := by
  rw [integral_add (f := fun ω => f1 ω - f2 ω - f3 ω) (g := f4) ((h1.sub h2).sub h3) h4,
    integral_sub (f := fun ω => f1 ω - f2 ω) (g := f3) (h1.sub h2) h3,
    integral_sub (f := f1) (g := f2) h1 h2]

lemma ckfc_dd (hX : IsMIQField P X) (h : ℝ) (c c' : Fin 4) (v w : Θ) :
    ∫ ω, ((X (h • v) ω c - X 0 ω c) / h) * ((X (h • w) ω c' - X 0 ω c') / h) ∂P =
      (ckC c c' (h • w - h • v) - ckC c c' (0 - h • v) - ckC c c' (h • w - 0)
        + ckC c c' (0 - 0)) / h ^ 2 := by
  have := hX.isProb
  have : (fun ω => ((X (h • v) ω c - X 0 ω c) / h) * ((X (h • w) ω c' - X 0 ω c') / h)) =
      fun ω => (h ^ 2)⁻¹ * (X (h • v) ω c * X (h • w) ω c' - X (h • v) ω c * X 0 ω c'
        - X 0 ω c * X (h • w) ω c' + X 0 ω c * X 0 ω c') := by
    funext ω; ring
  rw [this, integral_const_mul, ckfc_comb (ckfc_int hX _ _ _ _) (ckfc_int hX _ _ _ _)
    (ckfc_int hX _ _ _ _) (ckfc_int hX _ _ _ _), ckfc_cov hX, ckfc_cov hX, ckfc_cov hX, ckfc_cov hX]
  ring

lemma ckfc_slope (G : Θ → ℝ) (hG : Differentiable ℝ G) (z v : Θ) :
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

lemma ckfc_dd_lim (G : Θ → ℝ) (hG : ContDiff ℝ 2 G) (v w : Θ) :
    Tendsto (fun h : ℝ => (G (h • w - h • v) - G (0 - h • v) - G (h • w - 0) + G (0 - 0)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (-(fderiv ℝ (fun y => fderiv ℝ G y w) (0 - 0) v))) := by
  rw [show ((0 : Θ) - 0) = 0 from sub_self 0]
  have hl := ca_iterDiff_tendsto 2 G hG 0 ![-v, w]
  have hs : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hD : iteratedFDeriv ℝ 2 G 0 ![-v, w] = -(fderiv ℝ (fun y => fderiv ℝ G y w) 0 v) := by
    rw [iteratedFDeriv_two_apply]
    have hd : DifferentiableAt ℝ (fderiv ℝ G) 0 :=
      (hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) 0
    have : fderiv ℝ (fun y => fderiv ℝ G y w) 0 = (fderiv ℝ (fderiv ℝ G) 0).flip w := by
      have := fderiv_clm_apply hd (differentiableAt_const w)
      simpa using this
    simp [this]
  rw [hD] at hl
  refine hl.congr fun h => ?_
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Finset.card_insert_of_notMem, sub_eq_add_neg]
  rw [add_comm (-(h • v)) (h • w)]
  congr 1
  ring

lemma ckfc_val {Ω : Type*} (X : Θ → Ω → V4) (Δ : Θ) (h : ℝ) (ω : Ω) (m : ckNoise)
    (hm : ckDirOf m.2 = none) : ckFd X Δ h ω m = X (ckPos Δ m.2) ω m.1 := by
  have hk : m.2 = 0 ∨ m.2 = 4 := by
    by_contra hc
    simp [ckDirOf, hc] at hm
  unfold ckFd ckPos
  rcases hk with hk | hk <;> simp [hk]

lemma ckfc_pos (Δ : Θ) (k : Fin 5) (v : Θ) (hm : ckDirOf k = some v) : ckPos Δ k = 0 := by
  have hk : ¬ (k = 0 ∨ k = 4) := by
    intro hc
    simp [ckDirOf, hc] at hm
  push Not at hk
  simp [ckPos, hk.2]

lemma ckfc_der {Ω : Type*} (X : Θ → Ω → V4) (Δ : Θ) (h : ℝ) (ω : Ω) (m : ckNoise) (v : Θ)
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

theorem ck_fd_cov_tendsto (hX : IsMIQField P X) (Δ : Θ) (m n : ckNoise) :
    Tendsto (fun h : ℝ => ∫ ω, ckFd X Δ h ω m * ckFd X Δ h ω n ∂P) (𝓝[≠] 0) (𝓝 (ckBaseCov Δ m n)) := by
  have hG : ContDiff ℝ 2 (ckC m.1 n.1) := ca_Rcov_contDiff 2 m.1 n.1
  have hGd : Differentiable ℝ (ckC m.1 n.1) := hG.differentiable (by norm_num)
  rcases hm : ckDirOf m.2 with _ | v <;> rcases hn : ckDirOf n.2 with _ | w
  · simp only [ckBaseCov, hm, hn]
    have : ∀ h : ℝ, ∫ ω, ckFd X Δ h ω m * ckFd X Δ h ω n ∂P =
        ckC m.1 n.1 (ckPos Δ n.2 - ckPos Δ m.2) := by
      intro h
      simp_rw [ckfc_val X Δ h _ m hm, ckfc_val X Δ h _ n hn]
      exact ckfc_cov hX _ _ _ _
    simp_rw [this]
    exact tendsto_const_nhds
  · simp only [ckBaseCov, hm, hn]
    have hpm := ckfc_pos Δ _ _ hn
    have : ∀ h : ℝ, ∫ ω, ckFd X Δ h ω m * ckFd X Δ h ω n ∂P =
        (ckC m.1 n.1 (h • w - ckPos Δ m.2) - ckC m.1 n.1 (0 - ckPos Δ m.2)) / h := by
      intro h
      simp_rw [ckfc_val X Δ h _ m hm, ckfc_der X Δ h _ n w hn]
      exact ckfc_dv hX _ _ _ _ _
    simp_rw [this]
    rw [hpm]
    have := ckfc_slope _ hGd (0 - ckPos Δ m.2) w
    refine this.congr fun h => ?_
    simp only [zero_sub, neg_add_eq_sub]
  · simp only [ckBaseCov, hm, hn]
    have hpn := ckfc_pos Δ _ _ hm
    have : ∀ h : ℝ, ∫ ω, ckFd X Δ h ω m * ckFd X Δ h ω n ∂P =
        (ckC m.1 n.1 (ckPos Δ n.2 - h • v) - ckC m.1 n.1 (ckPos Δ n.2 - 0)) / h := by
      intro h
      simp_rw [ckfc_der X Δ h _ m v hm, ckfc_val X Δ h _ n hn]
      exact ckfc_vd hX _ _ _ _ _
    simp_rw [this]
    rw [hpn]
    have := ckfc_slope _ hGd (ckPos Δ n.2 - 0) (-v)
    rw [map_neg] at this
    refine this.congr fun h => ?_
    simp only [smul_neg, ← sub_eq_add_neg, sub_zero]
  · simp only [ckBaseCov, hm, hn]
    have hpm := ckfc_pos Δ _ _ hm
    have hpn := ckfc_pos Δ _ _ hn
    have : ∀ h : ℝ, ∫ ω, ckFd X Δ h ω m * ckFd X Δ h ω n ∂P =
        (ckC m.1 n.1 (h • w - h • v) - ckC m.1 n.1 (0 - h • v) - ckC m.1 n.1 (h • w - 0)
          + ckC m.1 n.1 (0 - 0)) / h ^ 2 := by
      intro h
      simp_rw [ckfc_der X Δ h _ m v hm, ckfc_der X Δ h _ n w hn]
      exact ckfc_dd hX _ _ _ _ _
    simp_rw [this]
    rw [hpm, hpn]
    exact ckfc_dd_lim _ hG v w

end GwPaper.Cr
