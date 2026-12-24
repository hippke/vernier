-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkBaseLaw
import GwPaper.CkBaseCovCalc
import GwPaper.CkBessel
import GwPaper.ChGaussUniq

/-!
# CkVLaw: the law of the local vector equals the law of the explicit model

`ckV X s` is the linear image `L_s ∘ ckBase X (ckStep s)` (slots: value; `J_a = Σ_k (w_a)_k ∂_k X(0) + κ(w_a)₁ Rcov(i) X(0)`;
`ckRot(Δ) X(Δ)`), hence Gaussian and centred; its covariance is `ckModelMat s (ckModelMat s)ᵀ` (CkBaseCovCalc and
`|γ̃|² + Σ|β|² + v = 1`, `v = ckResVar s ≥ 0`, `Rcov z (Rcov z)ᵀ = |z|² I`). `ch_gauss_law_eq` identifies the law.
Source: U6 Lemma R'1 (i)-(ii) (Gaussian regression), done here by matching covariances (no conditional laws).

## Plan
* `ck_model_eq_mulVec`: `funext m`; unfold `ckModel`, `ckModelMat`, `Matrix.mulVec`, `dotProduct`; split the sum over
  `ckNoise = Fin 4 × Fin 5` (`Fintype.sum_prod_type`, `Fin.sum_univ_five`), `simp`.
* `ck_V_eq_lin`: `ckV X s ω = Lmat.mulVec (ckBase X (ckStep s) ω)` with `fderiv` linear in the direction
  (`ContinuousLinearMap.map_sum`, `map_smul`; `ckStep e_a = Σ_k (ckStep e_a)_k e_k`).
* `ck_V_gauss`: `HasGaussianLaw.map` with the continuous linear map `Lmat.mulVecLin.toContinuousLinearMap` (`ck_base_gauss`).
* `ck_V_mean`, `ck_V_cov`: linearity (`integral_finset_sum`, integrability from Gaussian `MemLp 2`), `ck_base_mean`,
  `ck_base_cov`, CkBaseCovCalc, `ck_Rcov_mul_transpose`, `ck_resVar_nonneg` (`Real.mul_self_sqrt`).
* `ck_V_law`: `ch_gauss_law_eq (ck_V_gauss …) ck_V_mean (ckModelMat s) ck_V_cov`.
Expected 150-280 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ck_model_eq_mulVec (s : Fin 3 → ℝ) (ξ : ckNoise → ℝ) : ckModel s ξ = (ckModelMat s).mulVec ξ := by
  funext m
  obtain ⟨c, k⟩ := m
  simp only [ckModel, ckModelMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  by_cases h4 : k = 4
  · subst h4
    simp [Fin.sum_univ_five, ckBlk, ckJblk, mul_comm, Finset.sum_add_distrib, Fin.sum_univ_three]
    ring
  · fin_cases k <;> simp_all [Fin.sum_univ_five]


/-- Matrix of the linear map base vector ↦ local vector. -/
def ckvlL (s : Fin 3 → ℝ) : Matrix ckNoise ckNoise ℝ := fun m p =>
  if m.2 = 0 then (if p = m then 1 else 0)
  else if m.2 = 4 then (if p.2 = 4 then ckRot (ckStep s) m.1 p.1 else 0)
  else if p.2 = 0 then ckKc * ckStep (Pi.single ⟨(m.2.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩ 1) 1 *
      Rcov Complex.I m.1 p.1
  else if p.2 ≠ 4 ∧ p.1 = m.1 then
    ckStep (Pi.single ⟨(m.2.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩ 1) ⟨(p.2.val - 1) % 3, Nat.mod_lt _ (by norm_num)⟩
  else 0

lemma ckvl_row_val (s : Fin 3 → ℝ) (c : Fin 4) (f : ckNoise → ℝ) :
    ∑ p, ckvlL s (c, 0) p * f p = f (c, 0) := by
  simp [ckvlL]

lemma ckvl_row_step (s : Fin 3 → ℝ) (c : Fin 4) (f : ckNoise → ℝ) :
    ∑ p, ckvlL s (c, 4) p * f p = ∑ e, ckRot (ckStep s) c e * f (e, 4) := by
  simp [ckvlL, Fintype.sum_prod_type, Fin.sum_univ_five]

lemma ckvl_row_J (s : Fin 3 → ℝ) (c : Fin 4) (a : Fin 3) (f : ckNoise → ℝ) :
    ∑ p, ckvlL s (c, a.succ.castSucc) p * f p =
      ∑ k : Fin 3, ckStep (Pi.single a 1) k * f (c, k.succ.castSucc) +
        ckKc * ckStep (Pi.single a 1) 1 * ∑ e, Rcov Complex.I c e * f (e, 0) := by
  fin_cases a <;> 
  simp [ckvlL, Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_three, Finset.mul_sum, Finset.sum_add_distrib] <;> (simp only [mul_assoc]; ring)


lemma ckvl_lin (L : Θ →L[ℝ] ℝ) (w : Θ) : L w = ∑ k : Fin 3, w k * L (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ w]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  ext j
  by_cases h : k = j <;> simp [Pi.single_apply, h, eq_comm]

lemma ckvl_V_eq {Ω : Type*} (X : Θ → Ω → V4)
    (s : Fin 3 → ℝ) (ω : Ω) :
    ckV X s ω = (ckvlL s).mulVec (ckBase X (ckStep s) ω) := by
  funext m
  obtain ⟨c, k⟩ := m
  simp only [Matrix.mulVec, dotProduct]
  have hJ : ∀ a : Fin 3, ckV X s ω (c, a.succ.castSucc) = ckJ X ω a c := by
    intro a; fin_cases a <;> rfl
  have hb : ∀ a : Fin 3, ckBase X (ckStep s) ω (c, a.succ.castSucc) =
      fderiv ℝ (fun θ => X θ ω c) 0 (Pi.single a 1) := by
    intro a; fin_cases a <;> rfl
  by_cases h0 : k = 0
  · subst h0
    rw [ckvl_row_val]; rfl
  by_cases h4 : k = 4
  · subst h4
    rw [ckvl_row_step]
    simp only [ckV, ckXt, Matrix.mulVec, dotProduct]
    simp [ckBase]
  · have : ∃ a : Fin 3, k = a.succ.castSucc := by
      fin_cases k <;> simp_all
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨a, rfl⟩ := this
    rw [ckvl_row_J, hJ]
    unfold ckJ
    congr 1
    · rw [ckvl_lin (fderiv ℝ (fun θ => X θ ω c) 0) (ckStep (Pi.single a 1))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb]


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

lemma ckvl_V_fun (X : Θ → Ω → V4) (s : Fin 3 → ℝ) :
    ckV X s = fun ω => (ckvlL s).mulVec (ckBase X (ckStep s) ω) :=
  funext fun ω => ckvl_V_eq X s ω

theorem ck_V_measurable (hX : IsMIQField P X) (s : Fin 3 → ℝ) : Measurable (ckV X s) := by
  rw [ckvl_V_fun]
  exact (Continuous.measurable (by fun_prop : Continuous (ckvlL s).mulVec)).comp (ck_base_measurable hX _)

theorem ck_V_gauss (hX : IsMIQField P X) (s : Fin 3 → ℝ) : HasGaussianLaw (ckV X s) P := by
  rw [ckvl_V_fun]
  exact (ck_base_gauss hX (ckStep s)).map_fun
    (LinearMap.toContinuousLinearMap (ckvlL s).mulVecLin)

lemma ckvl_memLp (hX : IsMIQField P X) (Δ : Θ) (p : ckNoise) :
    MemLp (fun ω => ckBase X Δ ω p) 2 P := by
  have := (ck_base_gauss hX Δ).map_fun
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ckNoise => ℝ) p)
  exact this.memLp_two

lemma ckvl_integrable (hX : IsMIQField P X) (Δ : Θ) (p q : ckNoise) :
    Integrable (fun ω => ckBase X Δ ω p * ckBase X Δ ω q) P :=
  (ckvl_memLp hX Δ p).integrable_mul (ckvl_memLp hX Δ q)

lemma ckvl_bil (hX : IsMIQField P X) (Δ : Θ) (t u : ckNoise → ℝ) :
    ∫ ω, (∑ p, t p * ckBase X Δ ω p) * (∑ q, u q * ckBase X Δ ω q) ∂P =
      ∑ p, ∑ q, t p * u q * ckBaseCov Δ p q := by
  have hint := ckvl_integrable hX Δ
  have : (fun ω => (∑ p, t p * ckBase X Δ ω p) * (∑ q, u q * ckBase X Δ ω q)) =
      fun ω => ∑ p, ∑ q, t p * u q * (ckBase X Δ ω p * ckBase X Δ ω q) := by
    funext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [this]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => (hint p q).const_mul _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => (hint p q).const_mul _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, ck_base_cov hX]

theorem ck_V_mean (hX : IsMIQField P X) (s : Fin 3 → ℝ) (m : ckNoise) : ∫ ω, ckV X s ω m ∂P = 0 := by
  have := hX.isProb
  have hi : ∀ p, Integrable (fun ω => ckBase X (ckStep s) ω p) P := fun p =>
    (ckvl_memLp hX (ckStep s) p).integrable (by norm_num)
  have : (fun ω => ckV X s ω m) = fun ω => ∑ p, ckvlL s m p * ckBase X (ckStep s) ω p := by
    funext ω
    rw [ckvl_V_eq]; rfl
  rw [this, integral_finsetSum _ (fun p _ => (hi p).const_mul _)]
  simp [integral_const_mul, ck_base_mean hX]

lemma ckvl_cov_expr (hX : IsMIQField P X) (s : Fin 3 → ℝ) (m n : ckNoise) :
    ∫ ω, ckV X s ω m * ckV X s ω n ∂P =
      ∑ p, ckvlL s m p * ∑ q, ckvlL s n q * ckBaseCov (ckStep s) p q := by
  have : (fun ω => ckV X s ω m * ckV X s ω n) = fun ω =>
      (∑ p, ckvlL s m p * ckBase X (ckStep s) ω p) * (∑ q, ckvlL s n q * ckBase X (ckStep s) ω q) := by
    funext ω
    rw [ckvl_V_eq]; rfl
  rw [this, ckvl_bil hX]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring


lemma ckvl_sc_ne (k : Fin 3) : k.succ.castSucc ≠ (4 : Fin 5) := by
  fin_cases k <;> decide

lemma ckvl_cov0 (Δ : Θ) (p q : ckNoise) (hp : ckPos Δ p.2 = ckPos 0 p.2) (hq : ckPos Δ q.2 = ckPos 0 q.2) :
    ckBaseCov Δ p q = ckBaseCov 0 p q := by
  unfold ckBaseCov
  simp only [hp, hq]

lemma ckvl_pos_sc (Δ : Θ) (k : Fin 3) : ckPos Δ k.succ.castSucc = ckPos 0 k.succ.castSucc := by
  simp only [ckPos, ite_eq_right_iff.2 (fun h => absurd h (ckvl_sc_ne k))]

lemma ckvl_pos_0 (Δ : Θ) : ckPos Δ 0 = ckPos 0 0 := by
  simp [ckPos]

lemma ckvl_cov0_Jv (Δ : Θ) (c c' : Fin 4) (k : Fin 3) :
    ckBaseCov Δ (c, k.succ.castSucc) (c', 0) = ckBaseCov 0 (c, k.succ.castSucc) (c', 0) :=
  ckvl_cov0 _ _ _ (ckvl_pos_sc Δ k) (ckvl_pos_0 Δ)

lemma ckvl_cov0_vJ (Δ : Θ) (c c' : Fin 4) (k : Fin 3) :
    ckBaseCov Δ (c, 0) (c', k.succ.castSucc) = ckBaseCov 0 (c, 0) (c', k.succ.castSucc) :=
  ckvl_cov0 _ _ _ (ckvl_pos_0 Δ) (ckvl_pos_sc Δ k)

lemma ckvl_cov0_JJ (Δ : Θ) (c c' : Fin 4) (k l : Fin 3) :
    ckBaseCov Δ (c, k.succ.castSucc) (c', l.succ.castSucc) =
      ckBaseCov 0 (c, k.succ.castSucc) (c', l.succ.castSucc) :=
  ckvl_cov0 _ _ _ (ckvl_pos_sc Δ k) (ckvl_pos_sc Δ l)

lemma ckvl_cov0_vv (Δ : Θ) (c c' : Fin 4) :
    ckBaseCov Δ (c, 0) (c', 0) = ckBaseCov 0 (c, 0) (c', 0) :=
  ckvl_cov0 _ _ _ (ckvl_pos_0 Δ) (ckvl_pos_0 Δ)

lemma ckvl_cov_vv (c c' : Fin 4) : ckBaseCov 0 (c, 0) (c', 0) = if c = c' then 1 else 0 := by
  have hT : (Tspan : ℂ) ≠ 0 := by exact_mod_cast (by norm_num [Tspan] : (0:ℝ) < Tspan).ne'
  have h0 : gam 0 = 1 := by
    simp [gam, phase]
    field_simp
  simp [ckBaseCov, ckPos, ckDirOf, ckC, h0]
  fin_cases c <;> fin_cases c' <;> simp [Rcov]

lemma ckvl_I_vv (hX : IsMIQField P X) (s : Fin 3 → ℝ) (c c' : Fin 4) :
    ∫ ω, ckV X s ω (c, 0) * ckV X s ω (c', 0) ∂P = if c = c' then 1 else 0 := by
  rw [ckvl_cov_expr hX]
  simp only [ckvl_row_val]
  rw [ckvl_cov0_vv, ckvl_cov_vv]

lemma ckvl_I_Jv (hX : IsMIQField P X) (s : Fin 3 → ℝ) (a : Fin 3) (c c' : Fin 4) :
    ∫ ω, ckV X s ω (c, a.succ.castSucc) * ckV X s ω (c', 0) ∂P = 0 := by
  rw [ckvl_cov_expr hX]
  simp only [ckvl_row_val]
  rw [ckvl_row_J]
  simp only [ckvl_cov0_Jv, ckvl_cov0_vv]
  exact ck_cov_J_val a c c'

lemma ckvl_I_JJ (hX : IsMIQField P X) (s : Fin 3 → ℝ) (a b : Fin 3) (c c' : Fin 4) :
    ∫ ω, ckV X s ω (c, a.succ.castSucc) * ckV X s ω (c', b.succ.castSucc) ∂P =
      if a = b ∧ c = c' then 1 else 0 := by
  rw [ckvl_cov_expr hX]
  simp only [ckvl_row_J]
  simp only [ckvl_cov0_Jv, ckvl_cov0_vv, ckvl_cov0_vJ, ckvl_cov0_JJ]
  have key := ck_cov_J_J a b c c'
  rw [← key]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  generalize ckStep (Pi.single a 1) = wa
  generalize ckStep (Pi.single b 1) = wb
  generalize ckBaseCov 0 = C
  generalize Rcov Complex.I = RI
  generalize ckKc = κ
  have h1 : ∑ x, ∑ i, wa x * (wb i * C (c, x.succ.castSucc) (c', i.succ.castSucc)) =
      ∑ k, ∑ l, wa k * wb l * C (c, k.succ.castSucc) (c', l.succ.castSucc) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ x, ∑ i, wa x * (κ * wb 1 * (RI c' i * C (c, x.succ.castSucc) (i, 0))) =
      ∑ x, ∑ i, κ * wb 1 * (wa x * (RI c' i * C (c, x.succ.castSucc) (i, 0))) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ x, ∑ i, κ * wa 1 * (RI c x * (wb i * C (x, 0) (c', i.succ.castSucc))) =
      ∑ x, ∑ i, κ * wa 1 * (wb x * (RI c i * C (i, 0) (c', x.succ.castSucc))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ x, ∑ i, κ * wa 1 * (RI c x * (κ * wb 1 * (RI c' i * C (x, 0) (i, 0)))) =
      ∑ x, ∑ i, κ ^ 2 * wa 1 * wb 1 * (RI c x * RI c' i * C (x, 0) (i, 0)) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, h3, h4]
  ring

lemma ckvl_I_sv (hX : IsMIQField P X) (s : Fin 3 → ℝ) (c c' : Fin 4) :
    ∫ ω, ckV X s ω (c, 4) * ckV X s ω (c', 0) ∂P = Rcov (ckGm s) c c' := by
  rw [ckvl_cov_expr hX]
  simp only [ckvl_row_val, ckvl_row_step]
  exact ck_cov_step_val s c c'

lemma ckvl_I_sJ (hX : IsMIQField P X) (s : Fin 3 → ℝ) (b : Fin 3) (c c' : Fin 4) :
    ∫ ω, ckV X s ω (c, 4) * ckV X s ω (c', b.succ.castSucc) ∂P = Rcov (ckBeta s b) c c' := by
  rw [ckvl_cov_expr hX]
  simp only [ckvl_row_J, ckvl_row_step]
  exact ck_cov_step_J s b c c'

lemma ckvl_I_ss (hX : IsMIQField P X) (s : Fin 3 → ℝ) (c c' : Fin 4) :
    ∫ ω, ckV X s ω (c, 4) * ckV X s ω (c', 4) ∂P = if c = c' then 1 else 0 := by
  rw [ckvl_cov_expr hX]
  simp only [ckvl_row_step]
  rw [← ck_cov_step_step s c c']
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  ring

lemma ckvl_R_sn (s : Fin 3 → ℝ) (c : Fin 4) (n : ckNoise) (hn : n.2 ≠ 4) :
    ∑ k, ckModelMat s (c, 4) k * ckModelMat s n k = ckModelMat s (c, 4) n := by
  have : ∀ k, ckModelMat s n k = if n = k then 1 else 0 := by
    intro k; simp [ckModelMat, hn]
  simp [this]

lemma ckvl_R_nn (s : Fin 3 → ℝ) (m n : ckNoise) (hm : m.2 ≠ 4) (hn : n.2 ≠ 4) :
    ∑ k, ckModelMat s m k * ckModelMat s n k = if m = n then 1 else 0 := by
  have h1 : ∀ k, ckModelMat s m k = if m = k then 1 else 0 := by
    intro k; simp [ckModelMat, hm]
  have h2 : ∀ k, ckModelMat s n k = if n = k then 1 else 0 := by
    intro k; simp [ckModelMat, hn]
  simp only [h1, h2]
  by_cases h : m = n
  · subst h; simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : m = k
    · subst hk; simp [Ne.symm h]
    · simp [hk]

lemma ckvl_R_ss (s : Fin 3 → ℝ) (c c' : Fin 4) :
    ∑ k, ckModelMat s (c, 4) k * ckModelMat s (c', 4) k = if c = c' then 1 else 0 := by
  have hv := ck_resVar_nonneg s
  have h1 := congrFun (congrFun (ck_Rcov_mul_transpose (ckGm s)) c) c'
  have h2 : ∀ a, Rcov (ckBeta s a) * (Rcov (ckBeta s a))ᵀ = Complex.normSq (ckBeta s a) • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    fun a => ck_Rcov_mul_transpose _
  have h3 := fun a => congrFun (congrFun (h2 a) c) c'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] at h1 h3
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, ckModelMat]
  simp
  simp only [Finset.sum_add_distrib]
  rw [h1, h3 0, h3 1, h3 2]
  have e : ∑ x : Fin 4, (if c' = x then if c = x then √(ckResVar s) * √(ckResVar s) else 0 else 0) =
      if c = c' then ckResVar s else 0 := by
    by_cases h : c = c'
    · subst h; simp [Real.mul_self_sqrt hv]
    · simp [h]
  rw [e]
  by_cases h : c = c'
  · simp [h, ckResVar, Fin.sum_univ_three]; ring
  · simp [h]

lemma ckvl_M_sv (s : Fin 3 → ℝ) (c c' : Fin 4) : ckModelMat s (c, 4) (c', 0) = Rcov (ckGm s) c c' := by
  simp [ckModelMat]

lemma ckvl_M_sJ (s : Fin 3 → ℝ) (b : Fin 3) (c c' : Fin 4) :
    ckModelMat s (c, 4) (c', b.succ.castSucc) = Rcov (ckBeta s b) c c' := by
  fin_cases b <;> simp [ckModelMat] <;> rfl

lemma ckvl_slot (k : Fin 5) : k = 0 ∨ (∃ a : Fin 3, k = a.succ.castSucc) ∨ k = 4 := by
  fin_cases k
  · left; rfl
  · right; left; exact ⟨0, rfl⟩
  · right; left; exact ⟨1, rfl⟩
  · right; left; exact ⟨2, rfl⟩
  · right; right; rfl

theorem ck_V_cov (hX : IsMIQField P X) (s : Fin 3 → ℝ) (m n : ckNoise) :
    ∫ ω, ckV X s ω m * ckV X s ω n ∂P = ∑ k, ckModelMat s m k * ckModelMat s n k := by
  have sw : ∀ m n : ckNoise, (∫ ω, ckV X s ω n * ckV X s ω m ∂P = ∑ k, ckModelMat s n k * ckModelMat s m k) →
      (∫ ω, ckV X s ω m * ckV X s ω n ∂P = ∑ k, ckModelMat s m k * ckModelMat s n k) := by
    intro m n h
    simpa only [mul_comm] using h
  obtain ⟨c, k⟩ := m
  obtain ⟨c', k'⟩ := n
  have hne : ∀ a : Fin 3, a.succ.castSucc ≠ (0 : Fin 5) := by intro a; fin_cases a <;> decide
  have hne4 : ∀ a : Fin 3, a.succ.castSucc ≠ (4 : Fin 5) := ckvl_sc_ne
  have h04 : (0 : Fin 5) ≠ 4 := by decide
  have hJJ : ∀ a b : Fin 3, (c, a.succ.castSucc) = (c', b.succ.castSucc) ↔ a = b ∧ c = c' := by
    intro a b
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Fin.succ_inj.1 (Fin.castSucc_inj.1 h2), h1⟩
    · rintro ⟨rfl, h2⟩; exact ⟨h2, rfl⟩
  rcases ckvl_slot k with rfl | ⟨a, rfl⟩ | rfl <;> rcases ckvl_slot k' with rfl | ⟨b, rfl⟩ | rfl
  · rw [ckvl_I_vv hX, ckvl_R_nn s _ _ h04 h04]; simp
  · apply sw
    rw [ckvl_I_Jv hX, ckvl_R_nn s _ _ (hne4 b) h04]
    simp [(hne b).symm]
  · apply sw
    rw [ckvl_I_sv hX, ckvl_R_sn s _ _ h04, ckvl_M_sv]
  · rw [ckvl_I_Jv hX, ckvl_R_nn s _ _ (hne4 a) h04]
    simp [(hne a).symm]
  · rw [ckvl_I_JJ hX, ckvl_R_nn s _ _ (hne4 a) (hne4 b), if_congr (hJJ a b) rfl rfl]
  · apply sw
    rw [ckvl_I_sJ hX, ckvl_R_sn s _ _ (hne4 a), ckvl_M_sJ]
  · rw [ckvl_I_sv hX, ckvl_R_sn s _ _ h04, ckvl_M_sv]
  · rw [ckvl_I_sJ hX, ckvl_R_sn s _ _ (hne4 b), ckvl_M_sJ]
  · rw [ckvl_I_ss hX, ckvl_R_ss]

/-- The local vector has the law of the explicit model. -/
theorem ck_V_law (hX : IsMIQField P X) (s : Fin 3 → ℝ) :
    P.map (ckV X s) = (chStd ckNoise).map (ckModel s) := by
  have := ch_gauss_law_eq (ck_V_gauss hX s) (ck_V_mean hX s) (ckModelMat s) (ck_V_cov hX s)
  rw [this]
  congr 1
  funext ξ
  exact (ck_model_eq_mulVec s ξ).symm

end GwPaper.Cr
