-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: the Rice integrand as a function of the jet

For a C² path the face gradient and face Hessian of `G = |X|²` at `0` (the objects inside `riceDensity`) are the
explicit functions `chGrad`, `chHess` of `jetVec X ω`; hence `riceDensity` is the limsup of
`(2ε)^{-k} E[chRiceInt J u ε (jetVec X ω)]`.

Source: the U7 Kac-Rice notes, §T (θ-only formulation `∇G = 2⟨X, ∇X⟩`, `∇²G = 2(⟨X, ∇²X⟩ + ∇Xᵀ∇X)`).

## Proof plan
* `ch_jet_val`: `jetVec X ω (c, inl ()) = iteratedFDeriv ℝ 0 _ 0 Fin.elim0 = X 0 ω c` (`iteratedFDeriv_zero_apply`).
* `ch_jet_d1`: `iteratedFDeriv_one_apply` gives `jetVec X ω (c, ∂k) = fderiv ℝ X_c 0 (e_k)`; linearity of
  `fderiv ℝ X_c 0` with `v = Σ_k v k • Pi.single k 1` (`Finset.univ_sum_single`, `map_sum`, `map_smul`).
* `ch_jet_d2`: `iteratedFDeriv_two_apply` (`iteratedFDeriv ℝ 2 f 0 m = fderiv ℝ (fderiv ℝ f) 0 (m 0) (m 1)`),
  bilinearity in `(v, w)` as above (`ContinuousLinearMap.sum_apply`).
* Differentiability: `hX.smooth ω : ContDiff ℝ 2 (fun θ => X θ ω)`; components are `(ContinuousLinearMap.proj c).comp`
  (`contDiff_apply`/`ContDiff.clm_apply`), so each `X_c` is C² hence `fderiv ℝ X_c` is differentiable
  (`ContDiff.fderiv_right` with `1 + 1 ≤ 2`, `ContDiff.differentiable`).
* `ch_fderiv_twoF`: `twoF (X θ ω) = Σ_c (X θ ω c)^2`; `fderiv_sum`, `fderiv_pow`/`HasFDerivAt.pow`.
* `ch_fderiv2_twoF`: `θ ↦ fderiv G θ v = 2 Σ_c X_c θ · fderiv X_c θ v` (previous lemma at every `θ`); differentiate the
  products (`HasFDerivAt.mul`, `fderiv_clm_apply` for `θ ↦ fderiv X_c θ v`), then `iteratedFDeriv_two_apply`.
* `ch_riceDensity_eq`: unfold `riceDensity`; `congr` down to the integrand (`lintegral_congr`), rewrite the gradient
  and Hessian with the four lemmas; `chHess` uses `chD2 z c (V j) (V i)`, which is exactly `fderiv (fun θ => fderiv G θ
  (V i)) 0 (V j)` (no symmetry of the second derivative is needed).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

private theorem chj_comp_cd (hX : IsMIQField P X) (ω : Ω) (c : Fin 4) :
    ContDiff ℝ 2 (fun θ => X θ ω c) :=
  (contDiff_pi.1 (hX.smooth ω)) c

private theorem chj_expand1 (f : Θ →L[ℝ] ℝ) (v : Θ) :
    f v = ∑ k, v k * f (Pi.single k 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Θ) from by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

private theorem chj_expand2 (f : Θ →L[ℝ] Θ →L[ℝ] ℝ) (v w : Θ) :
    f v w = ∑ k, ∑ l, v k * w l * f (Pi.single k 1) (Pi.single l 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Θ) from by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  conv_lhs => rw [show w = ∑ k, w k • (Pi.single k 1 : Θ) from by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem ch_jet_val (ω : Ω) (c : Fin 4) : chVal (jetVec X ω) c = X 0 ω c := by
  unfold chVal jetVec
  exact iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := fun θ => X θ ω c) (x := 0) _

theorem ch_jet_d1 (hX : IsMIQField P X) (ω : Ω) (c : Fin 4) (v : Θ) :
    fderiv ℝ (fun θ => X θ ω c) 0 v = chD1 (jetVec X ω) c v := by
  rw [chj_expand1 (fderiv ℝ (fun θ => X θ ω c) 0) v]
  unfold chD1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold jetVec
  have := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := fun θ => X θ ω c) (x := 0)
    (m := fun _ : Fin 1 => (Pi.single k 1 : Θ))
  exact this.symm

theorem ch_jet_d2 (hX : IsMIQField P X) (ω : Ω) (c : Fin 4) (v w : Θ) :
    iteratedFDeriv ℝ 2 (fun θ => X θ ω c) 0 ![v, w] = chD2 (jetVec X ω) c v w := by
  have key : ∀ v w : Θ, iteratedFDeriv ℝ 2 (fun θ => X θ ω c) 0 ![v, w] =
      fderiv ℝ (fderiv ℝ (fun θ => X θ ω c)) 0 v w := by
    intro v w
    rw [iteratedFDeriv_two_apply]; simp
  rw [key, chj_expand2 (fderiv ℝ (fderiv ℝ (fun θ => X θ ω c)) 0) v w]
  unfold chD2
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  unfold jetVec
  rw [← key]
  rfl

private theorem chj_diff (hX : IsMIQField P X) (ω : Ω) (c : Fin 4) :
    Differentiable ℝ (fun θ => X θ ω c) :=
  (chj_comp_cd hX ω c).differentiable (by norm_num)

private theorem chj_hasD (hX : IsMIQField P X) (ω : Ω) (c : Fin 4) (θ : Θ) :
    HasFDerivAt (fun θ => X θ ω c) (fderiv ℝ (fun θ => X θ ω c) θ) θ :=
  (chj_diff hX ω c θ).hasFDerivAt

theorem ch_fderiv_twoF (hX : IsMIQField P X) (ω : Ω) (θ v : Θ) :
    fderiv ℝ (fun θ => twoF (X θ ω)) θ v = 2 * ∑ c, X θ ω c * fderiv ℝ (fun θ => X θ ω c) θ v := by
  have h : HasFDerivAt (fun θ => twoF (X θ ω))
      (∑ c : Fin 4, (2 * X θ ω c) • fderiv ℝ (fun θ => X θ ω c) θ) θ := by
    unfold twoF
    have := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun (c : Fin 4) θ => X θ ω c ^ 2)
      (A' := fun c => (2 * X θ ω c) • fderiv ℝ (fun θ => X θ ω c) θ) (x := θ)
      (fun c _ => by
        have := (chj_hasD hX ω c θ).pow 2
        simpa using this)
    simpa using this
  rw [h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

theorem ch_fderiv2_twoF (hX : IsMIQField P X) (ω : Ω) (v w : Θ) :
    fderiv ℝ (fun θ => fderiv ℝ (fun θ => twoF (X θ ω)) θ v) 0 w =
      2 * ∑ c, (fderiv ℝ (fun θ => X θ ω c) 0 v * fderiv ℝ (fun θ => X θ ω c) 0 w +
        X 0 ω c * iteratedFDeriv ℝ 2 (fun θ => X θ ω c) 0 ![w, v]) := by
  have hfun : (fun θ => fderiv ℝ (fun θ => twoF (X θ ω)) θ v) =
      fun θ => 2 * ∑ c, X θ ω c * fderiv ℝ (fun θ => X θ ω c) θ v :=
    funext fun θ => ch_fderiv_twoF hX ω θ v
  rw [hfun]
  -- derivative of each summand
  have hc : ∀ c : Fin 4, HasFDerivAt (fun θ => fderiv ℝ (fun θ => X θ ω c) θ v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (fun θ => X θ ω c)) 0)) 0 := by
    intro c
    have h1 : Differentiable ℝ (fderiv ℝ (fun θ => X θ ω c)) :=
      ((chj_comp_cd hX ω c).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (0 : Θ) (h1 0).hasFDerivAt
    simpa [Function.comp_def] using this
  have hs : ∀ c : Fin 4, HasFDerivAt (fun θ => X θ ω c * fderiv ℝ (fun θ => X θ ω c) θ v)
      (X 0 ω c • ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (fun θ => X θ ω c)) 0)) +
        (fderiv ℝ (fun θ => X θ ω c) 0 v) • fderiv ℝ (fun θ => X θ ω c) 0) 0 :=
    fun c => (chj_hasD hX ω c 0).mul (hc c)
  have hsum := ((HasFDerivAt.fun_sum (u := Finset.univ) (fun c _ => hs c))).const_mul 2
  rw [hsum.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    smul_eq_mul, Finset.mul_sum, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.apply_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : iteratedFDeriv ℝ 2 (fun θ => X θ ω c) 0 ![w, v] =
      fderiv ℝ (fderiv ℝ (fun θ => X θ ω c)) 0 w v := by
    rw [iteratedFDeriv_two_apply]; simp
  rw [this]; ring

/-- `riceDensity` written with the jet integrand `chRiceInt`. -/
theorem ch_riceDensity_eq (hX : IsMIQField P X) (J : Face) (u : ℝ) :
    riceDensity P X J u = limsup (fun ε : ℝ =>
      ENNReal.ofReal ((2 * ε) ^ (-(faceDim J : ℝ))) *
        ∫⁻ ω, ENNReal.ofReal (chRiceInt J u ε (jetVec X ω)) ∂P) (𝓝[>] 0) := by
  unfold riceDensity
  congr 1
  funext ε
  congr 2
  funext ω
  congr 1
  have hg : ∀ i : FreeIdx J, chGrad J (jetVec X ω) i =
      fderiv ℝ (fun θ => twoF (X θ ω)) 0 (faceTan J i) := by
    intro i
    rw [ch_fderiv_twoF hX]
    unfold chGrad
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ch_jet_val, ← ch_jet_d1 hX]
  have hh : chHess J (jetVec X ω) = (fun i j =>
      fderiv ℝ (fun θ => fderiv ℝ (fun θ => twoF (X θ ω)) θ (faceTan J i)) 0 (faceTan J j) :
        Matrix (FreeIdx J) (FreeIdx J) ℝ) := by
    funext i j
    rw [ch_fderiv2_twoF hX]
    unfold chHess
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ch_jet_val, ← ch_jet_d1 hX, ← ch_jet_d1 hX, ← ch_jet_d2 hX]
  have hv : ∑ c, chVal (jetVec X ω) c ^ 2 = twoF (X 0 ω) := by
    unfold twoF
    exact Finset.sum_congr rfl fun c _ => by rw [ch_jet_val]
  unfold chRiceInt
  rw [hh, hv]
  classical
  exact if_congr (by simp only [hg]) rfl rfl

end GwPaper.Cr
