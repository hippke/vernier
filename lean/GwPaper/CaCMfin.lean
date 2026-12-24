-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaCMshift
import GwPaper.CcEta4

/-!
# Ca: finite-dimensional Cameron-Martin for a covariance-column shift

**Statement.** `(U, W)` jointly Gaussian, `U ~ N(0, I₄)`, `W` centred, `E[W_j U_i] = C j i`. Then for measurable
`g ≥ 0`: `E g(W + C A) = E[g(W) exp(⟨A,U⟩ - |A|²/2)]`.

**Plan.** Put `R = W - C U` (`(C U)_j = Σ_i C j i U_i`). `(U, R)` is a continuous linear image of `(U, W)`, hence
jointly Gaussian (`HasGaussianLaw.map`); `Cov(R_j, U_i) = C j i - Σ_l C j l E[U_l U_i] = 0` (`E[U_l U_i] = δ` from
`hU`: moments of `eta4`). Gaussian + uncorrelated ⇒ `IndepFun U R` (`HasGaussianLaw.indepFun_of_covariance_eval`
(Mathlib HasGaussianLaw/Independence) — centredness of `U`, `R` from `hU`, `hWmean`). Then with `ν = P.map R`:
`E g(W + CA) = ∫⁻ r ∫⁻ u g(r + C(u + A)) d eta4 dν` (`lintegral_map` of the independent pair:
`(indepFun_iff_map_prod_eq_prod_map_map ..).1`, `lintegral_prod`) `= ∫⁻ r ∫⁻ u g(r + Cu) e^{⟨A,u⟩-|A|²/2} d eta4 dν`
(`ca_eta4_shift` with `h u = g(r + C u)`) `= E[g(R + CU) e^{⟨A,U⟩ - |A|²/2}]` (same steps backwards), and `R + CU = W`.
Integrability of products: `HasGaussianLaw.memLp_two`. About 200 lines (may be split: decorrelation/independence
part and the integral computation).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem ca_cm_fin {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {U : Ω → V4} {W : Ω → ι → ℝ} (hG : HasGaussianLaw (fun ω => (U ω, W ω)) P)
    (hU : P.map U = eta4) (hWmean : ∀ j, ∫ ω, W ω j ∂P = 0)
    (C : ι → V4) (hC : ∀ j i, ∫ ω, W ω j * U ω i ∂P = C j i)
    (A : V4) (g : (ι → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (fun j => W ω j + ∑ i, C j i * A i) ∂P =
      ∫⁻ ω, g (W ω) * ENNReal.ofReal (Real.exp (∑ i, A i * U ω i - twoF A / 2)) ∂P := by
  classical
  have : IsProbabilityMeasure eta4 := cc_eta4_isProb
  -- the decorrelating linear map `(u, w) ↦ (u, w - C u)`
  let Lin : (V4 × (ι → ℝ)) →ₗ[ℝ] (V4 × (ι → ℝ)) :=
    { toFun := fun p => (p.1, fun j => p.2 j - ∑ i, C j i * p.1 i)
      map_add' := by
        intro p q
        ext j
        · rfl
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
      map_smul' := by
        intro c p
        ext j
        · rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [mul_sub, Finset.mul_sum]
          simp only [mul_left_comm] }
  set R : Ω → ι → ℝ := fun ω j => W ω j - ∑ i, C j i * U ω i with hRdef
  have hG' : HasGaussianLaw (fun ω => (U ω, R ω)) P :=
    hG.map_fun (LinearMap.toContinuousLinearMap Lin)
  have hUm : AEMeasurable U P := hG.fst.aemeasurable
  have hRm : AEMeasurable R P := hG'.snd.aemeasurable
  -- second moments
  have hUi : ∀ i, MemLp (fun ω => U ω i) 2 P := fun i =>
    (hG.fst.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)).memLp_two
  have hWj : ∀ j, MemLp (fun ω => W ω j) 2 P := fun j =>
    (hG.snd.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j)).memLp_two
  have hRj : ∀ j, MemLp (fun ω => R ω j) 2 P := fun j =>
    (hG'.snd.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j)).memLp_two
  have hEU : ∀ i, ∫ ω, U ω i ∂P = 0 := by
    intro i
    rw [← integral_map hUm (continuous_apply i).aestronglyMeasurable, hU]
    exact cc_eta4_mean i
  have hEUU : ∀ i l, ∫ ω, U ω i * U ω l ∂P = if i = l then 1 else 0 := by
    intro i l
    have hm : AEStronglyMeasurable (fun u : V4 => u i * u l) (P.map U) :=
      ((continuous_apply i).mul (continuous_apply l)).aestronglyMeasurable
    rw [← integral_map hUm hm, hU]
    exact cc_eta4_cov i l
  have hEUR : ∀ i j, ∫ ω, U ω i * R ω j ∂P = 0 := by
    intro i j
    have e : (fun ω => U ω i * R ω j) =
        fun ω => U ω i * W ω j - ∑ l, C j l * (U ω i * U ω l) := by
      ext ω
      simp only [hRdef, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hIW : Integrable (fun ω => U ω i * W ω j) P := (hUi i).integrable_mul (hWj j)
    have hIU : ∀ l, Integrable (fun ω => C j l * (U ω i * U ω l)) P := fun l =>
      ((hUi i).integrable_mul (hUi l)).const_mul _
    rw [e, integral_sub hIW (integrable_finsetSum _ fun l _ => hIU l),
      integral_finsetSum _ fun l _ => hIU l]
    simp_rw [integral_const_mul, hEUU]
    have h1 : ∫ ω, U ω i * W ω j ∂P = C j i := by
      rw [← hC j i]; simp_rw [mul_comm]
    rw [h1]
    simp
  -- independence of `U` and `R`
  have hind : IndepFun U R P := by
    have := hG'.indepFun_of_covariance_eval (X := fun i ω => U ω i) (Y := fun j ω => R ω j)
      (fun i j => by
        rw [covariance_eq_sub (hUi i) (hRj j)]
        simp only [Pi.mul_apply]
        rw [hEUR i j, hEU i]
        ring)
    exact this
  -- the joint law is a product
  have hprod : P.map (fun ω => (U ω, R ω)) = eta4.prod (P.map R) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hUm hRm).1 hind, hU]
  have key : ∀ F : V4 × (ι → ℝ) → ℝ≥0∞, Measurable F →
      ∫⁻ ω, F (U ω, R ω) ∂P = ∫⁻ r, ∫⁻ u, F (u, r) ∂eta4 ∂(P.map R) := by
    intro F hF
    rw [← lintegral_map' hF.aemeasurable (hUm.prodMk hRm), hprod,
      lintegral_prod_symm _ hF.aemeasurable]
  have hmC : ∀ j, Measurable fun u : V4 => ∑ i, C j i * u i := fun j => by fun_prop
  have hF1 : Measurable fun p : V4 × (ι → ℝ) => g (fun j => p.2 j + ∑ i, C j i * (p.1 + A) i) := by
    refine hg.comp (measurable_pi_iff.2 fun j => ?_)
    exact ((measurable_pi_apply j).comp measurable_snd).add ((hmC j).comp (measurable_fst.add_const A))
  have hF2 : Measurable fun p : V4 × (ι → ℝ) =>
      g (fun j => p.2 j + ∑ i, C j i * p.1 i) *
        ENNReal.ofReal (Real.exp (∑ i, A i * p.1 i - twoF A / 2)) := by
    refine Measurable.mul (hg.comp (measurable_pi_iff.2 fun j => ?_)) ?_
    · exact ((measurable_pi_apply j).comp measurable_snd).add ((hmC j).comp measurable_fst)
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((Finset.measurable_sum _ fun i _ =>
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))).sub_const _))
  have hW : ∀ ω, W ω = fun j => R ω j + ∑ i, C j i * U ω i := by
    intro ω; ext j; simp [hRdef]
  have lhs : ∫⁻ ω, g (fun j => W ω j + ∑ i, C j i * A i) ∂P =
      ∫⁻ ω, (fun p : V4 × (ι → ℝ) => g (fun j => p.2 j + ∑ i, C j i * (p.1 + A) i)) (U ω, R ω) ∂P := by
    refine lintegral_congr fun ω => ?_
    simp only
    congr 1
    ext j
    simp only [hRdef, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have rhs : ∫⁻ ω, g (W ω) * ENNReal.ofReal (Real.exp (∑ i, A i * U ω i - twoF A / 2)) ∂P =
      ∫⁻ ω, (fun p : V4 × (ι → ℝ) =>
        g (fun j => p.2 j + ∑ i, C j i * p.1 i) *
          ENNReal.ofReal (Real.exp (∑ i, A i * p.1 i - twoF A / 2))) (U ω, R ω) ∂P := by
    refine lintegral_congr fun ω => ?_
    simp only
    rw [← hW ω]
  rw [lhs, rhs, key _ hF1, key _ hF2]
  refine lintegral_congr fun r => ?_
  exact ca_eta4_shift A (fun u => g (fun j => r j + ∑ i, C j i * u i))
    (hg.comp (measurable_pi_iff.2 fun j => measurable_const.add (hmC j)))

end GwPaper.Cr
