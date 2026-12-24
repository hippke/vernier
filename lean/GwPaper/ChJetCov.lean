-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChGamDeriv

/-!
# Ch: the jet covariance in closed form

`jetCov p q = (-1)^{|a|} Rcov(i^{|a|+|b|} ⟨Π_{r} ψ_{dirs r}⟩) p.1 q.1`, `⟨·⟩ = chAvg` over `s ~ U(-1,1)`,
`ψ_v(s) = Σ_k v_k chPsi k s = phase v (T s / 2)`.

## Proof plan
* `ch_phase_eq`: unfold `phase`, `chPsi` (`Fin.sum_univ_three`, `Nat.factorial`), `ring`.
* `ch_avg_subst`: `intervalIntegral.integral_comp_mul_left` with `t = (T/2) s`; `Tspan > 0` (`norm_num [Tspan]`).
* `ch_jetCov_eq`: `Rcov g i j` is `ℝ`-linear in `g` (entries `±g.re`, `±g.im`, `0`): write
  `(fun Δ => Rcov (gam Δ) i j) = Lij ∘ gam` with `Lij : ℂ →L[ℝ] ℝ` (`Complex.reCLM`, `Complex.imCLM`);
  `ContinuousLinearMap.iteratedFDeriv_comp_left` (needs `ch_gam_contDiff`), then `ch_gam_iteratedFDeriv`,
  `Π_r (I * x_r) = I^n * Π_r x_r` (`Finset.prod_mul_distrib`, `Finset.prod_const`, `Finset.card_fin`),
  `Complex.ofReal` of the real integral (`intervalIntegral.integral_ofReal`), `ch_avg_subst` and `ch_phase_eq`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ch_phase_eq (v : Θ) (s : ℝ) : phase v (Tspan / 2 * s) = ∑ k, v k * chPsi k s := by
  simp only [Fin.sum_univ_three, phase, chPsi]
  simp [Nat.factorial]
  ring

theorem ch_avg_subst (f : ℝ → ℝ) (hf : Continuous f) :
    Tspan⁻¹ * ∫ t in (-(Tspan / 2))..(Tspan / 2), f t = chAvg fun s => f (Tspan / 2 * s) := by
  have _ := hf
  have hT : (0 : ℝ) < Tspan := by norm_num [Tspan]
  have hc : Tspan / 2 ≠ 0 := by positivity
  unfold chAvg
  rw [intervalIntegral.integral_comp_mul_left (fun t => f t) hc]
  simp only [smul_eq_mul, mul_neg, mul_one]
  field_simp

/-- `Rcov g i j` is an `ℝ`-linear functional of `g`. -/
private def chRL (i j : Fin 4) : ℂ →L[ℝ] ℝ :=
  Rcov 1 i j • Complex.reCLM + Rcov Complex.I i j • Complex.imCLM

private lemma chRL_apply (i j : Fin 4) (g : ℂ) : chRL i j g = Rcov g i j := by
  simp only [chRL, add_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [Rcov]

theorem ch_jetCov_eq (p q : JetIdx) :
    jetCov p q = (-1 : ℝ) ^ jetOrd p.2 *
      Rcov (Complex.I ^ (jetOrd p.2 + jetOrd q.2) *
        ((chAvg fun s => ∏ r, ∑ k, Fin.append (jetDirs p.2) (jetDirs q.2) r k * chPsi k s : ℝ) : ℂ))
        p.1 q.1 := by
  unfold jetCov
  congr 1
  have hfun : (fun Δ => Rcov (gam Δ) p.1 q.1) = (chRL p.1 q.1) ∘ gam := by
    funext Δ; simp [chRL_apply]
  rw [hfun, (chRL p.1 q.1).iteratedFDeriv_comp_left (n := ((jetOrd p.2 + jetOrd q.2 : ℕ) : WithTop ℕ∞)) (x := 0) (ch_gam_contDiff _).contDiffAt le_rfl]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [ch_gam_iteratedFDeriv, ← chRL_apply]
  congr 1
  set v := Fin.append (jetDirs p.2) (jetDirs q.2) with hv
  have hprod : ∀ t : ℝ, ∏ r, (Complex.I * (phase (v r) t : ℂ)) =
      Complex.I ^ (jetOrd p.2 + jetOrd q.2) * ((∏ r, phase (v r) t : ℝ) : ℂ) := by
    intro t
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  simp_rw [hprod]
  have hcont : Continuous fun t : ℝ => ∏ r, phase (v r) t := by
    unfold phase; fun_prop
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (Tspan : ℂ)⁻¹, mul_assoc]
  congr 1
  have h1 : (chAvg fun s => ∏ r, ∑ k, v r k * chPsi k s) =
      chAvg fun s => (fun t => ∏ r, phase (v r) t) (Tspan / 2 * s) := by
    simp_rw [ch_phase_eq]
  rw [h1, ← ch_avg_subst _ hcont, Complex.ofReal_mul, Complex.ofReal_inv,
    intervalIntegral.integral_ofReal]

end GwPaper.Cr
