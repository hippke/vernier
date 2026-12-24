-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgFieldBasic

/-!
# CgJetDeriv1: value and face gradient of 2F at 0 in terms of the jet

For a path with `ContDiff ℝ 2 (X · ω)` (only differentiability is used here):
* `cg_jet1`: `fderiv (X · ω c) 0 a = Σ_k a_k ∂_k X_c(0) = cgJ1 (jetVec X ω) c a`.
* `cg_fderiv_field`: `fderiv (2F) θ a = Σ_c 2 X_c(θ) fderiv X_c θ a` (at every `θ`; reused by `CgJetDeriv2`).
* `cg_field_val_jet`, `cg_grad_jet`: value and `cgGrad (cgField X ω) J 0 = cgJGrad (jetVec X ω) J`.

## Proof plan
* `cg_jet1`: `unfold cgJ1 jetVec`; `simp only [jetOrd, jetDirs, iteratedFDeriv_one_apply]`; write `a = Σ_k a k • Pi.single k 1`
  (`pi_eq_sum_univ` in the form `Finset.univ_sum_single`), `map_sum`, `map_smul`, `smul_eq_mul`.
* `cg_fderiv_field`: `cgField X ω = fun θ => Σ_c (X θ ω c)^2`; `HasFDerivAt.sum` of `HasFDerivAt.pow` (or `.mul`) for the
  differentiable components (`(contDiff_pi.mp hω c).differentiable (by norm_num)`); `fderiv_sum`, `fderiv_pow`; evaluate at `a`
  (`sum_apply`, `smul_apply`); `ring`.
* `cg_field_val_jet`: `unfold cgField twoF cgJVal jetVec`; `simp [jetOrd, iteratedFDeriv_zero_apply]`.
* `cg_grad_jet`: `funext i`; `cgGrad` unfolds to `fderiv (cgField X ω) 0 (faceTan J i)`; `cg_fderiv_field`, `cg_jet1`,
  and `X 0 ω c = jetVec X ω (c, Sum.inl ())` (as in `cg_field_val_jet`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {X : Θ → Ω → V4}

private lemma cgjd1_jet0 (ω : Ω) (c : Fin 4) : jetVec X ω (c, Sum.inl ()) = X 0 ω c := by
  unfold jetVec
  exact iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := fun θ => X θ ω c) (x := (0 : Θ)) (m := fun i => Fin.elim0 i)

private lemma cgjd1_jet1 (ω : Ω) (c : Fin 4) (k : Fin 3) :
    jetVec X ω (c, Sum.inr (Sum.inl k)) = fderiv ℝ (fun θ => X θ ω c) 0 (Pi.single k 1) := by
  unfold jetVec
  exact iteratedFDeriv_one_apply (𝕜 := ℝ) (f := fun θ => X θ ω c) (x := (0 : Θ)) (m := fun _ => Pi.single k 1)

theorem cg_jet1 {ω : Ω} (hω : ContDiff ℝ 2 (fun θ => X θ ω)) (c : Fin 4) (a : Θ) :
    fderiv ℝ (fun θ => X θ ω c) 0 a = cgJ1 (jetVec X ω) c a := by
  unfold cgJ1
  simp only [cgjd1_jet1]
  have ha : a = ∑ k : Fin 3, a k • (Pi.single k (1 : ℝ) : Θ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]

theorem cg_fderiv_field {ω : Ω} (hω : ContDiff ℝ 2 (fun θ => X θ ω)) (θ a : Θ) :
    fderiv ℝ (cgField X ω) θ a = ∑ c : Fin 4, 2 * X θ ω c * fderiv ℝ (fun θ' => X θ' ω c) θ a := by
  have hd : ∀ c : Fin 4, DifferentiableAt ℝ (fun θ' => X θ' ω c) θ := fun c =>
    ((contDiff_pi.mp hω c).differentiable (by norm_num)) θ
  have hf : HasFDerivAt (cgField X ω)
      (∑ c : Fin 4, ((2 : ℕ) • (X θ ω c) ^ (2 - 1)) • fderiv ℝ (fun θ' => X θ' ω c) θ) θ := by
    have : cgField X ω = fun θ' => ∑ c : Fin 4, (X θ' ω c) ^ 2 := by
      funext θ'; simp [cgField, twoF]
    rw [this]
    exact HasFDerivAt.fun_sum fun c _ => (hd c).hasFDerivAt.pow 2
  rw [hf.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [smul_apply, smul_eq_mul]
  simp

theorem cg_field_val_jet (ω : Ω) : cgField X ω 0 = cgJVal (jetVec X ω) := by
  unfold cgField twoF cgJVal
  simp [cgjd1_jet0]

theorem cg_grad_jet {ω : Ω} (hω : ContDiff ℝ 2 (fun θ => X θ ω)) (J : Face) :
    cgGrad (cgField X ω) J 0 = cgJGrad (jetVec X ω) J := by
  funext i
  unfold cgGrad cgJGrad
  rw [cg_fderiv_field hω]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [cg_jet1 hω c]
  rw [cgjd1_jet0]

end GwPaper.Cr
