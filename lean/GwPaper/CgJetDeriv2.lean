-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgJetDeriv1

/-!
# CgJetDeriv2: the face Hessian of 2F at 0 in terms of the jet

* `cg_jet2`: `fderiv (θ ↦ fderiv (X · ω c) θ b) 0 a = Σ_k Σ_l a_k b_l ∂_k∂_l X_c(0) = cgJ2 (jetVec X ω) c a b`.
* `cg_hess_jet`: `cgHess (cgField X ω) J 0 = cgJHess (jetVec X ω) J`.

## Proof plan
* `cg_jet2`: let `f = (X · ω c)` (C²: `contDiff_pi.mp hω c`). `θ ↦ fderiv f θ b = (apply b) ∘ fderiv f` with `fderiv f`
  differentiable (`(hf.fderiv_right (m := 1) le_rfl).differentiable le_rfl`), so the LHS is `fderiv (fderiv f) 0 a b`
  (`fderiv_clm_apply`, `fderiv_const`, simp). The jet entry is `iteratedFDeriv ℝ 2 f 0 ![e_k, e_l] = fderiv (fderiv f) 0 e_k e_l`
  (`iteratedFDeriv_two_apply`, `Matrix.cons_val_zero`, `Matrix.cons_val_one`). Expand `a = Σ a_k e_k`, `b = Σ b_l e_l`
  (`Finset.univ_sum_single`), `map_sum`, `map_smul`, `ContinuousLinearMap.sum_apply`, `smul_apply`, `Finset.mul_sum`, ring.
* `cg_hess_jet`: `ext i i'`; `cgHess` entry is `fderiv (θ ↦ fderiv (cgField X ω) θ t_i) 0 t_i'`. By `cg_fderiv_field` (at every
  `θ`, `funext`), the inner function is `θ ↦ Σ_c 2 X_c(θ) · fderiv X_c θ t_i`. Product rule (`HasFDerivAt.sum`,
  `HasFDerivAt.mul`, `.const_mul`), each factor differentiable (C² components; `θ ↦ fderiv X_c θ t_i` is C¹). Value:
  `Σ_c 2 (fderiv X_c 0 t_i' · fderiv X_c 0 t_i + X_c(0) · fderiv (θ ↦ fderiv X_c θ t_i) 0 t_i')`; then `cg_jet1` (twice),
  `cg_jet2` (with `a = t_i'`, `b = t_i`), `X 0 ω c = jetVec X ω (c, Sum.inl ())`; `unfold cgJHess`; `ring`/`Finset.sum_congr`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {X : Θ → Ω → V4}

private lemma cgjd2_jet2 (ω : Ω) (c : Fin 4) (k l : Fin 3) :
    jetVec X ω (c, Sum.inr (Sum.inr (k, l))) =
      fderiv ℝ (fderiv ℝ (fun θ => X θ ω c)) 0 (Pi.single k 1) (Pi.single l 1) := by
  unfold jetVec
  have := iteratedFDeriv_two_apply (𝕜 := ℝ) (f := fun θ => X θ ω c) (z := (0 : Θ))
    (m := ![Pi.single k 1, Pi.single l 1])
  exact this

private lemma cgjd2_jet0 (ω : Ω) (c : Fin 4) : jetVec X ω (c, Sum.inl ()) = X 0 ω c := by
  unfold jetVec
  exact iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := fun θ => X θ ω c) (x := (0 : Θ)) (m := fun i => Fin.elim0 i)

private lemma cgjd2_lhs {ω : Ω} (hω : ContDiff ℝ 2 (fun θ => X θ ω)) (c : Fin 4) (b : Θ) :
    fderiv ℝ (fun θ => fderiv ℝ (fun θ' => X θ' ω c) θ b) 0 =
      (fderiv ℝ (fderiv ℝ (fun θ => X θ ω c)) 0).flip b := by
  have hf : ContDiff ℝ 2 (fun θ => X θ ω c) := contDiff_pi.mp hω c
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun θ => X θ ω c)) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero 0
  have := fderiv_clm_apply (c := fderiv ℝ (fun θ => X θ ω c)) (u := fun _ : Θ => b) (x := (0 : Θ))
    hd (differentiableAt_const b)
  simpa using this

theorem cg_jet2 {ω : Ω} (hω : ContDiff ℝ 2 (fun θ => X θ ω)) (c : Fin 4) (a b : Θ) :
    fderiv ℝ (fun θ => fderiv ℝ (fun θ' => X θ' ω c) θ b) 0 a = cgJ2 (jetVec X ω) c a b := by
  rw [cgjd2_lhs hω]
  unfold cgJ2
  simp only [cgjd2_jet2]
  have ha : a = ∑ k : Fin 3, a k • (Pi.single k (1 : ℝ) : Θ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ l : Fin 3, b l • (Pi.single l (1 : ℝ) : Θ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [ContinuousLinearMap.flip_apply]
  conv_lhs => rw [ha, hb]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem cg_hess_jet {ω : Ω} (hω : ContDiff ℝ 2 (fun θ => X θ ω)) (J : Face) :
    cgHess (cgField X ω) J 0 = cgJHess (jetVec X ω) J := by
  ext i i'
  unfold cgHess cgJHess
  have hf : ∀ c : Fin 4, ContDiff ℝ 2 (fun θ => X θ ω c) := fun c => contDiff_pi.mp hω c
  have hfun : (fun θ => fderiv ℝ (cgField X ω) θ (faceTan J i)) =
      fun θ => ∑ c : Fin 4, 2 * X θ ω c * fderiv ℝ (fun θ' => X θ' ω c) θ (faceTan J i) := by
    funext θ; exact cg_fderiv_field hω θ _
  rw [hfun]
  have hX : ∀ c : Fin 4, HasFDerivAt (fun θ => X θ ω c) (fderiv ℝ (fun θ => X θ ω c) 0) 0 := fun c =>
    (((hf c).differentiable (by norm_num)) 0).hasFDerivAt
  have hY : ∀ c : Fin 4, HasFDerivAt (fun θ => fderiv ℝ (fun θ' => X θ' ω c) θ (faceTan J i))
      (fderiv ℝ (fun θ => fderiv ℝ (fun θ' => X θ' ω c) θ (faceTan J i)) 0) 0 := by
    intro c
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun θ => X θ ω c)) 0 :=
      ((hf c).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero 0
    have := hd.clm_apply (differentiableAt_const (faceTan J i))
    exact this.hasFDerivAt
  have hsum : HasFDerivAt (fun θ => ∑ c : Fin 4, 2 * X θ ω c * fderiv ℝ (fun θ' => X θ' ω c) θ (faceTan J i))
      (∑ c : Fin 4, ((2 * X 0 ω c) • fderiv ℝ (fun θ => fderiv ℝ (fun θ' => X θ' ω c) θ (faceTan J i)) 0
        + (fderiv ℝ (fun θ' => X θ' ω c) 0 (faceTan J i)) • (2 : ℝ) • fderiv ℝ (fun θ => X θ ω c) 0)) 0 := by
    refine HasFDerivAt.fun_sum fun c _ => ?_
    have h1 := ((hX c).const_mul 2).mul (hY c)
    convert h1 using 1
  rw [hsum.fderiv]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h2 := cg_jet2 hω c (faceTan J i') (faceTan J i)
  have h3 := cg_jet1 hω c (faceTan J i')
  have h4 := cg_jet1 hω c (faceTan J i)
  have h5 := cgjd2_jet0 (X := X) ω c
  rw [← h2, ← h5]
  rw [← h3, ← h4]
  ring

end GwPaper.Cr
