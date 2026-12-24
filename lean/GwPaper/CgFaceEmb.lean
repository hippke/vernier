-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgDefs

/-!
# CgFaceEmb: `faceEmb J` is affine with linear part `v ↦ Σ_i v_i • faceTan J i`

Source: CrDefs (`faceEmb`, `faceTan`); the design notes of part Cg step 1 ("the face gradient is `⟨z, faceTan J i⟩`").

## Statements
* `cg_faceTan_free`: along a free coordinate `c` the tangent `faceTan J i` is the unit vector: `faceTan J i c = δ_{c i}`
  (the off-axis entries `-1/τ`, `5/τ²` of `faceTan J 0` sit in coordinates whose constraint is ACTIVE).
* `cg_faceEmb_apply_free`: free coordinates of `faceEmb J v` are `v`.
* `cg_faceEmb_affine`: `faceEmb J v = faceEmb J 0 + Σ_i v i • faceTan J i`.
* `cg_faceEmb_add_smul`, `cg_faceEmb_line`: lines in face coordinates map to lines with direction `Σ x_i faceTan J i`.
* `cg_faceEmb_hasFDerivAt`, `cg_faceEmb_continuous`.

## Proof plan
* `cg_faceTan_free`: `obtain ⟨i, hi⟩ := i`; `fin_cases c <;> fin_cases i` (or `rcases` on `Fin 3`), `simp [faceTan, hc, hi,
  Pi.single_apply]`; the cases `c ≠ i` with `i = 0` use `J c = 1`, so `J 1 = 0` / `J 2 = 2` are false.
* `cg_faceEmb_apply_free`: `obtain ⟨i, hi⟩ := i; fin_cases i <;> simp [faceEmb, hi]` (the `dif_pos` branch).
* `cg_faceEmb_affine`: `funext c; fin_cases c`; in each coordinate, case on `J 0, J 1, J 2 ∈ {0,1,2}`
  (`have : J k = 0 ∨ J k = 1 ∨ J k = 2 := by omega` after `Fin.val` or `fin_cases (J k)` via `match`), `simp [faceEmb,
  faceTan, Finset.sum_apply, Pi.single_apply]`. The sum over `FreeIdx J` is rewritten by `Fintype.sum_subtype`-type
  lemmas (`Finset.sum_subtype` with `Finset.univ.filter (J · = 1)`), or by `cg_faceTan_free` + `cg_faceEmb_apply_free`
  for the free coordinates and a direct check for the active ones (`c1 = -(c0/τ)`, `c2 = 5 c0/τ²` are affine in `c0`).
* `cg_faceEmb_add_smul`: `cg_faceEmb_affine` twice, `Finset.sum_add_distrib`, `add_smul`, `Finset.smul_sum`, `smul_smul`.
* `cg_faceEmb_line`: `cg_faceEmb_add_smul` with `x = Pi.single i 1`, `Finset.sum_pi_single'`-type simp.
* `cg_faceEmb_hasFDerivAt`: `rw [show faceEmb J = fun v => faceEmb J 0 + _ from funext cg_faceEmb_affine]`;
  `(ContinuousLinearMap.hasFDerivAt _).const_add` after checking `(Σ_i proj_i.smulRight t_i) v = Σ_i v i • t_i` (`simp`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section


namespace GwPaper.Cr

/-- Sum over the free indices as a sum over `Fin 3` with a dependent `if`. -/
theorem cg_sum_free {β : Type*} [AddCommMonoid β] (J : Face) (g : FreeIdx J → β) :
    ∑ i : FreeIdx J, g i = ∑ k : Fin 3, if h : J k = 1 then g ⟨k, h⟩ else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => J k = 1)
    (fun k : Fin 3 => if h : J k = 1 then g ⟨k, h⟩ else 0)]
  have e1 : ∀ x : {k // J k = 1}, (if h : J x.1 = 1 then g ⟨x.1, h⟩ else 0) = g x := fun x => by
    simp [x.2]
  have e2 : ∀ x : {k // ¬ J k = 1}, (if h : J x.1 = 1 then g ⟨x.1, h⟩ else 0) = 0 := fun x => by
    simp [x.2]
  simp only [e1, e2, Finset.sum_const_zero, add_zero]

theorem cg_faceTan_free (J : Face) (i : FreeIdx J) (c : Fin 3) (hc : J c = 1) :
    faceTan J i c = if c = i.1 then 1 else 0 := by
  obtain ⟨i, hi⟩ := i
  by_cases h0 : i = 0
  · subst h0
    have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases h3 c with rfl | rfl | rfl <;> simp [faceTan, hc]
  · simp [faceTan, h0, Pi.single_apply]

theorem cg_faceEmb_apply_free (J : Face) (v : FreeIdx J → ℝ) (i : FreeIdx J) : faceEmb J v i = v i := by
  obtain ⟨i, hi⟩ := i
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 i with rfl | rfl | rfl <;> simp [faceEmb, hi]

theorem cg_faceEmb_affine (J : Face) (v : FreeIdx J → ℝ) :
    faceEmb J v = faceEmb J 0 + ∑ i : FreeIdx J, v i • faceTan J i := by
  rw [cg_sum_free J (fun i => v i • faceTan J i.1), Fin.sum_univ_three]
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 (J 0) with h0 | h0 | h0 <;> rcases h3 (J 1) with h1 | h1 | h1 <;>
    rcases h3 (J 2) with h2 | h2 | h2 <;>
    (funext c; fin_cases c <;>
      simp [faceEmb, faceTan, h0, h1, h2, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply] <;> ring)

theorem cg_faceEmb_add_smul (J : Face) (v x : FreeIdx J → ℝ) (t : ℝ) :
    faceEmb J (v + t • x) = faceEmb J v + t • ∑ i : FreeIdx J, x i • faceTan J i := by
  rw [cg_faceEmb_affine J (v + t • x), cg_faceEmb_affine J v, Finset.smul_sum]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, smul_smul]
  abel

theorem cg_faceEmb_line (J : Face) (v : FreeIdx J → ℝ) (i : FreeIdx J) (t : ℝ) :
    faceEmb J (v + t • Pi.single i 1) = faceEmb J v + t • faceTan J i := by
  have hs : ∑ j : FreeIdx J, (Pi.single i (1 : ℝ) : FreeIdx J → ℝ) j • faceTan J j.1 = faceTan J i.1 := by
    simp [Pi.single_apply, ite_smul]
  rw [cg_faceEmb_add_smul, hs]

theorem cg_faceEmb_hasFDerivAt (J : Face) (v : FreeIdx J → ℝ) :
    HasFDerivAt (faceEmb J)
      (∑ i : FreeIdx J, (ContinuousLinearMap.proj i : (FreeIdx J → ℝ) →L[ℝ] ℝ).smulRight (faceTan J i)) v := by
  have hf : faceEmb J = fun w => faceEmb J 0 +
      (∑ i : FreeIdx J, (ContinuousLinearMap.proj i : (FreeIdx J → ℝ) →L[ℝ] ℝ).smulRight (faceTan J i)) w := by
    funext w
    rw [cg_faceEmb_affine J w]
    simp
  rw [hf]
  exact HasFDerivAt.const_add _ (ContinuousLinearMap.hasFDerivAt _)

theorem cg_faceEmb_continuous (J : Face) : Continuous (faceEmb J) := by
  exact continuous_iff_continuousAt.2 fun v => (cg_faceEmb_hasFDerivAt J v).continuousAt

end GwPaper.Cr
