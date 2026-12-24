-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: rotation invariance of the standard Gaussian and the value/rest split

## Proof plan
* `ch_std_blockAct`: `chStd (Fin 4 × Fin n)` is the product over `j : Fin n` of `chStd (Fin 4)` (reindex with
  `MeasurableEquiv.curry`/`MeasurableEquiv.piCongrLeft` and `measurePreserving_piCongrLeft`,
  `Measure.pi_pi`); on each block `chBlockAct O` acts as `O.mulVec`. `chStd (Fin 4)` is invariant under an orthogonal
  `O`: transport to `stdGaussian (EuclideanSpace ℝ (Fin 4))` with `map_pi_eq_stdGaussian`, then `stdGaussian_map` for
  the linear isometry equivalence given by `O` (`Matrix.toEuclideanLin`, orthogonal ⇒ isometry:
  `Matrix.UnitaryGroup`/`Matrix.mem_orthogonalGroup_iff` with `Oᵀ O = 1`). Products of measure-preserving maps:
  `MeasurePreserving.pi` (or `measurePreserving_pi`).
* `ch_glue_mp`: `chGlue` is the inverse of the measurable equivalence `Noise → ℝ ≃ (Fin 4 → ℝ) × (Noise' → ℝ)` that
  splits off `j = 0` (`Fin.consEquiv`/`MeasurableEquiv.piFinSuccAbove` along the second coordinate, after currying);
  `measurePreserving_piFinSuccAbove` for product measures (`Measure.pi` of `gaussianReal`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- An orthogonal matrix acting on a finite index type as a linear isometry equivalence of `EuclideanSpace`. -/
private def chOrthoIso {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : Mᵀ * M = 1) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun y := WithLp.toLp 2 (M.mulVec (WithLp.ofLp y))
  invFun y := WithLp.toLp 2 (Mᵀ.mulVec (WithLp.ofLp y))
  map_add' y z := by simp [Matrix.mulVec_add]
  map_smul' c y := by simp [Matrix.mulVec_smul]
  left_inv y := by
    simp [Matrix.mulVec_mulVec, hM]
  right_inv y := by
    have hM' : M * Mᵀ = 1 := mul_eq_one_comm.mp hM
    simp [Matrix.mulVec_mulVec, hM']
  norm_map' y := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq,
      Real.norm_eq_abs, sq_abs]
    congr 1
    have h1 : ∀ v : ι → ℝ, ∑ i, (M.mulVec v i) ^ 2 = ∑ i, v i ^ 2 := by
      intro v
      have : (M.mulVec v) ⬝ᵥ (M.mulVec v) = v ⬝ᵥ v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM,
          Matrix.one_mulVec]
      simpa [dotProduct, sq] using this
    exact h1 _

theorem ch_std_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : Mᵀ * M = 1) :
    MeasurePreserving M.mulVec (chStd ι) (chStd ι) := by
  have hfac : M.mulVec = WithLp.ofLp ∘ (chOrthoIso M hM) ∘ WithLp.toLp 2 := by
    funext y; rfl
  have hpi : chStd ι = (stdGaussian (EuclideanSpace ℝ ι)).map WithLp.ofLp := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [chStd, Function.comp_def]
  refine ⟨by fun_prop, ?_⟩
  rw [hfac, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    chStd, map_pi_eq_stdGaussian, stdGaussian_map, ← chStd, hpi]

theorem ch_std_blockAct {n : ℕ} (O : Matrix (Fin 4) (Fin 4) ℝ) (hO : Oᵀ * O = 1) :
    MeasurePreserving (chBlockAct (n := n) O) (chStd (Fin 4 × Fin n)) (chStd (Fin 4 × Fin n)) := by
  classical
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ,
      M = fun m m' => if m.2 = m'.2 then O m.1 m'.1 else 0 := ⟨_, rfl⟩
  have hMe : ∀ m m', M m m' = if m.2 = m'.2 then O m.1 m'.1 else 0 := by intro m m'; rw [hMdef]
  have hMt : Mᵀ * M = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply, hMe, Matrix.one_apply, Prod.mk.injEq]
    have hO' : ∀ a b, ∑ c, O c a * O c b = if a = b then 1 else 0 := by
      intro a b
      have := congrFun (congrFun hO a) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    by_cases hij : i = j
    · subst hij
      simp [hO']
    · simp [hij]
      intro c
      exact absurd c.symm hij
  have hfun : chBlockAct (n := n) O = M.mulVec := by
    funext ξ ⟨c, i⟩
    simp [chBlockAct, Matrix.mulVec, dotProduct, hMe, Fintype.sum_prod_type]
  rw [hfun]
  exact ch_std_mulVec M hMt

theorem ch_glue_mp :
    MeasurePreserving (fun p : (Fin 4 → ℝ) × (Noise' → ℝ) => chGlue p.1 p.2)
      ((chStd (Fin 4)).prod (chStd Noise')) (chStd Noise) := by
  have : ∀ ι : Type, ∀ [Fintype ι], IsProbabilityMeasure (chStd ι) := fun ι _ => by
    unfold chStd; infer_instance
  have hmeas : Measurable (fun p : (Fin 4 → ℝ) × (Noise' → ℝ) => chGlue p.1 p.2) := by
    refine measurable_pi_iff.mpr fun m => ?_
    obtain ⟨c, j⟩ := m
    refine Fin.cases ?_ (fun j' => ?_) j
    · have : (fun p : (Fin 4 → ℝ) × (Noise' → ℝ) => chGlue p.1 p.2 (c, 0)) = fun p => p.1 c := by
        funext p; simp [chGlue]
      rw [this]; exact (measurable_pi_apply c).comp measurable_fst
    · have : (fun p : (Fin 4 → ℝ) × (Noise' → ℝ) => chGlue p.1 p.2 (c, j'.succ)) = fun p => p.2 (c, j') := by
        funext p; simp [chGlue]
      rw [this]; exact (measurable_pi_apply (c, j')).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin 4 → ℝ) × (Noise' → ℝ) => chGlue p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun c : Fin 4 => s (c, 0)) ×ˢ (Set.univ.pi fun p : Noise' => s (p.1, p.2.succ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun c => ?_, fun p => ?_⟩
      · simpa [chGlue] using h (c, 0)
      · simpa [chGlue] using h (p.1, p.2.succ)
    · rintro ⟨h1, h2⟩ ⟨c, j⟩
      refine Fin.cases ?_ (fun j' => ?_) j
      · simpa [chGlue] using h1 c
      · simpa [chGlue] using h2 (c, j')
  rw [hpre, Measure.prod_prod, chStd, chStd, Measure.pi_pi, Measure.pi_pi, Fintype.prod_prod_type,
    Fintype.prod_prod_type]
  simp only [Fin.prod_univ_succ, Finset.prod_mul_distrib]

end GwPaper.Cr
