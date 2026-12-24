-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChGaussUniq

/-!
# Ch: probability that a Gaussian linear image falls in a small box

For `η ~ N(0, I₃)` and `L : k × 3` with `det(L Lᵀ) > 0`:
`P(|(Lη)_i| ≤ b ∀ i) ≤ (2b)^k (2π)^{-k/2} det(L Lᵀ)^{-1/2}` (valid for every `b ≥ 0`; no limit needed).

## Proof plan
* `Σ = L Lᵀ` is positive definite; `C = CFC.sqrt Σ` is PD with `C Cᵀ = Σ` and `det C = √det Σ` (`Matrix.det_sqrt`).
* `ch_gauss_law_eq` with `Y = L.mulVec` on `chStd (Fin 3)` (Gaussian: linear image) and `A = C` gives
  `(chStd (Fin 3)).map L.mulVec = (chStd k).map C.mulVec`.
* `P(Cζ ∈ box) = chStd k (C⁻¹ '' box)`; `chStd k` has density `Π φ(ζ_i) ≤ (2π)^{-k/2}` w.r.t. Lebesgue
  (`Measure.pi` of `gaussianReal_of_var_ne_zero`, `withDensity`, `gaussianPDFReal_le`-type bound `φ ≤ 1/√(2π)`), so
  `≤ (2π)^{-k/2} vol(C⁻¹ box) = (2π)^{-k/2} (2b)^k / |det C|` (`MeasureTheory.Measure.addHaar_preimage_linearMap`,
  `Real.volume_pi_Icc`/`volume_pi` of the box `Π [-b, b]`).
* `k = 0` (empty index): both sides are `1`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder

noncomputable section

namespace GwPaper.Cr

private lemma chgb_dens_le (x : ℝ) : gaussianPDF 0 1 x ≤ ENNReal.ofReal (√(2 * π))⁻¹ := by
  show ENNReal.ofReal (gaussianPDFReal 0 1 x) ≤ _
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_def]
  have hexp : rexp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
  calc (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * rexp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
      ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (√(2 * π))⁻¹ := by simp

private lemma chgb_gauss_le : gaussianReal 0 1 ≤ ((√(2 * π))⁻¹.toNNReal) • (volume : Measure ℝ) := by
  intro s
  rw [gaussianReal_apply 0 one_ne_zero s, Measure.coe_nnreal_smul_apply, ← setLIntegral_const]
  exact lintegral_mono fun x => chgb_dens_le x

private lemma chgb_pi_mono {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ ν : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.pi, Measure.pi, toMeasure_apply _ _ hs, toMeasure_apply _ _ hs]
  have : OuterMeasure.pi (fun i => (μ i).toOuterMeasure) ≤ OuterMeasure.pi (fun i => (ν i).toOuterMeasure) := by
    refine OuterMeasure.le_boundedBy.2 (fun t => ?_)
    refine (OuterMeasure.boundedBy_le t).trans ?_
    exact Finset.prod_le_prod' fun i _ => h i _
  exact this s

private lemma chgb_std_le {κ : Type*} [Fintype κ] (S : Set (κ → ℝ)) :
    chStd κ S ≤ ENNReal.ofReal (√(2 * π))⁻¹ ^ Fintype.card κ * volume S := by
  have h1 : chStd κ ≤ Measure.pi (fun _ : κ => ((√(2 * π))⁻¹.toNNReal) • (volume : Measure ℝ)) :=
    chgb_pi_mono fun _ => chgb_gauss_le
  have h2 : Measure.pi (fun _ : κ => ((√(2 * π))⁻¹.toNNReal) • (volume : Measure ℝ)) =
      ENNReal.ofReal (√(2 * π))⁻¹ ^ Fintype.card κ • (volume : Measure (κ → ℝ)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [smul_apply, volume_pi, Measure.pi_pi, smul_eq_mul]
    simp only [Measure.coe_nnreal_smul_apply, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
    rfl
  calc chStd κ S ≤ _ := h1 S
    _ = _ := by rw [h2]; rfl

private lemma chgb_gl (κ : Type*) [Fintype κ] [DecidableEq κ] :
    HasGaussianLaw (fun η : κ → ℝ => η) (chStd κ) := by
  have : IsProbabilityMeasure (chStd κ) := by unfold chStd; infer_instance
  have hi : iIndepFun (fun (i : κ) (η : κ → ℝ) => η i) (chStd κ) :=
    iIndepFun_pi (μ := fun _ : κ => gaussianReal 0 1) (X := fun _ => (id : ℝ → ℝ))
      (fun _ => aemeasurable_id)
  refine iIndepFun.hasGaussianLaw (fun i => ?_) hi
  have : (chStd κ).map (fun η : κ → ℝ => η i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) i).map_eq
  exact ⟨(measurable_pi_apply i).aemeasurable, by rw [this]; infer_instance⟩

private lemma chgb_mean {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ) :
    ∫ η, η a ∂chStd κ = 0 := by
  have h : (chStd κ).map (fun η : κ → ℝ => η a) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) a).map_eq
  have := integral_map (μ := chStd κ) (φ := fun η : κ → ℝ => η a) (f := fun x : ℝ => x)
    (measurable_pi_apply a).aemeasurable (by fun_prop)
  rw [h, integral_id_gaussianReal] at this
  exact this.symm

private lemma chgb_cov {κ : Type*} [Fintype κ] [DecidableEq κ] (a b : κ) :
    ∫ η, η a * η b ∂chStd κ = if a = b then 1 else 0 := by
  have : IsProbabilityMeasure (chStd κ) := by unfold chStd; infer_instance
  have hi : iIndepFun (fun (i : κ) (η : κ → ℝ) => η i) (chStd κ) :=
    iIndepFun_pi (μ := fun _ : κ => gaussianReal 0 1) (X := fun _ => (id : ℝ → ℝ))
      (fun _ => aemeasurable_id)
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have h : (chStd κ).map (fun η : κ → ℝ => η a) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) a).map_eq
    have := integral_map (μ := chStd κ) (φ := fun η : κ → ℝ => η a) (f := fun x : ℝ => x * x)
      (measurable_pi_apply a).aemeasurable (by fun_prop)
    rw [h] at this
    rw [← this]
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simpa using integral_id_gaussianReal (μ := 0) (v := 1))] at hv
    simpa [sq] using hv
  · simp only [hab, ite_false]
    have hind := hi.indepFun hab
    have := hind.integral_fun_mul_eq_mul_integral (X := fun η : κ → ℝ => η a) (Y := fun η => η b)
      (measurable_pi_apply a).aestronglyMeasurable (measurable_pi_apply b).aestronglyMeasurable
    rw [this]
    have h1 := chgb_mean (κ := κ) a
    simp [h1]

theorem ch_gauss_box {k : Type*} [Fintype k] [DecidableEq k] (L : Matrix k (Fin 3) ℝ)
    (hL : 0 < (L * Lᵀ).det) {b : ℝ} (hb : 0 ≤ b) :
    chStd (Fin 3) {η | ∀ i, |L.mulVec η i| ≤ b} ≤
      ENNReal.ofReal ((2 * b) ^ Fintype.card k * (2 * π) ^ (-(Fintype.card k : ℝ) / 2) /
        Real.sqrt (L * Lᵀ).det) := by
  classical
  have hdet0 : (L * Lᵀ).det ≠ 0 := hL.ne'
  have hpsd : (L * Lᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose L
  have hnn : (0 : Matrix k k ℝ) ≤ L * Lᵀ := hpsd.nonneg
  set C : Matrix k k ℝ := CFC.sqrt (L * Lᵀ) with hC
  have hCC : C * C = L * Lᵀ := CFC.sqrt_mul_sqrt_self _ hnn
  have hCT : Cᵀ = C := by
    have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (L * Lᵀ))).1
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hsymm : ∀ m j, C m j = C j m := fun m j => by
    have := congrFun (congrFun hCT j) m
    simpa using this
  have hdetC : C.det ^ 2 = (L * Lᵀ).det := by rw [sq, ← Matrix.det_mul, hCC]
  have hCne : C.det ≠ 0 := fun h => hdet0 (by rw [← hdetC, h]; norm_num)
  have hsq : |C.det| = √(L * Lᵀ).det := by rw [← hdetC, Real.sqrt_sq_eq_abs]
  have : IsProbabilityMeasure (chStd (Fin 3)) := by unfold chStd; infer_instance
  have hm : ∀ a, MemLp (fun η : Fin 3 → ℝ => η a) 2 (chStd (Fin 3)) := fun a =>
    ((chgb_gl (Fin 3)).eval (X := fun i (η : Fin 3 → ℝ) => η i) a).memLp_two
  have hint : ∀ a, Integrable (fun η : Fin 3 → ℝ => η a) (chStd (Fin 3)) := fun a =>
    (hm a).integrable (by norm_num)
  have hprod : ∀ a b, Integrable (fun η : Fin 3 → ℝ => η a * η b) (chStd (Fin 3)) := fun a b =>
    (hm a).integrable_mul (hm b)
  have hlaw : (chStd (Fin 3)).map L.mulVec = (chStd k).map C.mulVec := by
    have hg : HasGaussianLaw L.mulVec (chStd (Fin 3)) :=
      (chgb_gl (Fin 3)).map_fun (L := (Matrix.mulVecLin L).toContinuousLinearMap)
    refine ch_gauss_law_eq (P := chStd (Fin 3)) (Y := L.mulVec) hg ?_ C ?_
    · intro i
      simp only [Matrix.mulVec, dotProduct]
      rw [integral_finsetSum _ (fun a _ => (hint a).const_mul _)]
      simp [integral_const_mul, chgb_mean]
    · intro i j
      have e1 : ∀ η : Fin 3 → ℝ, L.mulVec η i * L.mulVec η j =
          ∑ a, ∑ b, (L i a * L j b) * (η a * η b) := by
        intro η
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simp_rw [e1]
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => (hprod a b).const_mul _)]
      simp_rw [integral_finsetSum _ (fun b _ => (hprod _ b).const_mul _), integral_const_mul, chgb_cov]
      have : ∑ m, C i m * C j m = (L * Lᵀ) i j := by
        rw [← hCC, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun m _ => by rw [hsymm m j]
      rw [this, Matrix.mul_apply]
      simp [mul_ite]
  set B : Set (k → ℝ) := {y | ∀ i, |y i| ≤ b} with hB
  have hBm : MeasurableSet B := by
    have : B = ⋂ i, {y : k → ℝ | |y i| ≤ b} := by ext; simp [hB]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) (by fun_prop)
  have hS : {η : Fin 3 → ℝ | ∀ i, |L.mulVec η i| ≤ b} = L.mulVec ⁻¹' B := rfl
  rw [hS, ← Measure.map_apply (by fun_prop) hBm, hlaw, Measure.map_apply (by fun_prop) hBm]
  have hv : volume (C.mulVec ⁻¹' B) = ENNReal.ofReal |C.det⁻¹| * volume B := by
    have := Measure.addHaar_preimage_linearMap (μ := volume) (f := Matrix.toLin' C)
      (by rwa [LinearMap.det_toLin']) B
    have hf : ⇑(Matrix.toLin' C) = C.mulVec := funext fun x => Matrix.toLin'_apply C x
    rw [hf, LinearMap.det_toLin'] at this
    exact this
  have hvB : volume B = ENNReal.ofReal (2 * b) ^ Fintype.card k := by
    have : B = Set.pi univ (fun _ : k => Icc (-b) b) := by
      ext y
      simp only [hB, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, abs_le]
      exact Iff.rfl
    rw [this, volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ]
    congr 2; ring
  have h2π : (2 * π) ^ (-(Fintype.card k : ℝ) / 2) = ((√(2 * π))⁻¹) ^ Fintype.card k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have key : ((√(2 * π))⁻¹) ^ Fintype.card k * (|C.det⁻¹| * (2 * b) ^ Fintype.card k) =
      (2 * b) ^ Fintype.card k * (2 * π) ^ (-(Fintype.card k : ℝ) / 2) / √(L * Lᵀ).det := by
    rw [h2π, abs_inv, hsq]; ring
  have hc : (0 : ℝ) ≤ (√(2 * π))⁻¹ := by positivity
  have h2b : (0 : ℝ) ≤ 2 * b := by positivity
  refine (chgb_std_le _).trans (le_of_eq ?_)
  rw [hv, hvB, ← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_pow h2b,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity), key]

end GwPaper.Cr
