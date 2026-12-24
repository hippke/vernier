-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaSerLaw
import GwPaper.CaGPi

/-!
# Ca: the generic Gaussian series field is a centred Gaussian process with covariance `Σ_m w w`

**Plan.**
* `ca_ser_gaussian`: for a finset `I`, the vector `ω ↦ I.restrict (caSerX w ρ · ω) : I → V4` has, for every
  `L : StrongDual ℝ (I → V4)`, `L y = Σ_{θ∈I} Σ_i L(single θ (single i 1)) y θ i` (`map_sum`, `pi_eq_sum_univ`
  twice); with `a θ i = L (...)` (extended by `0` outside `I`, sum over `I.attach` / `Finset.sum_coe_sort`)
  `ca_ser_lin_law` gives a centred Gaussian law; conclude with `ca_hasGaussianLaw_of_dual`
  (`AEMeasurable` from `ca_ser_meas`, `measurable_pi_lambda`).
* `ca_ser_mean`: law of coordinate `i` is `N(0, ·)` (`ca_ser_lin_law` with `s = {θ}`, `a = single i 1`);
  `integral_map` + `integral_id_gaussianReal`.
* `ca_ser_cov`: `ca_ser_lin_law` gives `E[Y²] = v` for `Y = X θ i`, `X θ' j`, and `X θ i + X θ' j`
  (second moment of `N(0,v)`: `integral_map`, `variance_id_gaussianReal` + mean 0, or `integral_sq_gaussianReal`);
  polarisation `xy = ((x+y)² - x² - y²)/2` (integrability: `memLp_two` of Gaussians, `MemLp.integrable_mul`) and
  `Σ (u+u')² - Σ u² - Σ u'² = 2 Σ u u'` for summable squares (`tsum_add`, `Summable.mul_left`; summability
  from `|w θ m i| ≤ C ρ m`, `ρ` summable hence bounded). For `θ = θ'`, `i = j` use `s = {θ}`; the finset
  `{θ, θ'}` needs `θ ≠ θ'` or `Finset.sum_pair` care. About 200 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {M : Type*} [Countable M]

/-- Decomposition of a continuous linear functional on `ι → V4` along the unit vectors. -/
private lemma casm_dual_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] (L : StrongDual ℝ (ι → V4))
    (y : ι → V4) :
    L y = ∑ θ, ∑ i : Fin 4, y θ i * L (Pi.single θ (Pi.single i (1 : ℝ))) := by
  have hv : ∀ θ, (Pi.single θ (y θ) : ι → V4) =
      ∑ i : Fin 4, y θ i • (Pi.single θ (Pi.single i (1 : ℝ)) : ι → V4) := by
    intro θ
    ext c k
    by_cases h : c = θ
    · subst h
      simp [Finset.sum_apply, Pi.single_apply]
    · simp [Finset.sum_apply, h]
  have : y = ∑ θ, ∑ i : Fin 4, y θ i • (Pi.single θ (Pi.single i (1 : ℝ)) : ι → V4) := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    exact Finset.sum_congr rfl fun θ _ => hv θ
  conv_lhs => rw [this]
  simp [map_sum, map_smul]

private lemma casm_sum_ind (s : Finset Θ) (θ θ' : Θ) (hθ : θ ∈ s) (hθ' : θ' ∈ s) (i j : Fin 4)
    (g : Θ → V4) :
    ∑ t ∈ s, ∑ k : Fin 4,
      ((if t = θ then (if k = i then (1 : ℝ) else 0) else 0) +
        (if t = θ' then (if k = j then (1 : ℝ) else 0) else 0)) * g t k = g θ i + g θ' j := by
  classical
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul]
  have h1 : ∀ (a : Θ) (b : Fin 4), a ∈ s →
      ∑ t ∈ s, ∑ k : Fin 4, (if t = a then (if k = b then g t k else 0) else 0) = g a b := by
    intro a b ha
    have : ∀ t ∈ s, ∑ k : Fin 4, (if t = a then (if k = b then g t k else 0) else 0)
        = if t = a then g t b else 0 := by
      intro t _
      by_cases h : t = a
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' s a (fun t => g t b)]
    simp [ha]
  rw [h1 θ i hθ, h1 θ' j hθ']

private lemma casm_summable_mul {M : Type*} (ρ : M → ℝ) (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : Summable ρ)
    (a b : M → ℝ) (C C' : ℝ) (ha : ∀ m, |a m| ≤ C * ρ m) (hb : ∀ m, |b m| ≤ C' * ρ m) :
    Summable fun m => a m * b m := by
  set B := ∑' m, ρ m
  have hB : ∀ m, ρ m ≤ B := fun m => hρ.le_tsum m (fun j _ => hρ0 j)
  refine Summable.of_norm_bounded (g := fun m => (|C| * |C'| * B) * ρ m) (hρ.mul_left _) ?_
  intro m
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |a m| ≤ |C| * ρ m := (ha m).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hρ0 m))
  have h2 : |b m| ≤ |C'| * ρ m := (hb m).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (hρ0 m))
  calc |a m| * |b m| ≤ (|C| * ρ m) * (|C'| * ρ m) :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hρ0 m))
    _ = (|C| * |C'|) * (ρ m * ρ m) := by ring
    _ ≤ (|C| * |C'|) * (B * ρ m) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [hB m, hρ0 m]) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (|C| * |C'| * B) * ρ m := by ring

private lemma casm_hasGauss {M : Type*} [Countable M] (w : Θ → M → V4) (ρ : M → ℝ)
    (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : Summable ρ)
    (hw : ∀ θ, ∃ C, ∀ m i, |w θ m i| ≤ C * ρ m) (I : Finset Θ) :
    HasGaussianLaw (fun ω => I.restrict (fun θ => caSerX w ρ θ ω))
      (Measure.infinitePi fun _ : M => gaussianReal 0 1) := by
  classical
  have hmeas : Measurable fun ω : M → ℝ => I.restrict (fun θ => caSerX w ρ θ ω) := by
    refine measurable_pi_iff.2 fun θ => ?_
    exact ca_ser_meas w ρ hρ0 hw θ
  refine ca_hasGaussianLaw_of_dual hmeas.aemeasurable fun L => ?_
  let a : Θ → V4 := fun θ =>
    if h : θ ∈ I then (fun i => L (Pi.single (⟨θ, h⟩ : I) (Pi.single i (1 : ℝ)))) else 0
  have key : ∀ ω : M → ℝ, L (I.restrict (fun θ => caSerX w ρ θ ω)) =
      ∑ θ ∈ I, ∑ i, a θ i * caSerX w ρ θ ω i := by
    intro ω
    rw [casm_dual_decomp]
    rw [← Finset.sum_coe_sort I (fun θ => ∑ i, a θ i * caSerX w ρ θ ω i)]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [a, dif_pos θ.2, Finset.restrict]
    ring
  refine ⟨(∑' m, (∑ θ ∈ I, ∑ i, a θ i * w θ m i) ^ 2).toNNReal, ?_⟩
  have := ca_ser_lin_law w ρ hρ0 hρ hw I a
  simp_rw [key]
  exact this

theorem ca_ser_gaussian (w : Θ → M → V4) (ρ : M → ℝ) (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : Summable ρ)
    (hw : ∀ θ, ∃ C, ∀ m i, |w θ m i| ≤ C * ρ m) :
    IsGaussianProcess (caSerX w ρ) (Measure.infinitePi fun _ : M => gaussianReal 0 1) := by
  exact ⟨casm_hasGauss w ρ hρ0 hρ hw⟩

theorem ca_ser_mean (w : Θ → M → V4) (ρ : M → ℝ) (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : Summable ρ)
    (hw : ∀ θ, ∃ C, ∀ m i, |w θ m i| ≤ C * ρ m) (θ : Θ) (i : Fin 4) :
    ∫ ω, caSerX w ρ θ ω i ∂(Measure.infinitePi fun _ : M => gaussianReal 0 1) = 0 := by
  classical
  have h := ca_ser_lin_law w ρ hρ0 hρ hw {θ} (fun _ => Pi.single i (1 : ℝ))
  have hf : (fun ω => ∑ t ∈ ({θ} : Finset Θ), ∑ k, (Pi.single i (1 : ℝ) : V4) k * caSerX w ρ t ω k)
      = fun ω => caSerX w ρ θ ω i := by
    funext ω
    simp [Pi.single_apply]
  rw [hf] at h
  have hm : Measurable fun ω : M → ℝ => caSerX w ρ θ ω i :=
    (measurable_pi_apply i).comp (ca_ser_meas w ρ hρ0 hw θ)
  have := integral_map (μ := Measure.infinitePi fun _ : M => gaussianReal 0 1) (φ := fun ω : M → ℝ => caSerX w ρ θ ω i)
    hm.aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [h, integral_id_gaussianReal] at this
  exact this.symm

/-- Second moment of a combination. -/
private lemma casm_second {M : Type*} [Countable M] (w : Θ → M → V4) (ρ : M → ℝ)
    (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : Summable ρ)
    (hw : ∀ θ, ∃ C, ∀ m i, |w θ m i| ≤ C * ρ m) (s : Finset Θ) (a : Θ → V4) :
    Integrable (fun ω => (∑ θ ∈ s, ∑ i, a θ i * caSerX w ρ θ ω i) ^ 2)
        (Measure.infinitePi fun _ : M => gaussianReal 0 1) ∧
    ∫ ω, (∑ θ ∈ s, ∑ i, a θ i * caSerX w ρ θ ω i) ^ 2
        ∂(Measure.infinitePi fun _ : M => gaussianReal 0 1) =
      ∑' m, (∑ θ ∈ s, ∑ i, a θ i * w θ m i) ^ 2 := by
  set v : ℝ := ∑' m, (∑ θ ∈ s, ∑ i, a θ i * w θ m i) ^ 2 with hv
  have hv0 : 0 ≤ v := tsum_nonneg fun m => sq_nonneg _
  have h := ca_ser_lin_law w ρ hρ0 hρ hw s a
  have hm : Measurable fun ω : M → ℝ => ∑ θ ∈ s, ∑ i, a θ i * caSerX w ρ θ ω i := by
    refine Finset.measurable_sum _ fun θ _ => Finset.measurable_sum _ fun i _ => ?_
    exact ((measurable_pi_apply i).comp (ca_ser_meas w ρ hρ0 hw θ)).const_mul _
  constructor
  · have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v.toNNReal) :=
      (memLp_id_gaussianReal (μ := 0) (v := v.toNNReal) 2).integrable_sq
    rw [← h] at hi
    exact (integrable_map_measure (hi.aestronglyMeasurable) hm.aemeasurable).1 hi
  · have := integral_map (μ := Measure.infinitePi fun _ : M => gaussianReal 0 1)
      (φ := fun ω : M → ℝ => ∑ θ ∈ s, ∑ i, a θ i * caSerX w ρ θ ω i)
      hm.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [h] at this
    rw [← this]
    have h0 : (gaussianReal 0 v.toNNReal)[fun x : ℝ => x] = 0 := integral_id_gaussianReal
    have := variance_of_integral_eq_zero (μ := gaussianReal 0 v.toNNReal) (X := fun x : ℝ => x)
      aemeasurable_id h0
    rw [variance_fun_id_gaussianReal] at this
    rw [← this]
    simp [Real.coe_toNNReal _ hv0]

theorem ca_ser_cov (w : Θ → M → V4) (ρ : M → ℝ) (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : Summable ρ)
    (hw : ∀ θ, ∃ C, ∀ m i, |w θ m i| ≤ C * ρ m) (θ θ' : Θ) (i j : Fin 4) :
    ∫ ω, caSerX w ρ θ ω i * caSerX w ρ θ' ω j ∂(Measure.infinitePi fun _ : M => gaussianReal 0 1) =
      ∑' m, w θ m i * w θ' m j := by
  classical
  set μ := Measure.infinitePi fun _ : M => gaussianReal 0 1 with hμ
  let s : Finset Θ := {θ, θ'}
  have hθ : θ ∈ s := by simp [s]
  have hθ' : θ' ∈ s := by simp [s]
  let a1 : Θ → V4 := fun t => fun k => if t = θ then (if k = i then 1 else 0) else 0
  let a2 : Θ → V4 := fun t => fun k => if t = θ' then (if k = j then 1 else 0) else 0
  let a3 : Θ → V4 := fun t => fun k => a1 t k + a2 t k
  -- the three combinations
  have c1 : ∀ ω, ∑ t ∈ s, ∑ k, a3 t k * caSerX w ρ t ω k
      = caSerX w ρ θ ω i + caSerX w ρ θ' ω j := fun ω =>
    casm_sum_ind s θ θ' hθ hθ' i j (caSerX w ρ · ω)
  have c2 : ∀ m, ∑ t ∈ s, ∑ k, a3 t k * w t m k = w θ m i + w θ' m j := fun m =>
    casm_sum_ind s θ θ' hθ hθ' i j (w · m)
  have d1 : ∀ ω, ∑ t ∈ ({θ} : Finset Θ), ∑ k, (Pi.single i (1 : ℝ) : V4) k * caSerX w ρ t ω k
      = caSerX w ρ θ ω i := fun ω => by simp [Pi.single_apply]
  have d1' : ∀ m, ∑ t ∈ ({θ} : Finset Θ), ∑ k, (Pi.single i (1 : ℝ) : V4) k * w t m k
      = w θ m i := fun m => by simp [Pi.single_apply]
  have d2 : ∀ ω, ∑ t ∈ ({θ'} : Finset Θ), ∑ k, (Pi.single j (1 : ℝ) : V4) k * caSerX w ρ t ω k
      = caSerX w ρ θ' ω j := fun ω => by simp [Pi.single_apply]
  have d2' : ∀ m, ∑ t ∈ ({θ'} : Finset Θ), ∑ k, (Pi.single j (1 : ℝ) : V4) k * w t m k
      = w θ' m j := fun m => by simp [Pi.single_apply]
  obtain ⟨I1, V1⟩ := casm_second w ρ hρ0 hρ hw {θ} (fun _ => Pi.single i 1)
  obtain ⟨I2, V2⟩ := casm_second w ρ hρ0 hρ hw {θ'} (fun _ => Pi.single j 1)
  obtain ⟨I3, V3⟩ := casm_second w ρ hρ0 hρ hw s a3
  simp_rw [d1, d1'] at I1 V1
  simp_rw [d2, d2'] at I2 V2
  simp_rw [c1, c2] at I3 V3
  obtain ⟨C1, hC1⟩ := hw θ
  obtain ⟨C2, hC2⟩ := hw θ'
  have s11 : Summable fun m => (w θ m i) ^ 2 := by
    simpa [sq] using casm_summable_mul ρ hρ0 hρ _ _ C1 C1 (fun m => hC1 m i) (fun m => hC1 m i)
  have s22 : Summable fun m => (w θ' m j) ^ 2 := by
    simpa [sq] using casm_summable_mul ρ hρ0 hρ _ _ C2 C2 (fun m => hC2 m j) (fun m => hC2 m j)
  have s12 : Summable fun m => w θ m i * w θ' m j :=
    casm_summable_mul ρ hρ0 hρ _ _ C1 C2 (fun m => hC1 m i) (fun m => hC2 m j)
  have hpt : ∀ ω, caSerX w ρ θ ω i * caSerX w ρ θ' ω j =
      ((caSerX w ρ θ ω i + caSerX w ρ θ' ω j) ^ 2 - (caSerX w ρ θ ω i) ^ 2
        - (caSerX w ρ θ' ω j) ^ 2) / 2 := fun ω => by ring
  simp_rw [hpt]
  have I31 : Integrable (fun ω => (caSerX w ρ θ ω i + caSerX w ρ θ' ω j) ^ 2
      - (caSerX w ρ θ ω i) ^ 2) μ := I3.sub I1
  rw [integral_div, integral_sub I31 I2, integral_sub I3 I1, V1, V2, V3]
  have hexp : ∀ m, (w θ m i + w θ' m j) ^ 2 =
      (w θ m i) ^ 2 + (w θ' m j) ^ 2 + 2 * (w θ m i * w θ' m j) := fun m => by ring
  have htsum : ∑' m, (w θ m i + w θ' m j) ^ 2 =
      ∑' m, (w θ m i) ^ 2 + ∑' m, (w θ' m j) ^ 2 + 2 * ∑' m, w θ m i * w θ' m j := by
    simp_rw [hexp]
    have e1 := Summable.tsum_add (s11.add s22) (s12.mul_left 2)
    have e2 := Summable.tsum_add s11 s22
    rw [e1, e2, tsum_mul_left]
  rw [htsum]
  ring

end GwPaper.Cr
