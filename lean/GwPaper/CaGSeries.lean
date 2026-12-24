-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaGLim

/-!
# Ca: law of an absolutely summable series of iid standard normals

**Statement.** Under `μ = infinitePi N(0,1)` on `M → ℝ` (`M` countable) and `Σ |c m| < ∞`:
`Σ_m c m ω m ~ N(0, Σ_m c m²)`.

**Plan.**
1. `ca_series_summable_ae`: `∫⁻ Σ' m, ‖c m‖₊ ‖ω m‖₊ dμ = Σ' m, ‖c m‖₊ ∫⁻ ‖ω m‖₊ ≤ Σ' |c m| < ∞` (`lintegral_tsum`,
   the coordinate map is measure preserving onto `gaussianReal 0 1`: `measurePreserving_eval_infinitePi`;
   `∫|x| d N(0,1) ≤ 1` from `∫ x² = 1` and Cauchy-Schwarz or `integral_abs_le`); `ae_lt_top` gives a.s.
   absolute summability.
2. Finite sums: for a finset `F`, `ω ↦ Σ_{m∈F} c m ω m` has law `N(0, Σ_F c²)`: `infinitePi_map_restrict`
   (restriction to `F` is `Measure.pi`), then `map_pi_eq_stdGaussian` / `variance_dual_stdGaussian`, or
   induction on `F` with `gaussianReal_conv_gaussianReal` and `iIndepFun` of coordinates (`iIndepFun_infinitePi`).
3. Exhaust `M` by finsets `F n` (`Countable` ⇒ `Encodable`; `F n = (Finset.range n).image decode` or
   `Finset.exists_seq_tendsto_atTop`-type lemma); a.s. `Σ_{F n} → Σ'` (`HasSum.tendsto_sum_nat`-type
   via `Summable.hasSum` and `tendsto_finset ∘ F`), variances `Σ_{F n} c² → Σ' c²`; apply `ca_gauss_lim`.
About 150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cagser_lintegral_abs_lt_top : ∫⁻ x, (‖x‖₊ : ℝ≥0∞) ∂(gaussianReal 0 1) < ∞ := by
  have h : MemLp id 1 (gaussianReal 0 1) := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 1
    simpa using this
  have h1 := (memLp_one_iff_integrable.1 h)
  exact h1.hasFiniteIntegral

theorem ca_series_summable_ae {M : Type*} [Countable M] (c : M → ℝ) (hc : Summable fun m => |c m|) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : M => gaussianReal 0 1), Summable fun m => |c m| * |ω m| := by
  set μ : Measure (M → ℝ) := Measure.infinitePi fun _ : M => gaussianReal 0 1 with hμ
  have hmeas : ∀ m, AEMeasurable (fun ω : M → ℝ => (‖c m‖₊ * ‖ω m‖₊ : ℝ≥0∞)) μ := by
    intro m
    exact (by fun_prop : Measurable fun ω : M → ℝ => (‖c m‖₊ * ‖ω m‖₊ : ℝ≥0∞)).aemeasurable
  have hint : ∫⁻ ω, ∑' m, (‖c m‖₊ * ‖ω m‖₊ : ℝ≥0∞) ∂μ ≠ ∞ := by
    rw [lintegral_tsum hmeas]
    have hm : ∀ m, ∫⁻ ω, (‖c m‖₊ * ‖ω m‖₊ : ℝ≥0∞) ∂μ = ‖c m‖₊ * ∫⁻ x, (‖x‖₊ : ℝ≥0∞) ∂(gaussianReal 0 1) := by
      intro m
      rw [lintegral_const_mul _ (by fun_prop)]
      congr 1
      have := (measurePreserving_eval_infinitePi (fun _ : M => gaussianReal 0 1) m)
      exact this.lintegral_comp (f := fun x : ℝ => (‖x‖₊ : ℝ≥0∞)) (by fun_prop) |>.symm ▸ rfl
    simp_rw [hm]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ cagser_lintegral_abs_lt_top.ne
    have : Summable fun m => ‖c m‖₊ := by
      rw [← NNReal.summable_coe]; simpa using hc
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 this
  have hae := ae_lt_top' (by fun_prop : AEMeasurable (fun ω : M → ℝ => ∑' m, (‖c m‖₊ * ‖ω m‖₊ : ℝ≥0∞)) μ) hint
  filter_upwards [hae] with ω hω
  have : Summable fun m => (‖c m‖₊ * ‖ω m‖₊ : ℝ≥0) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa using hω.ne)
  have := NNReal.summable_coe.2 this
  simpa using this

private lemma cagser_fin_law {M : Type*} (c : M → ℝ) (F : Finset M) :
    (Measure.infinitePi fun _ : M => gaussianReal 0 1).map (fun ω => ∑ m ∈ F, c m * ω m) =
      gaussianReal 0 (∑ m ∈ F, (c m ^ 2).toNNReal) := by
  classical
  set μ : Measure (M → ℝ) := Measure.infinitePi fun _ : M => gaussianReal 0 1 with hμ
  have hind : iIndepFun (fun (m : M) (ω : M → ℝ) => c m * ω m) μ := by
    have := iIndepFun_infinitePi (P := fun _ : M => gaussianReal 0 1)
      (X := fun m (x : ℝ) => c m * x) (fun m => by fun_prop)
    exact this
  have hmeas : ∀ m, Measurable (fun ω : M → ℝ => c m * ω m) := fun m => by fun_prop
  have hlaw1 : ∀ m, μ.map (fun ω : M → ℝ => c m * ω m) =
      gaussianReal 0 (c m ^ 2).toNNReal := by
    intro m
    have h1 : (fun ω : M → ℝ => c m * ω m) = (fun x : ℝ => c m * x) ∘ (fun ω : M → ℝ => ω m) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval,
      gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    ext; simp [Real.coe_toNNReal _ (sq_nonneg _)]
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [gaussianReal_zero_var]
    rw [Measure.map_const]; simp
  | insert a s ha ih =>
    have hs : (fun ω : M → ℝ => ∑ m ∈ insert a s, c m * ω m) =
        (fun ω => ∑ m ∈ s, c m * ω m) + (fun ω => c a * ω a) := by
      ext ω; simp [Finset.sum_insert ha, add_comm]
    have hindep := hind.indepFun_finsetSum_of_notMem hmeas ha
    rw [hs, Finset.sum_insert ha, add_comm (c a ^ 2).toNNReal]
    have := gaussianReal_add_gaussianReal_of_indepFun (m₁ := 0) (m₂ := 0)
      (X := fun ω => ∑ m ∈ s, c m * ω m) (Y := fun ω => c a * ω a) (P := μ)
      (by simpa [Finset.sum_fn] using hindep)
      ⟨(Finset.measurable_sum _ fun m _ => hmeas m).aemeasurable, ih⟩
      ⟨(hmeas a).aemeasurable, hlaw1 a⟩
    simpa using this

theorem ca_series_law {M : Type*} [Countable M] (c : M → ℝ) (hc : Summable fun m => |c m|) :
    (Measure.infinitePi fun _ : M => gaussianReal 0 1).map (fun ω => ∑' m, c m * ω m) =
      gaussianReal 0 (∑' m, c m ^ 2).toNNReal := by
  classical
  set μ : Measure (M → ℝ) := Measure.infinitePi fun _ : M => gaussianReal 0 1 with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  obtain ⟨e, he⟩ := Countable.exists_injective_nat M
  let F : ℕ → Finset M := fun n => (Finset.range n).preimage e (he.injOn)
  have hF : Tendsto F atTop atTop := by
    refine Filter.tendsto_atTop.2 fun s => ?_
    have : ∀ᶠ n in atTop, ∀ m ∈ s, e m < n :=
      (Filter.eventually_all_finset s).2 fun m _ => Filter.eventually_gt_atTop _
    filter_upwards [this] with n hn m hm
    simpa [F] using hn m hm
  have hsq : Summable fun m => c m ^ 2 := by
    refine Summable.of_norm_bounded_eventually (g := fun m => |c m|) hc ?_
    have h1 := hc.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)
    filter_upwards [h1] with m hm
    have : |c m| ≤ 1 := by simpa using hm.le
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    nlinarith [abs_nonneg (c m), abs_mul_abs_self (c m)]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ m ∈ F n, c m * ω m) atTop
      (𝓝 (∑' m, c m * ω m)) := by
    filter_upwards [ca_series_summable_ae c hc] with ω hω
    have hs : Summable fun m => c m * ω m :=
      Summable.of_norm (by simpa [abs_mul] using hω)
    exact hs.hasSum.comp hF
  have hmeasY : ∀ n, AEMeasurable (fun ω : M → ℝ => ∑ m ∈ F n, c m * ω m) μ := fun n =>
    (Finset.measurable_sum _ fun m _ => (by fun_prop : Measurable fun ω : M → ℝ => c m * ω m)).aemeasurable
  have hmeasZ : AEMeasurable (fun ω : M → ℝ => ∑' m, c m * ω m) μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop hmeasY hlim
  have h2 : Tendsto (fun n => ∑ m ∈ F n, c m ^ 2) atTop (𝓝 (∑' m, c m ^ 2)) :=
    hsq.hasSum.comp hF
  have hv : Tendsto (fun n => ((∑ m ∈ F n, (c m ^ 2).toNNReal : ℝ≥0) : ℝ)) atTop
      (𝓝 (((∑' m, c m ^ 2).toNNReal : ℝ≥0) : ℝ)) := by
    rw [Real.coe_toNNReal _ (tsum_nonneg fun m => sq_nonneg _)]
    refine h2.congr fun n => ?_
    push_cast
    exact Finset.sum_congr rfl fun m _ => (Real.coe_toNNReal _ (sq_nonneg _)).symm
  have hlaw : ∀ n, μ.map (fun ω : M → ℝ => ∑ m ∈ F n, c m * ω m) =
      gaussianReal ((fun _ : ℕ => (0 : ℝ)) n) (∑ m ∈ F n, (c m ^ 2).toNNReal) :=
    fun n => cagser_fin_law c (F n)
  exact ca_gauss_lim (P := μ) (Y := fun n (ω : M → ℝ) => ∑ m ∈ F n, c m * ω m)
    (Z := fun ω : M → ℝ => ∑' m, c m * ω m) hmeasY hmeasZ hlim
    (m := fun _ => 0) (v := fun n => ∑ m ∈ F n, (c m ^ 2).toNNReal) (m0 := 0)
    (v0 := (∑' m, c m ^ 2).toNNReal) hlaw tendsto_const_nhds hv

end GwPaper.Cr
