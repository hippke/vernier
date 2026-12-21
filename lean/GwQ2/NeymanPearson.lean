-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Neyman–Pearson lemma: the Neyman–Pearson lemma in TauCeti's test framework, the minimal
size `alphaNP P₀ P₁ u` at power `u`, its monotonicity and convexity in `u` (the Jensen step of
the Neyman–Pearson lower bound), and data processing (coarsening the observation raises `alphaNP`).
-/
import Mathlib
import TauCeti.Statistics.Testing.Threshold
import TauCeti.Statistics.Experiments.Density

noncomputable section

namespace GwTradeoff

open MeasureTheory Set TauCeti

variable {X : Type*} [MeasurableSpace X]

/-! ### The minimal size `alphaNP` -/

/-- The sizes `∫ φ dP₀` of all randomized tests `φ` (measurable, values in `[0, 1]`) whose power
`∫ φ dP₁` is at least `u`. -/
def npSizes (P₀ P₁ : Measure X) (u : ℝ) : Set ℝ :=
  {s | ∃ φ : X → ℝ, IsStatisticalTest φ ∧ u ≤ ∫ x, φ x ∂P₁ ∧ ∫ x, φ x ∂P₀ = s}

/-- `alphaNP P₀ P₁ u`: the infimum of the sizes under `P₀` of all tests with power at least `u`
under `P₁` (`alpha_NP(R, u)`). For `u ≤ 1` and probability laws the set is nonempty; for
`u > 1` it is empty and the value is the junk value `0`. -/
def alphaNP (P₀ P₁ : Measure X) (u : ℝ) : ℝ := sInf (npSizes P₀ P₁ u)

variable {P₀ P₁ : Measure X} {u v : ℝ}

theorem npSizes_bddBelow (P₀ P₁ : Measure X) (u : ℝ) : BddBelow (npSizes P₀ P₁ u) :=
  ⟨0, by rintro s ⟨φ, hφ, -, rfl⟩; exact integral_nonneg hφ.nonneg⟩

theorem npSizes_nonempty (P₀ P₁ : Measure X) [IsProbabilityMeasure P₁] (hu : u ≤ 1) :
    (npSizes P₀ P₁ u).Nonempty :=
  ⟨∫ _x, (1 : ℝ) ∂P₀, fun _ ↦ 1, IsStatisticalTest.const ⟨zero_le_one, le_rfl⟩,
    by simpa using hu, rfl⟩

/-- **C1, lower bound form.** Every test with power at least `u` has size at least
`alphaNP P₀ P₁ u`. -/
theorem alphaNP_le_integral {φ : X → ℝ} (hφ : IsStatisticalTest φ) (hu : u ≤ ∫ x, φ x ∂P₁) :
    alphaNP P₀ P₁ u ≤ ∫ x, φ x ∂P₀ :=
  csInf_le (npSizes_bddBelow P₀ P₁ u) ⟨φ, hφ, hu, rfl⟩

theorem alphaNP_nonneg : 0 ≤ alphaNP P₀ P₁ u := by
  by_cases h : (npSizes P₀ P₁ u).Nonempty
  · exact le_csInf h (by rintro s ⟨φ, hφ, -, rfl⟩; exact integral_nonneg hφ.nonneg)
  · rw [alphaNP, not_nonempty_iff_eq_empty.1 h, Real.sInf_empty]

/-! ### The Neyman–Pearson lemma -/

/-- **Neyman–Pearson fundamental inequality.** Let `p₀, p₁` be densities of finite measures
`P₀, P₁` with respect to a common `μ`. If the test `φ` rejects (`φ = 1`) `μ`-a.e. where
`p₁ > c p₀` and accepts (`φ = 0`) `μ`-a.e. where `p₁ < c p₀`, then for every test `ψ`
`E₁ψ - c E₀ψ ≤ E₁φ - c E₀φ`. -/
theorem np_fundamental {μ : Measure X} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {p₀ p₁ : X → ℝ} (h₀ : HasDensity P₀ μ p₀) (h₁ : HasDensity P₁ μ p₁)
    {φ ψ : X → ℝ} (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ) {c : ℝ}
    (hup : ∀ᵐ x ∂μ, c * p₀ x < p₁ x → φ x = 1)
    (hdown : ∀ᵐ x ∂μ, p₁ x < c * p₀ x → φ x = 0) :
    ∫ x, ψ x ∂P₁ - c * ∫ x, ψ x ∂P₀ ≤ ∫ x, φ x ∂P₁ - c * ∫ x, φ x ∂P₀ := by
  rw [h₀.integral_eq, h₀.integral_eq, h₁.integral_eq, h₁.integral_eq]
  simp only [smul_eq_mul]
  have i₀ := h₀.integrable
  have i₁ := h₁.integrable
  have iφ₀ : Integrable (fun x ↦ p₀ x * φ x) μ :=
    (hφ.integrable_mul i₀).congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have iφ₁ : Integrable (fun x ↦ p₁ x * φ x) μ :=
    (hφ.integrable_mul i₁).congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have iψ₀ : Integrable (fun x ↦ p₀ x * ψ x) μ :=
    (hψ.integrable_mul i₀).congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have iψ₁ : Integrable (fun x ↦ p₁ x * ψ x) μ :=
    (hψ.integrable_mul i₁).congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have key : 0 ≤ ∫ x, (φ x - ψ x) * (p₁ x - c * p₀ x) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hup, hdown] with x hu hd
    rcases lt_trichotomy (c * p₀ x) (p₁ x) with h | h | h
    · rw [hu h]
      exact mul_nonneg (by linarith [hψ.le_one x]) (by linarith)
    · rw [← h]
      simp
    · rw [hd h]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hψ.nonneg x]) (by linarith)
  have expand : ∫ x, (φ x - ψ x) * (p₁ x - c * p₀ x) ∂μ =
      ∫ x, ((p₁ x * φ x - c * (p₀ x * φ x)) - (p₁ x * ψ x - c * (p₀ x * ψ x))) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hA : Integrable (fun x ↦ p₁ x * φ x - c * (p₀ x * φ x)) μ := iφ₁.sub (iφ₀.const_mul c)
  have hB : Integrable (fun x ↦ p₁ x * ψ x - c * (p₀ x * ψ x)) μ := iψ₁.sub (iψ₀.const_mul c)
  have hC : Integrable (fun x ↦ c * (p₀ x * φ x)) μ := iφ₀.const_mul c
  have hD : Integrable (fun x ↦ c * (p₀ x * ψ x)) μ := iψ₀.const_mul c
  rw [expand, integral_sub hA hB, integral_sub iφ₁ hC, integral_sub iψ₁ hD,
    integral_const_mul, integral_const_mul] at key
  linarith

/-- **Neyman–Pearson, size form.** A likelihood-ratio test `φ` (as in `np_fundamental`) with a
threshold `c > 0` has the smallest size among all tests with at least its power. -/
theorem np_size_le {μ : Measure X} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {p₀ p₁ : X → ℝ} (h₀ : HasDensity P₀ μ p₀) (h₁ : HasDensity P₁ μ p₁)
    {φ ψ : X → ℝ} (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ) {c : ℝ} (hc : 0 < c)
    (hup : ∀ᵐ x ∂μ, c * p₀ x < p₁ x → φ x = 1)
    (hdown : ∀ᵐ x ∂μ, p₁ x < c * p₀ x → φ x = 0)
    (hpow : ∫ x, φ x ∂P₁ ≤ ∫ x, ψ x ∂P₁) :
    ∫ x, φ x ∂P₀ ≤ ∫ x, ψ x ∂P₀ := by
  have h := np_fundamental h₀ h₁ hφ hψ hup hdown
  have h2 : c * ∫ x, φ x ∂P₀ ≤ c * ∫ x, ψ x ∂P₀ := by linarith
  exact le_of_mul_le_mul_left h2 hc

/-- The likelihood-ratio statistic `p₁ / (p₀ + p₁)`, a non-decreasing function of `p₁ / p₀`
with values in `[0, 1]`, defined everywhere (also where `p₀ = 0`). -/
def lrStat (p₀ p₁ : X → ℝ) (x : X) : ℝ := p₁ x / (p₀ x + p₁ x)

/-- **C1: the Neyman–Pearson lemma.** For probability measures `P₀, P₁` with densities
`p₀, p₁` with respect to a common `μ`, and a power level `u ∈ (0, 1)`, there is a randomized
threshold test `φ*` in the likelihood-ratio statistic `p₁ / (p₀ + p₁)` (reject above `t`,
reject with probability `γ` at `t`) with power exactly `u`, whose size is at most the size of
every test with power at least `u`. Hence `alphaNP P₀ P₁ u` is attained and equals the size
of `φ*`. -/
theorem neymanPearson {μ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {p₀ p₁ : X → ℝ} (h₀ : HasDensity P₀ μ p₀) (h₁ : HasDensity P₁ μ p₁) (hu : u ∈ Ioo 0 1) :
    ∃ t : ℝ, ∃ γ ∈ Icc (0 : ℝ) 1,
      IsStatisticalTest (thresholdTest (lrStat p₀ p₁) t γ) ∧
      ∫ x, thresholdTest (lrStat p₀ p₁) t γ x ∂P₁ = u ∧
      (∀ ψ : X → ℝ, IsStatisticalTest ψ → u ≤ ∫ x, ψ x ∂P₁ →
        ∫ x, thresholdTest (lrStat p₀ p₁) t γ x ∂P₀ ≤ ∫ x, ψ x ∂P₀) ∧
      alphaNP P₀ P₁ u = ∫ x, thresholdTest (lrStat p₀ p₁) t γ x ∂P₀ := by
  have hT : Measurable (lrStat p₀ p₁) := h₁.measurable.div (h₀.measurable.add h₁.measurable)
  obtain ⟨γ, hγ, hpow⟩ := exists_integral_thresholdTest_quantile_eq (P := P₁) hT.aemeasurable hu
  set t := (P₁.map (lrStat p₀ p₁)).quantile (1 - u) with ht_def
  set φ := thresholdTest (lrStat p₀ p₁) t γ with hφ_def
  have hφ : IsStatisticalTest φ := isStatisticalTest_thresholdTest hT t hγ
  have hmin : ∀ ψ : X → ℝ, IsStatisticalTest ψ → u ≤ ∫ x, ψ x ∂P₁ →
      ∫ x, φ x ∂P₀ ≤ ∫ x, ψ x ∂P₀ := by
    intro ψ hψ hψu
    -- the threshold is positive, otherwise the test would have power one
    have ht0 : 0 < t := by
      by_contra ht
      push Not at ht
      have hae : ∀ᵐ x ∂P₁, φ x = 1 := by
        filter_upwards [h₁.ae_pos, h₁.absolutelyContinuous.ae_le h₀.ae_nonneg] with x hp1 hp0
        have hp0' : 0 ≤ p₀ x := by simpa using hp0
        apply thresholdTest_of_lt
        have : 0 < lrStat p₀ p₁ x := div_pos hp1 (by linarith)
        linarith
      have h1 : ∫ x, φ x ∂P₁ = 1 := by
        rw [integral_congr_ae hae]
        simp
      linarith [hu.2]
    by_cases ht1 : t < 1
    · have h1t : 0 < 1 - t := by linarith
      have hc : 0 < t / (1 - t) := div_pos ht0 h1t
      refine np_size_le h₀ h₁ hφ hψ hc ?_ ?_ (by rw [hpow]; exact hψu)
      · filter_upwards [h₀.ae_nonneg, h₁.ae_nonneg] with x hp0 hp1 hlt
        have hp0' : 0 ≤ p₀ x := by simpa using hp0
        have hp1' : 0 ≤ p₁ x := by simpa using hp1
        rw [div_mul_eq_mul_div, div_lt_iff₀ h1t] at hlt
        have hp1pos : 0 < p₁ x := by nlinarith
        apply thresholdTest_of_lt
        rw [lrStat, lt_div_iff₀ (by linarith)]
        nlinarith
      · filter_upwards [h₀.ae_nonneg, h₁.ae_nonneg] with x hp0 hp1 hlt
        have hp0' : 0 ≤ p₀ x := by simpa using hp0
        have hp1' : 0 ≤ p₁ x := by simpa using hp1
        rw [div_mul_eq_mul_div, lt_div_iff₀ h1t] at hlt
        have hp0pos : 0 < p₀ x := by nlinarith
        apply thresholdTest_of_gt
        rw [lrStat, div_lt_iff₀ (by linarith)]
        nlinarith
    · -- `t ≥ 1`: the test rejects only where `p₀ = 0`, so its size is `0`
      push Not at ht1
      have hzero : ∫ x, φ x ∂P₀ = 0 := by
        rw [h₀.integral_eq]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [h₀.ae_nonneg, h₁.ae_nonneg] with x hp0 hp1
        have hp0' : 0 ≤ p₀ x := by simpa using hp0
        have hp1' : 0 ≤ p₁ x := by simpa using hp1
        simp only [smul_eq_mul, Pi.zero_apply]
        rcases hp0'.eq_or_lt with h | h
        · rw [← h]
          simp
        · have hlt : lrStat p₀ p₁ x < t := by
            rw [lrStat, div_lt_iff₀ (by linarith)]
            nlinarith
          rw [hφ_def, thresholdTest_of_gt hlt]
          simp
      rw [hzero]
      exact integral_nonneg hψ.nonneg
  refine ⟨t, γ, hγ, hφ, hpow, hmin, ?_⟩
  exact le_antisymm (alphaNP_le_integral hφ hpow.ge)
    (le_csInf (npSizes_nonempty P₀ P₁ hu.2.le) (by
      rintro s ⟨ψ, hψ, hψu, rfl⟩
      exact hmin ψ hψ hψu))

/-- **C1, classical level form, in TauCeti's UMP predicate.** For probability measures with
densities `p₀, p₁` with respect to `μ` and a level `α ∈ (0, 1)`, a randomized threshold test in
the likelihood-ratio statistic has size exactly `α` and is uniformly most powerful of level `α`
for `H₀ = {false}` against `H₁ = {true}` in the family `b ↦ cond b P₁ P₀`
(i.e. every test of size `≤ α` has power `≤` its power under `P₁`). -/
theorem neymanPearson_ump {μ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {p₀ p₁ : X → ℝ} (h₀ : HasDensity P₀ μ p₀) (h₁ : HasDensity P₁ μ p₁) {α : ℝ}
    (hα : α ∈ Ioo 0 1) :
    ∃ t : ℝ, ∃ γ ∈ Icc (0 : ℝ) 1,
      ∫ x, thresholdTest (lrStat p₀ p₁) t γ x ∂P₀ = α ∧
      IsUniformlyMostPowerfulTest (fun b : Bool ↦ cond b P₁ P₀) {false} {true} α
        (thresholdTest (lrStat p₀ p₁) t γ) := by
  have hT : Measurable (lrStat p₀ p₁) := h₁.measurable.div (h₀.measurable.add h₁.measurable)
  obtain ⟨γ, hγ, hsize⟩ := exists_integral_thresholdTest_quantile_eq (P := P₀) hT.aemeasurable hα
  set t := (P₀.map (lrStat p₀ p₁)).quantile (1 - α) with ht_def
  set φ := thresholdTest (lrStat p₀ p₁) t γ with hφ_def
  have hφ : IsStatisticalTest φ := isStatisticalTest_thresholdTest hT t hγ
  have ht0 : 0 ≤ t := by
    by_contra ht
    push Not at ht
    have hae : ∀ᵐ x ∂P₀, φ x = 1 := by
      filter_upwards [h₀.ae_pos, h₀.absolutelyContinuous.ae_le h₁.ae_nonneg] with x hp0 hp1
      have hp1' : 0 ≤ p₁ x := by simpa using hp1
      apply thresholdTest_of_lt
      have : 0 ≤ lrStat p₀ p₁ x := div_nonneg hp1' (by linarith)
      linarith
    have h1 : ∫ x, φ x ∂P₀ = 1 := by
      rw [integral_congr_ae hae]
      simp
    linarith [hα.2]
  have ht1 : t < 1 := by
    by_contra ht
    push Not at ht
    have hae : ∀ᵐ x ∂P₀, φ x = 0 := by
      filter_upwards [h₀.ae_pos, h₀.absolutelyContinuous.ae_le h₁.ae_nonneg] with x hp0 hp1
      have hp1' : 0 ≤ p₁ x := by simpa using hp1
      apply thresholdTest_of_gt
      rw [lrStat, div_lt_iff₀ (by linarith)]
      nlinarith
    have h0 : ∫ x, φ x ∂P₀ = 0 := by
      rw [integral_congr_ae hae]
      simp
    linarith [hα.1]
  have h1t : 0 < 1 - t := by linarith
  have hc : 0 ≤ t / (1 - t) := div_nonneg ht0 h1t.le
  have hup : ∀ᵐ x ∂μ, t / (1 - t) * p₀ x < p₁ x → φ x = 1 := by
    filter_upwards [h₀.ae_nonneg, h₁.ae_nonneg] with x hp0 hp1 hlt
    have hp0' : 0 ≤ p₀ x := by simpa using hp0
    have hp1' : 0 ≤ p₁ x := by simpa using hp1
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1t] at hlt
    have hp1pos : 0 < p₁ x := by nlinarith
    apply thresholdTest_of_lt
    rw [lrStat, lt_div_iff₀ (by linarith)]
    nlinarith
  have hdown : ∀ᵐ x ∂μ, p₁ x < t / (1 - t) * p₀ x → φ x = 0 := by
    filter_upwards [h₀.ae_nonneg, h₁.ae_nonneg] with x hp0 hp1 hlt
    have hp0' : 0 ≤ p₀ x := by simpa using hp0
    have hp1' : 0 ≤ p₁ x := by simpa using hp1
    rw [div_mul_eq_mul_div, lt_div_iff₀ h1t] at hlt
    have hp0pos : 0 < p₀ x := by nlinarith
    apply thresholdTest_of_gt
    rw [lrStat, div_lt_iff₀ (by linarith)]
    nlinarith
  refine ⟨t, γ, hγ, hsize, ?_⟩
  refine IsUniformlyMostPowerfulTest.mk (HasTestLevel.mk hφ ?_) ?_
  · intro b hb
    rw [mem_singleton_iff.1 hb, testPower_def]
    exact hsize.le
  · intro ψ hψ b hb
    rw [mem_singleton_iff.1 hb, testPower_def, testPower_def]
    have hψ0 : ∫ x, ψ x ∂P₀ ≤ α := by
      have := hψ.testPower_le (Set.mem_singleton false)
      rwa [testPower_def] at this
    have key := np_fundamental h₀ h₁ hφ hψ.isStatisticalTest hup hdown
    rw [hsize] at key
    have := mul_le_mul_of_nonneg_left hψ0 hc
    show ∫ x, ψ x ∂P₁ ≤ ∫ x, φ x ∂P₁
    linarith

/-- Any two probability measures have real densities with respect to `P₀ + P₁`. -/
theorem exists_hasDensity_pair (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] :
    HasDensity P₀ (P₀ + P₁) (fun x ↦ (P₀.rnDeriv (P₀ + P₁) x).toReal) ∧
      HasDensity P₁ (P₀ + P₁) (fun x ↦ (P₁.rnDeriv (P₀ + P₁) x).toReal) :=
  ⟨hasDensity_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)),
    hasDensity_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))⟩

/-- **C1 for arbitrary probability measures** (no domination hypothesis): with the densities
with respect to `P₀ + P₁`, the minimal size `alphaNP P₀ P₁ u`, `u ∈ (0, 1)`, is attained by a
randomized likelihood-ratio threshold test of power exactly `u`. -/
theorem neymanPearson_of_isProbabilityMeasure (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hu : u ∈ Ioo 0 1) :
    let p₀ := fun x ↦ (P₀.rnDeriv (P₀ + P₁) x).toReal
    let p₁ := fun x ↦ (P₁.rnDeriv (P₀ + P₁) x).toReal
    ∃ t : ℝ, ∃ γ ∈ Icc (0 : ℝ) 1,
      IsStatisticalTest (thresholdTest (lrStat p₀ p₁) t γ) ∧
      ∫ x, thresholdTest (lrStat p₀ p₁) t γ x ∂P₁ = u ∧
      (∀ ψ : X → ℝ, IsStatisticalTest ψ → u ≤ ∫ x, ψ x ∂P₁ →
        ∫ x, thresholdTest (lrStat p₀ p₁) t γ x ∂P₀ ≤ ∫ x, ψ x ∂P₀) ∧
      alphaNP P₀ P₁ u = ∫ x, thresholdTest (lrStat p₀ p₁) t γ x ∂P₀ :=
  neymanPearson (exists_hasDensity_pair P₀ P₁).1 (exists_hasDensity_pair P₀ P₁).2 hu

/-! ### C2: monotonicity, convexity, data processing -/

/-- **C2 (monotonicity).** Relaxing the power requirement can only lower the minimal size:
`u ≤ v ≤ 1 → alphaNP u ≤ alphaNP v`. -/
theorem alphaNP_mono [IsProbabilityMeasure P₁] (huv : u ≤ v) (hv : v ≤ 1) :
    alphaNP P₀ P₁ u ≤ alphaNP P₀ P₁ v :=
  csInf_le_csInf (npSizes_bddBelow _ _ _) (npSizes_nonempty P₀ P₁ hv) (by
    rintro s ⟨φ, hφ, h, rfl⟩
    exact ⟨φ, hφ, huv.trans h, rfl⟩)

/-- The constant test `u` shows `alphaNP u ≤ u`. -/
theorem alphaNP_le_self [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hu : u ∈ Icc 0 1) :
    alphaNP P₀ P₁ u ≤ u := by
  have h := alphaNP_le_integral (P₀ := P₀) (P₁ := P₁) (u := u) (IsStatisticalTest.const (X := X) hu)
    (by simp)
  simpa using h

/-- **Sanity check (non-vacuity of `alphaNP`).** Against an identical alternative no test beats
the trivial one: `alphaNP P P u = u` for `u ∈ [0, 1]`. -/
theorem alphaNP_self [IsProbabilityMeasure P₀] (hu : u ∈ Icc (0 : ℝ) 1) :
    alphaNP P₀ P₀ u = u :=
  le_antisymm (alphaNP_le_self hu)
    (le_csInf (npSizes_nonempty P₀ P₀ hu.2) (by
      rintro s ⟨φ, -, hφu, rfl⟩
      exact hφu))

/-- **Convexity of `alphaNP` in the power** on `[0, 1]` (mixing two tests). This is the property
used in the Jensen step of the Neyman–Pearson lower bound. -/
theorem alphaNP_convexOn [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    ConvexOn ℝ (Icc 0 1) (alphaNP P₀ P₁) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro u hu v hv a b ha hb hab
  simp only [smul_eq_mul]
  have hint : ∀ (P : Measure X) [IsProbabilityMeasure P] (φ ψ : X → ℝ),
      IsStatisticalTest φ → IsStatisticalTest ψ →
      ∫ x, (a * φ x + b * ψ x) ∂P = a * ∫ x, φ x ∂P + b * ∫ x, ψ x ∂P := by
    intro P _ φ ψ hφ hψ
    rw [integral_add ((hφ.integrable P).const_mul a) ((hψ.integrable P).const_mul b),
      integral_const_mul, integral_const_mul]
  have key : ∀ s ∈ npSizes P₀ P₁ u, ∀ r ∈ npSizes P₀ P₁ v,
      alphaNP P₀ P₁ (a * u + b * v) ≤ a * s + b * r := by
    rintro _ ⟨φ, hφ, hφu, rfl⟩ _ ⟨ψ, hψ, hψv, rfl⟩
    have hmix : IsStatisticalTest (fun x ↦ a * φ x + b * ψ x) :=
      .mk ((hφ.measurable.const_mul a).add (hψ.measurable.const_mul b)) fun x ↦
        ⟨by nlinarith [hφ.nonneg x, hψ.nonneg x], by nlinarith [hφ.le_one x, hψ.le_one x]⟩
    have h := alphaNP_le_integral (P₀ := P₀) (P₁ := P₁) hmix (u := a * u + b * v) (by
      rw [hint P₁ φ ψ hφ hψ]
      nlinarith [mul_le_mul_of_nonneg_left hφu ha, mul_le_mul_of_nonneg_left hψv hb])
    rwa [hint P₀ φ ψ hφ hψ] at h
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt (npSizes_nonempty P₀ P₁ hu.2)
    (lt_add_of_pos_right (alphaNP P₀ P₁ u) hε)
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt (npSizes_nonempty P₀ P₁ hv.2)
    (lt_add_of_pos_right (alphaNP P₀ P₁ v) hε)
  have h1 := mul_le_mul_of_nonneg_left hslt.le ha
  have h2 := mul_le_mul_of_nonneg_left hrlt.le hb
  have h3 : a * (alphaNP P₀ P₁ u + ε) + b * (alphaNP P₀ P₁ v + ε) =
      a * alphaNP P₀ P₁ u + b * alphaNP P₀ P₁ v + ε := by
    linear_combination ε * hab
  have := key s hs r hr
  linarith

/-- **Finite Jensen inequality for `alphaNP`.** -/
theorem alphaNP_sum_le [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {ι : Type*}
    (s : Finset ι) (w u : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hu : ∀ i ∈ s, u i ∈ Icc (0 : ℝ) 1) :
    alphaNP P₀ P₁ (∑ i ∈ s, w i * u i) ≤ ∑ i ∈ s, w i * alphaNP P₀ P₁ (u i) := by
  simpa [smul_eq_mul] using (alphaNP_convexOn (P₀ := P₀) (P₁ := P₁)).map_sum_le hw hw1 hu

/-- **Averaging over planted parameter (averaging over the planted parameter).** Let `P θ`, `θ ∈ s`, be
alternatives that all have the same minimal-size function `A = alphaNP P₀ (P θ)` against the
null `P₀` (the symmetry assumption of the paper), `w` probability weights on `s`, and `φ θ`
arbitrary tests (one per `θ`). If the weighted average power is at least `Δ`, the weighted
average size is at least `A Δ`. -/
theorem avg_size_ge_alphaNP {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (P : ι → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure P₀] (A : ℝ → ℝ)
    (hA : ∀ i ∈ s, alphaNP P₀ (P i) = A) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (φ : ι → X → ℝ) (hφ : ∀ i ∈ s, IsStatisticalTest (φ i)) {Δ : ℝ}
    (hΔ : Δ ≤ ∑ i ∈ s, w i * ∫ x, φ i x ∂P i) :
    A Δ ≤ ∑ i ∈ s, w i * ∫ x, φ i x ∂P₀ := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hA0 := hA i₀ hi₀
  have hmem : ∀ i ∈ s, (∫ x, φ i x ∂P i) ∈ Icc (0 : ℝ) 1 :=
    fun i hi ↦ (hφ i hi).integral_mem_Icc (P i)
  calc A Δ = alphaNP P₀ (P i₀) Δ := by rw [hA0]
    _ ≤ alphaNP P₀ (P i₀) (∑ i ∈ s, w i * ∫ x, φ i x ∂P i) := by
        refine alphaNP_mono hΔ ?_
        have : ∑ i ∈ s, w i * ∫ x, φ i x ∂P i ≤ ∑ i ∈ s, w i * 1 :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hmem i hi).2 (hw i hi)
        simpa [← Finset.sum_mul, hw1] using this
    _ ≤ ∑ i ∈ s, w i * alphaNP P₀ (P i₀) (∫ x, φ i x ∂P i) :=
        alphaNP_sum_le s w (fun i ↦ ∫ x, φ i x ∂P i) hw hw1 hmem
    _ ≤ ∑ i ∈ s, w i * ∫ x, φ i x ∂P₀ := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i hi)
        rw [hA0.trans (hA i hi).symm]
        exact alphaNP_le_integral (hφ i hi) le_rfl

/-- **C2 (data processing, deterministic coarsening).** Observing only `f x` instead of `x` can
only raise the minimal size: `alphaNP P₀ P₁ u ≤ alphaNP (P₀.map f) (P₁.map f) u` for `u ≤ 1`. -/
theorem alphaNP_le_alphaNP_map [IsProbabilityMeasure P₁] {Y : Type*} [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (hu : u ≤ 1) :
    alphaNP P₀ P₁ u ≤ alphaNP (P₀.map f) (P₁.map f) u := by
  refine csInf_le_csInf (npSizes_bddBelow _ _ _) (npSizes_nonempty _ _ hu) ?_
  rintro s ⟨ψ, hψ, hψu, rfl⟩
  refine ⟨ψ ∘ f, .mk (hψ.measurable.comp hf) fun x ↦ hψ.mem_Icc (f x), ?_, ?_⟩
  · rwa [integral_map hf.aemeasurable hψ.measurable.aestronglyMeasurable] at hψu
  · rw [integral_map hf.aemeasurable hψ.measurable.aestronglyMeasurable]
    rfl

open scoped ProbabilityTheory in
/-- **C2 (data processing, randomized coarsening).** Passing the observation through a Markov
kernel `κ` (a randomized coarsening, e.g. replacing unread nodes by independent draws) can only
raise the minimal size: `alphaNP P₀ P₁ u ≤ alphaNP (κ ∘ₘ P₀) (κ ∘ₘ P₁) u` for `u ≤ 1`. -/
theorem alphaNP_le_alphaNP_comp [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Y : Type*} [MeasurableSpace Y] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] (hu : u ≤ 1) :
    alphaNP P₀ P₁ u ≤ alphaNP (κ ∘ₘ P₀) (κ ∘ₘ P₁) u := by
  have hcomp : ∀ (P : Measure X) [IsProbabilityMeasure P] (ψ : Y → ℝ), IsStatisticalTest ψ →
      ∫ y, ψ y ∂(κ ∘ₘ P) = ∫ x, ∫ y, ψ y ∂κ x ∂P := by
    intro P _ ψ hψ
    rw [Measure.comp_eq_comp_const_apply,
      ProbabilityTheory.Kernel.integral_comp (hψ.integrable _)]
    simp
  refine csInf_le_csInf (npSizes_bddBelow _ _ _) (npSizes_nonempty _ _ hu) ?_
  rintro s ⟨ψ, hψ, hψu, rfl⟩
  refine ⟨fun x ↦ ∫ y, ψ y ∂κ x,
    .mk (hψ.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable
      fun x ↦ hψ.integral_mem_Icc (κ x), ?_, ?_⟩
  · rwa [hcomp P₁ ψ hψ] at hψu
  · rw [hcomp P₀ ψ hψ]

/-- **C1, monotone likelihood ratio.** If `p₁ = g(T) p₀` `μ`-a.e. for a measurable real statistic
`T` and a monotone `g` (e.g. `T = 2F` and `g(y) = exp(-λ/2) ₀F₁(2; λ y / 4)` for noncentral
`χ²₄` against central `χ²₄`), then for `u ∈ (0, 1)` the randomized threshold test in `T` at the
`(1 - u)`-quantile of `T` under `P₁` has power exactly `u` and attains `alphaNP P₀ P₁ u`. -/
theorem neymanPearson_monotoneLR {μ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {p₀ p₁ : X → ℝ} (h₀ : HasDensity P₀ μ p₀) (h₁ : HasDensity P₁ μ p₁)
    {T : X → ℝ} (hT : Measurable T) {g : ℝ → ℝ} (hg : Monotone g)
    (hratio : ∀ᵐ x ∂μ, p₁ x = g (T x) * p₀ x) (hu : u ∈ Ioo 0 1) :
    ∃ γ ∈ Icc (0 : ℝ) 1,
      ∫ x, thresholdTest T ((P₁.map T).quantile (1 - u)) γ x ∂P₁ = u ∧
      (∀ ψ : X → ℝ, IsStatisticalTest ψ → u ≤ ∫ x, ψ x ∂P₁ →
        ∫ x, thresholdTest T ((P₁.map T).quantile (1 - u)) γ x ∂P₀ ≤ ∫ x, ψ x ∂P₀) ∧
      alphaNP P₀ P₁ u = ∫ x, thresholdTest T ((P₁.map T).quantile (1 - u)) γ x ∂P₀ := by
  obtain ⟨γ, hγ, hpow⟩ := exists_integral_thresholdTest_quantile_eq (P := P₁) hT.aemeasurable hu
  set t := (P₁.map T).quantile (1 - u) with ht_def
  set φ := thresholdTest T t γ with hφ_def
  have hφ : IsStatisticalTest φ := isStatisticalTest_thresholdTest hT t hγ
  have hmin : ∀ ψ : X → ℝ, IsStatisticalTest ψ → u ≤ ∫ x, ψ x ∂P₁ →
      ∫ x, φ x ∂P₀ ≤ ∫ x, ψ x ∂P₀ := by
    intro ψ hψ hψu
    -- the likelihood ratio at the threshold is positive, otherwise the power would be one
    have hgt : 0 < g t := by
      by_contra hneg
      push Not at hneg
      have hμ : ∀ᵐ x ∂μ, 0 < p₁ x → φ x = 1 := by
        filter_upwards [hratio, h₀.ae_nonneg] with x hr hp0 hp1
        have hp0' : 0 ≤ p₀ x := by simpa using hp0
        apply thresholdTest_of_lt
        by_contra hle
        push Not at hle
        have hgx : g (T x) ≤ 0 := (hg hle).trans hneg
        have : p₁ x ≤ 0 := by
          rw [hr]
          nlinarith
        linarith
      have hae : ∀ᵐ x ∂P₁, φ x = 1 := by
        filter_upwards [h₁.absolutelyContinuous.ae_le hμ, h₁.ae_pos] with x h1 h2 using h1 h2
      have h1 : ∫ x, φ x ∂P₁ = 1 := by
        rw [integral_congr_ae hae]
        simp
      linarith [hu.2]
    refine np_size_le h₀ h₁ hφ hψ hgt ?_ ?_ (by rw [hpow]; exact hψu)
    · filter_upwards [hratio, h₀.ae_nonneg] with x hr hp0 hlt
      have hp0' : 0 ≤ p₀ x := by simpa using hp0
      apply thresholdTest_of_lt
      by_contra hle
      push Not at hle
      have := mul_le_mul_of_nonneg_right (hg hle) hp0'
      rw [hr] at hlt
      linarith
    · filter_upwards [hratio, h₀.ae_nonneg] with x hr hp0 hlt
      have hp0' : 0 ≤ p₀ x := by simpa using hp0
      apply thresholdTest_of_gt
      by_contra hle
      push Not at hle
      have := mul_le_mul_of_nonneg_right (hg hle) hp0'
      rw [hr] at hlt
      linarith
  refine ⟨γ, hγ, hpow, hmin, ?_⟩
  exact le_antisymm (alphaNP_le_integral hφ hpow.ge)
    (le_csInf (npSizes_nonempty P₀ P₁ hu.2.le) (by
      rintro s ⟨ψ, hψ, hψu, rfl⟩
      exact hmin ψ hψ hψu))

/-- **Closed form of `alphaNP` under a monotone likelihood ratio with a continuous null law of
the statistic.** If moreover the law of `T` under `P₀` has no atoms, then
`alphaNP P₀ P₁ u = P₀(T > Q_{1-u})` with `Q_{1-u}` the `(1 - u)`-quantile of `T` under `P₁`
(`alpha_NP` abstract form). -/
theorem alphaNP_eq_tail_of_monotoneLR {μ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {p₀ p₁ : X → ℝ} (h₀ : HasDensity P₀ μ p₀) (h₁ : HasDensity P₁ μ p₁)
    {T : X → ℝ} (hT : Measurable T) {g : ℝ → ℝ} (hg : Monotone g)
    (hratio : ∀ᵐ x ∂μ, p₁ x = g (T x) * p₀ x) [NullSingletonClass (P₀.map T)] (hu : u ∈ Ioo 0 1) :
    alphaNP P₀ P₁ u = P₀.real (T ⁻¹' Ioi ((P₁.map T).quantile (1 - u))) := by
  obtain ⟨γ, -, -, -, h⟩ := neymanPearson_monotoneLR h₀ h₁ hT hg hratio hu
  set t := (P₁.map T).quantile (1 - u)
  have h0 : P₀.real (T ⁻¹' {t}) = 0 := by
    rw [measureReal_def, ← Measure.map_apply hT (measurableSet_singleton t), measure_singleton]
    simp
  rw [h, integral_thresholdTest (hT measurableSet_Ioi).nullMeasurableSet
    (hT (measurableSet_singleton t)).nullMeasurableSet (measure_ne_top _ _) (measure_ne_top _ _),
    h0, mul_zero, add_zero]

open scoped ProbabilityTheory in
/-- **Randomization independent of the hypothesis does not help** (the step "the deep nodes
excluding θ and the internal randomness act only as a Markov kernel independent of the
hypothesis" of the Neyman–Pearson lower bound, Step 2). If the observation is `(x, z)` with `x ∼ P_i` and
`z ∼ κ x` under both hypotheses, then `alphaNP` is the same as for `x` alone. -/
theorem alphaNP_compProd_eq [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Z : Type*} [MeasurableSpace Z] (κ : ProbabilityTheory.Kernel X Z)
    [ProbabilityTheory.IsMarkovKernel κ] (hu : u ≤ 1) :
    alphaNP (P₀ ⊗ₘ κ) (P₁ ⊗ₘ κ) u = alphaNP P₀ P₁ u := by
  have hint : ∀ (P : Measure X) [IsProbabilityMeasure P] (φ : X × Z → ℝ), IsStatisticalTest φ →
      ∫ y, φ y ∂(P ⊗ₘ κ) = ∫ x, ∫ z, φ (x, z) ∂κ x ∂P := fun P _ φ hφ ↦
    Measure.integral_compProd (hφ.integrable _)
  have hsec : ∀ φ : X × Z → ℝ, IsStatisticalTest φ → ∀ x, IsStatisticalTest fun z ↦ φ (x, z) :=
    fun φ hφ x ↦ .mk (hφ.measurable.comp measurable_prodMk_left) fun z ↦ hφ.mem_Icc _
  refine le_antisymm ?_ ?_
  · have h := alphaNP_le_alphaNP_map (P₀ := P₀ ⊗ₘ κ) (P₁ := P₁ ⊗ₘ κ) (u := u) measurable_fst hu
    have e₀ : (P₀ ⊗ₘ κ).map Prod.fst = P₀ := Measure.fst_compProd P₀ κ
    have e₁ : (P₁ ⊗ₘ κ).map Prod.fst = P₁ := Measure.fst_compProd P₁ κ
    rwa [e₀, e₁] at h
  · refine csInf_le_csInf (npSizes_bddBelow _ _ _) (npSizes_nonempty _ _ hu) ?_
    rintro s ⟨φ, hφ, hφu, rfl⟩
    refine ⟨fun x ↦ ∫ z, φ (x, z) ∂κ x,
      .mk (hφ.measurable.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
        fun x ↦ (hsec φ hφ x).integral_mem_Icc (κ x), ?_, ?_⟩
    · rwa [hint P₁ φ hφ] at hφu
    · rw [hint P₀ φ hφ]

/-! ### The maximal power `betaNP` (dual form, used in the dual maximal-power bound) -/

/-- Powers `∫ φ dP₁` of all tests with size `∫ φ dP₀ ≤ a`. -/
def npPowers (P₀ P₁ : Measure X) (a : ℝ) : Set ℝ :=
  {s | ∃ φ : X → ℝ, IsStatisticalTest φ ∧ ∫ x, φ x ∂P₀ ≤ a ∧ ∫ x, φ x ∂P₁ = s}

/-- `betaNP P₀ P₁ a`: the supremum of the powers under `P₁` of all tests of size at most `a`
under `P₀` (`beta_NP(R, g, p₀)`). -/
def betaNP (P₀ P₁ : Measure X) (a : ℝ) : ℝ := sSup (npPowers P₀ P₁ a)

theorem npPowers_bddAbove (P₀ P₁ : Measure X) [IsProbabilityMeasure P₁] (a : ℝ) :
    BddAbove (npPowers P₀ P₁ a) :=
  ⟨1, by rintro s ⟨φ, hφ, -, rfl⟩; exact (hφ.integral_mem_Icc P₁).2⟩

theorem npPowers_nonempty (P₀ P₁ : Measure X) {a : ℝ} (ha : 0 ≤ a) :
    (npPowers P₀ P₁ a).Nonempty :=
  ⟨∫ _x, (0 : ℝ) ∂P₁, fun _ ↦ 0, IsStatisticalTest.const ⟨le_rfl, zero_le_one⟩,
    by simpa using ha, rfl⟩

/-- Every test of size at most `a` has power at most `betaNP P₀ P₁ a`. -/
theorem integral_le_betaNP [IsProbabilityMeasure P₁] {a : ℝ} {φ : X → ℝ}
    (hφ : IsStatisticalTest φ) (ha : ∫ x, φ x ∂P₀ ≤ a) : ∫ x, φ x ∂P₁ ≤ betaNP P₀ P₁ a :=
  le_csSup (npPowers_bddAbove P₀ P₁ a) ⟨φ, hφ, ha, rfl⟩

/-- `betaNP` is non-decreasing in the size. -/
theorem betaNP_mono [IsProbabilityMeasure P₁] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    betaNP P₀ P₁ a ≤ betaNP P₀ P₁ b :=
  csSup_le_csSup (npPowers_bddAbove P₀ P₁ b) (npPowers_nonempty P₀ P₁ ha) (by
    rintro s ⟨φ, hφ, h, rfl⟩
    exact ⟨φ, hφ, h.trans hab, rfl⟩)

/-- **Concavity of `betaNP`** on `[0, 1]` (mixing two tests). -/
theorem betaNP_concaveOn [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    ConcaveOn ℝ (Icc 0 1) (betaNP P₀ P₁) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro a ha b hb l m hl hm hlm
  simp only [smul_eq_mul]
  have hint : ∀ (P : Measure X) [IsProbabilityMeasure P] (φ ψ : X → ℝ),
      IsStatisticalTest φ → IsStatisticalTest ψ →
      ∫ x, (l * φ x + m * ψ x) ∂P = l * ∫ x, φ x ∂P + m * ∫ x, ψ x ∂P := by
    intro P _ φ ψ hφ hψ
    rw [integral_add ((hφ.integrable P).const_mul l) ((hψ.integrable P).const_mul m),
      integral_const_mul, integral_const_mul]
  have key : ∀ s ∈ npPowers P₀ P₁ a, ∀ r ∈ npPowers P₀ P₁ b,
      l * s + m * r ≤ betaNP P₀ P₁ (l * a + m * b) := by
    rintro _ ⟨φ, hφ, hφa, rfl⟩ _ ⟨ψ, hψ, hψb, rfl⟩
    have hmix : IsStatisticalTest (fun x ↦ l * φ x + m * ψ x) :=
      .mk ((hφ.measurable.const_mul l).add (hψ.measurable.const_mul m)) fun x ↦
        ⟨by nlinarith [hφ.nonneg x, hψ.nonneg x], by nlinarith [hφ.le_one x, hψ.le_one x]⟩
    have h := integral_le_betaNP (P₀ := P₀) (P₁ := P₁) hmix (a := l * a + m * b) (by
      rw [hint P₀ φ ψ hφ hψ]
      nlinarith [mul_le_mul_of_nonneg_left hφa hl, mul_le_mul_of_nonneg_left hψb hm])
    rwa [hint P₁ φ ψ hφ hψ] at h
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs, hslt⟩ := exists_lt_of_lt_csSup (npPowers_nonempty P₀ P₁ ha.1)
    (sub_lt_self (betaNP P₀ P₁ a) hε)
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_lt_csSup (npPowers_nonempty P₀ P₁ hb.1)
    (sub_lt_self (betaNP P₀ P₁ b) hε)
  have h1 := mul_le_mul_of_nonneg_left hslt.le hl
  have h2 := mul_le_mul_of_nonneg_left hrlt.le hm
  have h3 : l * (betaNP P₀ P₁ a - ε) + m * (betaNP P₀ P₁ b - ε) =
      l * betaNP P₀ P₁ a + m * betaNP P₀ P₁ b - ε := by
    linear_combination (-ε) * hlm
  have := key s hs r hr
  linarith

/-- **Dual maximal-power averaging step.** Alternatives `P θ` with a common maximal-power function
`B = betaNP P₀ (P θ)`, probability weights `w`, tests `φ θ`: the weighted average power is at
most `B` of the weighted average size. -/
theorem avg_power_le_betaNP {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (P : ι → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure P₀] (B : ℝ → ℝ)
    (hB : ∀ i ∈ s, betaNP P₀ (P i) = B) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (φ : ι → X → ℝ) (hφ : ∀ i ∈ s, IsStatisticalTest (φ i)) :
    ∑ i ∈ s, w i * ∫ x, φ i x ∂P i ≤ B (∑ i ∈ s, w i * ∫ x, φ i x ∂P₀) := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hB0 := hB i₀ hi₀
  have hmem : ∀ i ∈ s, (∫ x, φ i x ∂P₀) ∈ Icc (0 : ℝ) 1 :=
    fun i hi ↦ (hφ i hi).integral_mem_Icc P₀
  calc ∑ i ∈ s, w i * ∫ x, φ i x ∂P i
      ≤ ∑ i ∈ s, w i * betaNP P₀ (P i₀) (∫ x, φ i x ∂P₀) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i hi)
        rw [hB0.trans (hB i hi).symm]
        exact integral_le_betaNP (hφ i hi) le_rfl
    _ ≤ betaNP P₀ (P i₀) (∑ i ∈ s, w i * ∫ x, φ i x ∂P₀) := by
        simpa [smul_eq_mul] using
          (betaNP_concaveOn (P₀ := P₀) (P₁ := P i₀)).le_map_sum hw hw1 hmem
    _ = B (∑ i ∈ s, w i * ∫ x, φ i x ∂P₀) := by rw [hB0]

end GwTradeoff

end

#print axioms GwTradeoff.alphaNP_le_integral
#print axioms GwTradeoff.np_fundamental
#print axioms GwTradeoff.np_size_le
#print axioms GwTradeoff.neymanPearson
#print axioms GwTradeoff.neymanPearson_of_isProbabilityMeasure
#print axioms GwTradeoff.neymanPearson_ump
#print axioms GwTradeoff.alphaNP_self
#print axioms GwTradeoff.alphaNP_mono
#print axioms GwTradeoff.alphaNP_le_self
#print axioms GwTradeoff.alphaNP_nonneg
#print axioms GwTradeoff.alphaNP_convexOn
#print axioms GwTradeoff.alphaNP_sum_le
#print axioms GwTradeoff.avg_size_ge_alphaNP
#print axioms GwTradeoff.alphaNP_le_alphaNP_map
#print axioms GwTradeoff.alphaNP_le_alphaNP_comp
#print axioms GwTradeoff.neymanPearson_monotoneLR
#print axioms GwTradeoff.alphaNP_eq_tail_of_monotoneLR
#print axioms GwTradeoff.alphaNP_compProd_eq
#print axioms GwTradeoff.integral_le_betaNP
#print axioms GwTradeoff.betaNP_mono
#print axioms GwTradeoff.betaNP_concaveOn
#print axioms GwTradeoff.avg_power_le_betaNP
