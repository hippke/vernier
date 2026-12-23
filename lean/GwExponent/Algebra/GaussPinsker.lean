-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeBinKL
import GwExponent.Algebra.GaussDefs

/-!
# Pinsker-Jensen for averaged binary divergences (package `GaussPinsker`)

Source: GE.md Thm 3.2 (`ζ ≥ 2Δ²`) and Cor. 4.3 proof (`Δ/4 ≤ E √(κ/2) ≤ √(E κ/2)`).

Proof plan.
* `klBin_ge_sq'`: interior case `0 < b < 1` is `klBin_ge_sq` (PipeBinKL); `b = 0` forces `a = 0`, `klBin 0 0 = 0`
  (`simp [klBin]`); `b = 1` forces `a = 1`, `klBin 1 1 = 0`.
* `avg_abs_le`: if `θ ↦ |b θ - a|` is not integrable the integral is `0` (`integral_undef`). Otherwise
  `(∫ |g|)² ≤ ∫ g²` on a probability space (`ConvexOn.map_integral_le` for `x ↦ x²`, or
  `0 ≤ ∫ (|g| - ∫|g|)²` expanded with `integral_sub`, `integral_mul_left`, `integral_const`); `g² ≤ klBin/2` pointwise
  (`klBin_ge_sq'`), `integral_mono` (`g²` integrable: bounded by `1`, measurable from `|g|`); `Real.le_sqrt`.
* `wsum_sqrt_le`: Cauchy-Schwarz `(∑ π √(x/2))² ≤ (∑ π)(∑ π x/2)` (`Finset.inner_mul_le_norm_mul_norm` or
  `Finset.sum_mul_sq_le_sq_mul_sq` with `√π √π √(x/2)`), `IsProb`.
* `gProb_mem`, `gProb_compl`: `gNull` is a probability measure (`Measure.pi` of probability measures,
  `ProbabilityTheory.instIsProbabilityMeasureGaussianReal`), `gShift` too (`isProbabilityMeasure_map`, measurable
  translation); `prob_compl_eq_one_sub`.
* `event_adv_le`: `∫ (Pθ - P0) ≤ ∫ |Pθ - P0|` (`integral_mono_of_nonneg`-free: case integrable / `integral_undef`), then
  `avg_abs_le` with `h0, h1` from `GaussShiftEquiv` (for `E` and `Eᶜ`, `ENNReal.toReal_eq_zero_iff`, finiteness).
* `avgKL_ge_of_adv`: `event_adv_le`, square both sides (`Real.sq_sqrt`, `pow_le_pow_left₀`).
-/

open MeasureTheory

namespace GwExponent.Algebra

/-! ### Helpers: the Gaussian experiment is a probability measure -/

private instance pk_null_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (gNull ι) := by
  unfold gNull; infer_instance

private instance pk_shift_prob {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    IsProbabilityMeasure (gShift v) := by
  unfold gShift
  infer_instance

/-- Probabilities of events lie in `[0, 1]`. -/
private lemma pk_gProb_bounds {ι : Type*} {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    (E : Set (ι → ℝ)) : 0 ≤ gProb P E ∧ gProb P E ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : P E ≤ 1)
  simpa [gProb] using h

/-- Complement rule for the real-valued probability `gProb`. -/
private lemma pk_gProb_compl {ι : Type*} {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) : gProb P Eᶜ = 1 - gProb P E := by
  have h := congrArg ENNReal.toReal (prob_add_prob_compl (μ := P) hE)
  rw [ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P Eᶜ), ENNReal.toReal_one] at h
  unfold gProb
  linarith

/-- A probability is zero (as a real number) iff the event is null. -/
private lemma pk_gProb_eq_zero {ι : Type*} {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    (E : Set (ι → ℝ)) : gProb P E = 0 ↔ P E = 0 := by
  unfold gProb
  simp [ENNReal.toReal_eq_zero_iff, measure_ne_top P E]

/-- Null events of the planted law are null under `N(0, I)`. -/
private lemma pk_zero_of {ι : Type*} [Fintype ι] (hequiv : GaussShiftEquiv ι) (v : ι → ℝ)
    (E : Set (ι → ℝ)) (hE : MeasurableSet E) (h : gProb (gShift v) E = 0) :
    gProb (gNull ι) E = 0 := by
  rw [pk_gProb_eq_zero] at h ⊢
  exact (hequiv v E hE).mpr h

/-- Events of probability one under the planted law have probability one under `N(0, I)`. -/
private lemma pk_one_of {ι : Type*} [Fintype ι] (hequiv : GaussShiftEquiv ι) (v : ι → ℝ)
    (E : Set (ι → ℝ)) (hE : MeasurableSet E) (h : gProb (gShift v) E = 1) :
    gProb (gNull ι) E = 1 := by
  have hc : gProb (gShift v) Eᶜ = 0 := by
    rw [pk_gProb_compl hE]; linarith
  have h2 := pk_zero_of hequiv v Eᶜ hE.compl hc
  rw [pk_gProb_compl hE] at h2
  linarith

/-! ### The package -/

theorem klBin_ge_sq' {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) : 2 * (b - a) ^ 2 ≤ klBin a b := by
  rcases hb0.eq_or_lt with hb | hbpos
  · have ha : a = 0 := h0 hb.symm
    subst ha
    rw [← hb]
    simp [klBin]
  · rcases hb1.eq_or_lt with hb' | hblt
    · have ha : a = 1 := h1 hb'
      subst ha
      rw [hb']
      simp [klBin]
    · exact klBin_ge_sq ha0 ha1 hbpos hblt

/-- The pointwise binary divergence `kl(P₀(E) ‖ P_v(E))` is nonnegative under `GaussShiftEquiv`. -/
private lemma pk_klBin_nonneg {ι : Type*} [Fintype ι] (hequiv : GaussShiftEquiv ι) (v : ι → ℝ)
    (E : Set (ι → ℝ)) (hE : MeasurableSet E) :
    0 ≤ klBin (gProb (gNull ι) E) (gProb (gShift v) E) := by
  obtain ⟨ha0, ha1⟩ := pk_gProb_bounds (P := gNull ι) E
  obtain ⟨hb0, hb1⟩ := pk_gProb_bounds (P := gShift v) E
  have h := klBin_ge_sq' ha0 ha1 hb0 hb1 (pk_zero_of hequiv v E hE) (pk_one_of hequiv v E hE)
  linarith [sq_nonneg (gProb (gShift v) E - gProb (gNull ι) E)]

theorem avg_abs_le {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ] (a : ℝ)
    (b : Θ → ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : ∀ θ, 0 ≤ b θ) (hb1 : ∀ θ, b θ ≤ 1)
    (h0 : ∀ θ, b θ = 0 → a = 0) (h1 : ∀ θ, b θ = 1 → a = 1)
    (hint : Integrable (fun θ => klBin a (b θ)) μ) :
    ∫ θ, |b θ - a| ∂μ ≤ Real.sqrt ((∫ θ, klBin a (b θ) ∂μ) / 2) := by
  by_cases hI : Integrable (fun θ => |b θ - a|) μ
  · obtain ⟨M, hM⟩ : ∃ M, M = ∫ θ, |b θ - a| ∂μ := ⟨_, rfl⟩
    rw [← hM]
    -- the square `|b - a|²` is integrable (it is bounded by 1)
    have hsq : Integrable (fun θ => |b θ - a| ^ 2) μ := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (hI.aestronglyMeasurable.pow 2)
        (Filter.Eventually.of_forall fun θ => ?_)
      have hgl : |b θ - a| ≤ 1 := abs_le.mpr ⟨by linarith [hb0 θ, hb1 θ], by linarith [hb0 θ, hb1 θ]⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (b θ - a)]
    -- `∫ (2 M |g| - M²) = M²`
    have hlow : ∫ θ, (2 * M * |b θ - a| - M ^ 2) ∂μ = M ^ 2 := by
      rw [integral_sub (hI.const_mul _) (integrable_const _), integral_const_mul, integral_const, ← hM]
      simp only [probReal_univ, one_smul]
      ring
    -- pointwise `2 M |g| - M² ≤ g²`
    have hpt : ∀ θ, 2 * M * |b θ - a| - M ^ 2 ≤ |b θ - a| ^ 2 := fun θ => by
      nlinarith [sq_nonneg (|b θ - a| - M)]
    have hmono : ∫ θ, (2 * M * |b θ - a| - M ^ 2) ∂μ ≤ ∫ θ, |b θ - a| ^ 2 ∂μ :=
      integral_mono ((hI.const_mul _).sub (integrable_const _)) hsq hpt
    -- `∫ g² ≤ (∫ klBin)/2`
    have hK : ∫ θ, |b θ - a| ^ 2 ∂μ ≤ (∫ θ, klBin a (b θ) ∂μ) / 2 := by
      rw [← integral_div]
      refine integral_mono hsq (hint.div_const 2) (fun θ => ?_)
      have h := klBin_ge_sq' ha0 ha1 (hb0 θ) (hb1 θ) (h0 θ) (h1 θ)
      rw [sq_abs]
      linarith
    have hM2 : M ^ 2 ≤ (∫ θ, klBin a (b θ) ∂μ) / 2 := by
      rw [hlow] at hmono
      linarith
    exact le_trans (le_abs_self M) (Real.abs_le_sqrt hM2)
  · rw [integral_undef hI]
    exact Real.sqrt_nonneg _

theorem wsum_sqrt_le {V : Type*} [Fintype V] (π : V → ℝ) (hπ : IsProb π) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    ∑ v, π v * Real.sqrt (x v / 2) ≤ Real.sqrt ((∑ v, π v * x v) / 2) := by
  obtain ⟨hπ0, hπ1⟩ := hπ
  have hc : ConcaveOn ℝ (Set.Ici 0) Real.sqrt := Real.strictConcaveOn_sqrt.concaveOn
  have hJ := hc.le_map_sum (p := fun v => x v / 2) (fun v _ => hπ0 v) hπ1
    (fun v _ => Set.mem_Ici.mpr (div_nonneg (hx v) (by norm_num)))
  simp only [smul_eq_mul] at hJ
  have hs : ∑ v, π v * (x v / 2) = (∑ v, π v * x v) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  rw [hs] at hJ
  exact hJ

theorem gProb_mem {ι : Type*} [Fintype ι] (v : ι → ℝ) (E : Set (ι → ℝ)) :
    (0 ≤ gProb (gNull ι) E ∧ gProb (gNull ι) E ≤ 1) ∧ (0 ≤ gProb (gShift v) E ∧ gProb (gShift v) E ≤ 1) := by
  exact ⟨pk_gProb_bounds (P := gNull ι) E, pk_gProb_bounds (P := gShift v) E⟩

theorem event_adv_le {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (s : Θ → ι → ℝ) (hequiv : GaussShiftEquiv ι) (E : Set (ι → ℝ)) (hE : MeasurableSet E)
    (hint : Integrable (fun θ => klBin (gProb (gNull ι) E) (gProb (gShift (s θ)) E)) μ) :
    ∫ θ, (gProb (gShift (s θ)) E - gProb (gNull ι) E) ∂μ ≤ Real.sqrt (avgKL μ s E / 2) := by
  have hb0 : ∀ θ, 0 ≤ gProb (gShift (s θ)) E := fun θ => (pk_gProb_bounds (P := gShift (s θ)) E).1
  have hb1 : ∀ θ, gProb (gShift (s θ)) E ≤ 1 := fun θ => (pk_gProb_bounds (P := gShift (s θ)) E).2
  have key := avg_abs_le μ (gProb (gNull ι) E) (fun θ => gProb (gShift (s θ)) E)
    (pk_gProb_bounds (P := gNull ι) E).1 (pk_gProb_bounds (P := gNull ι) E).2 hb0 hb1
    (fun θ => pk_zero_of hequiv (s θ) E hE) (fun θ => pk_one_of hequiv (s θ) E hE) hint
  unfold avgKL
  by_cases hI : Integrable (fun θ => gProb (gShift (s θ)) E - gProb (gNull ι) E) μ
  · exact (integral_mono hI hI.abs (fun θ => le_abs_self _)).trans key
  · rw [integral_undef hI]
    exact Real.sqrt_nonneg _

/-- An averaged advantage `Δ ≥ 0` forces `E_θ kl(P₀(E) ‖ P_θ(E)) ≥ 2Δ²` (GE Thm 3.2, `ζ ≥ 2Δ²`). -/
theorem avgKL_ge_of_adv {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] (μ : Measure Θ)
    [IsProbabilityMeasure μ] (s : Θ → ι → ℝ) (hequiv : GaussShiftEquiv ι) (E : Set (ι → ℝ))
    (hE : MeasurableSet E)
    (hint : Integrable (fun θ => klBin (gProb (gNull ι) E) (gProb (gShift (s θ)) E)) μ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hadv : Δ ≤ ∫ θ, (gProb (gShift (s θ)) E - gProb (gNull ι) E) ∂μ) :
    2 * Δ ^ 2 ≤ avgKL μ s E := by
  have hK : 0 ≤ avgKL μ s E := by
    unfold avgKL
    exact integral_nonneg (fun θ => pk_klBin_nonneg hequiv (s θ) E hE)
  have hX : 0 ≤ avgKL μ s E / 2 := div_nonneg hK (by norm_num)
  have h1 := hadv.trans (event_adv_le μ s hequiv E hE hint)
  have h2 : Δ ^ 2 ≤ (Real.sqrt (avgKL μ s E / 2)) ^ 2 := pow_le_pow_left₀ hΔ h1 2
  rw [Real.sq_sqrt hX] at h2
  linarith

end GwExponent.Algebra
