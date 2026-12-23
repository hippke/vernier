-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhDefs

/-!
# Yh package: Hölder-type inequalities and absorption lemmas in `ℝ≥0∞`

Generic measure theory used by the dual level-set argument (EXTENSION.md sect. C, replacement of the mixed-norm
interpolation). Everything is stated with lintegrals of `‖·‖ₑ` powers.

* `yh_pair_holder`: `‖∫ u φ̄‖ₑ ≤ ‖u‖_p ‖φ‖_q`, `p, q` Hölder conjugate. Plan: `enorm_integral_le_lintegral_enorm`,
  `enorm_mul`, `Complex.enorm_conj` (or `RCLike.enorm_conj`), then `ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hpq`
  with `hu.enorm`, `hφ.enorm`.
* `yh_interp_26`: `∫|G|³ ≤ (∫|G|²)^{3/4} (∫|G|⁶)^{1/4}`. Plan: `|G|³ = |G|^{3/2} · |G|^{3/2}`
  (`ENNReal.rpow_add` or `← ENNReal.rpow_add` with the zero/top cases handled by `ENNReal.rpow_add_of_nonneg`), Hölder
  with `p = 4/3`, `q = 4` (`Real.HolderConjugate` from `Real.holderConjugate_iff`), `(x^{3/2})^{4/3} = x^2`,
  `(x^{3/2})^4 = x^6` (`ENNReal.rpow_mul`), exponents `1/p = 3/4`, `1/q = 1/4` (`norm_num`).
* `yh_jensen6`: `(∫_E g)⁶ ≤ ρ(E)⁵ ∫_E g⁶`. Plan: Hölder with `1 · g`, `p = 6/5`, `q = 6` on `ρ.restrict E`:
  `∫_E g ≤ ρ(E)^{5/6} (∫_E g^6)^{1/6}` (`lintegral_one`, `Measure.restrict_apply_univ`), then raise to the 6th power
  (`ENNReal.rpow_natCast`, `ENNReal.mul_rpow_of_nonneg`, `← ENNReal.rpow_mul`).
* `yh_six_fifths`: `‖φ‖_{6/5}² ≤ ρ(B)^{1/3} ‖φ‖_{3/2}²` (powers as stated) for `φ` vanishing off `B`. Plan: the integrand
  vanishes off `B` (`setLIntegral_eq_of_support_subset` or `lintegral_indicator`), Hölder on `ρ.restrict B` with
  `1 · |φ|^{6/5}`, `p = 5`, `q = 5/4`: `∫_B |φ|^{6/5} ≤ ρ(B)^{1/5} (∫ |φ|^{3/2})^{4/5}`; raise to `5/3`
  (`ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`, `← ENNReal.rpow_mul`, `norm_num`).
* `yh_cs`: Cauchy–Schwarz, `ENNReal.lintegral_mul_le_Lp_mul_Lq` with `p = q = 2` (`Real.HolderConjugate.two_two`
  or `⟨by norm_num, ...⟩`).
* `yh_enorm_integral_mul_conj`: `h · conj h = ((‖h‖² : ℝ) : ℂ)` (`Complex.mul_conj`, `Complex.normSq_eq_norm_sq`),
  `integral_ofReal`, `Complex.enorm_real`/`Real.enorm_of_nonneg` (integral of a nonnegative function),
  `ofReal_integral_eq_lintegral_ofReal` (needs `hh.integrable_norm_pow` / `MemLp.integrable_sq`),
  `ENNReal.ofReal_pow`, `ofReal_norm`.
* `yh_bdd_integrable`: `g = S.indicator g`; on `ρ.restrict S` (finite) `MemLp.of_bound` for `p = 1` and `p = 2`
  (`memLp_one_iff_integrable`), then `IntegrableOn.integrable_of_forall_not_mem_eq_zero` /
  `MemLp` via `memLp_indicator_iff_restrict`.
* `yh_absorb_*`: elementary `ℝ≥0∞` algebra. Cases `A = 0` (trivial) and `0 < A < ⊤`: divide by `A^{1/2}` (resp.
  `A^{1/4}`, `I^{2/3}`) with `ENNReal.rpow_add`, `ENNReal.mul_le_mul_right`, then raise to a power (`ENNReal.rpow_le_rpow`).
  The `yh_absorb_*` lemmas also hold when `B = ⊤` (right side `⊤`).
-/

open MeasureTheory
open scoped ENNReal

/-- Power of a rpow: `(x ^ a) ^ n = x ^ (a * n)` for a natural exponent `n`. -/
private lemma yh_pow_rpow (x : ℝ≥0∞) (a : ℝ) (n : ℕ) : (x ^ a) ^ n = x ^ (a * n) := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]

/-- Cancellation of a nonzero finite factor in `ℝ≥0∞`. -/
private lemma yh_cancel (a b c : ℝ≥0∞) (ha0 : a ≠ 0) (haT : a ≠ ⊤) (h : a * b ≤ a * c) : b ≤ c :=
  (ENNReal.mul_le_mul_iff_right ha0 haT).mp h

namespace GwExponent.Algebra

theorem yh_pair_holder {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (u φ : Z → ℂ) (hu : AEMeasurable u ρ)
    (hφ : AEMeasurable φ ρ) (p q : ℝ) (hpq : p.HolderConjugate q) :
    ‖∫ z, u z * starRingEnd ℂ (φ z) ∂ρ‖ₑ ≤
      (∫⁻ z, ‖u z‖ₑ ^ p ∂ρ) ^ (1 / p) * (∫⁻ z, ‖φ z‖ₑ ^ q ∂ρ) ^ (1 / q) := by
  calc ‖∫ z, u z * starRingEnd ℂ (φ z) ∂ρ‖ₑ
      ≤ ∫⁻ z, ‖u z * starRingEnd ℂ (φ z)‖ₑ ∂ρ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ z, (fun z => ‖u z‖ₑ) z * (fun z => ‖φ z‖ₑ) z ∂ρ := by
        refine lintegral_congr fun z => ?_
        simp
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hpq hu.eNorm hφ.eNorm

theorem yh_interp_26 {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (G : Z → ℂ) (hG : AEMeasurable G ρ) :
    ∫⁻ z, ‖G z‖ₑ ^ (3 : ℝ) ∂ρ ≤
      (∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂ρ) ^ ((3 : ℝ) / 4) * (∫⁻ z, ‖G z‖ₑ ^ (6 : ℝ) ∂ρ) ^ ((1 : ℝ) / 4) := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf : AEMeasurable (fun z => ‖G z‖ₑ ^ ((3 : ℝ) / 2)) ρ := hG.eNorm.pow_const _
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hpq hf hf
  have h1 : ∫⁻ z, ‖G z‖ₑ ^ (3 : ℝ) ∂ρ
      = ∫⁻ z, (fun z => ‖G z‖ₑ ^ ((3 : ℝ) / 2)) z * (fun z => ‖G z‖ₑ ^ ((3 : ℝ) / 2)) z ∂ρ := by
    refine lintegral_congr fun z => ?_
    show ‖G z‖ₑ ^ (3 : ℝ) = ‖G z‖ₑ ^ ((3 : ℝ) / 2) * ‖G z‖ₑ ^ ((3 : ℝ) / 2)
    rw [← ENNReal.rpow_add_of_nonneg (x := ‖G z‖ₑ) ((3 : ℝ) / 2) ((3 : ℝ) / 2)
      (by norm_num) (by norm_num)]
    norm_num
  have h2 : ∀ z, (‖G z‖ₑ ^ ((3 : ℝ) / 2)) ^ ((4 : ℝ) / 3) = ‖G z‖ₑ ^ (2 : ℝ) := by
    intro z
    rw [← ENNReal.rpow_mul]; norm_num
  have h3 : ∀ z, (‖G z‖ₑ ^ ((3 : ℝ) / 2)) ^ (4 : ℝ) = ‖G z‖ₑ ^ (6 : ℝ) := by
    intro z
    rw [← ENNReal.rpow_mul]; norm_num
  have e1 : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
  simp only [h2, h3, e1] at key
  rw [h1]
  exact key

theorem yh_jensen6 {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (E : Set Z) (hE : MeasurableSet E)
    (hEf : ρ E ≠ ⊤) (g : Z → ℝ≥0∞) (hg : AEMeasurable g (ρ.restrict E)) :
    (∫⁻ z in E, g z ∂ρ) ^ 6 ≤ ρ E ^ 5 * ∫⁻ z in E, g z ^ 6 ∂ρ := by
  have hpq : (6 / 5 : ℝ).HolderConjugate 6 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (ρ.restrict E) hpq
    (aemeasurable_const (b := (1 : ℝ≥0∞))) hg
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one, Measure.restrict_apply_univ] at key
  have e1 : (1 : ℝ) / (6 / 5) = 5 / 6 := by norm_num
  have hpow6 : ∀ x : ℝ≥0∞, x ^ (6 : ℝ) = x ^ (6 : ℕ) := fun x => by
    exact_mod_cast ENNReal.rpow_natCast x 6
  simp only [e1, hpow6] at key
  have hsix : ∀ x : ℝ≥0∞, (x ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) = x ^ (5 : ℕ) := by
    intro x
    rw [yh_pow_rpow, show (5 : ℝ) / 6 * ((6 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  calc (∫⁻ z in E, g z ∂ρ) ^ 6
      ≤ (ρ E ^ ((5 : ℝ) / 6) * (∫⁻ z in E, g z ^ 6 ∂ρ) ^ ((1 : ℝ) / 6)) ^ 6 :=
        pow_le_pow_left₀ zero_le key 6
    _ = ρ E ^ 5 * ∫⁻ z in E, g z ^ 6 ∂ρ := by
        rw [mul_pow, hsix, yh_pow_rpow, show (1 : ℝ) / 6 * ((6 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, pow_one]


theorem yh_six_fifths {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (B : Set Z) (hB : MeasurableSet B)
    (φ : Z → ℂ) (hφm : AEMeasurable φ ρ) (hφB : ∀ z, z ∉ B → φ z = 0) :
    (∫⁻ z, ‖φ z‖ₑ ^ ((6 : ℝ) / 5) ∂ρ) ^ ((5 : ℝ) / 3) ≤
      ρ B ^ ((1 : ℝ) / 3) * (∫⁻ z, ‖φ z‖ₑ ^ ((3 : ℝ) / 2) ∂ρ) ^ ((4 : ℝ) / 3) := by
  have hpq : (5 : ℝ).HolderConjugate (5 / 4) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf : AEMeasurable (B.indicator (1 : Z → ℝ≥0∞)) ρ :=
    (measurable_const.indicator hB).aemeasurable
  have hg : AEMeasurable (fun z => ‖φ z‖ₑ ^ ((6 : ℝ) / 5)) ρ := hφm.eNorm.pow_const _
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hpq hf hg
  have hfpt : ∀ z, B.indicator (1 : Z → ℝ≥0∞) z * ‖φ z‖ₑ ^ ((6 : ℝ) / 5) = ‖φ z‖ₑ ^ ((6 : ℝ) / 5) := by
    intro z
    by_cases hz : z ∈ B
    · simp [hz]
    · have h0 : ‖φ z‖ₑ = 0 := by simp [hφB z hz]
      simp [hz, h0, ENNReal.zero_rpow_of_pos]
  have hfp : ∀ z, B.indicator (1 : Z → ℝ≥0∞) z ^ (5 : ℝ) = B.indicator (1 : Z → ℝ≥0∞) z := by
    intro z
    by_cases hz : z ∈ B
    · simp [hz]
    · simp [hz]
  have hgq : ∀ z, (‖φ z‖ₑ ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 4) = ‖φ z‖ₑ ^ ((3 : ℝ) / 2) := by
    intro z
    rw [← ENNReal.rpow_mul]; norm_num
  have hint : ∫⁻ z, B.indicator (1 : Z → ℝ≥0∞) z ^ (5 : ℝ) ∂ρ = ρ B := by
    simp only [hfp]
    exact lintegral_indicator_one hB
  have e1 : (1 : ℝ) / (5 / 4) = 4 / 5 := by norm_num
  simp only [Pi.mul_apply, hfpt, hgq, hint, e1] at key
  refine (ENNReal.rpow_le_rpow key (by norm_num)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num


theorem yh_cs {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (w u : Z → ℝ≥0∞) (hw : AEMeasurable w ρ)
    (hu : AEMeasurable u ρ) :
    ∫⁻ z, w z * u z ∂ρ ≤ (∫⁻ z, w z ^ (2 : ℝ) ∂ρ) ^ ((1 : ℝ) / 2) * (∫⁻ z, u z ^ (2 : ℝ) ∂ρ) ^ ((1 : ℝ) / 2) := by
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two hw hu


theorem yh_enorm_integral_mul_conj {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (h : Z → ℂ)
    (hh : MemLp h 2 ρ) :
    ‖∫ z, h z * starRingEnd ℂ (h z) ∂ρ‖ₑ = ∫⁻ z, ‖h z‖ₑ ^ 2 ∂ρ := by
  have hint : Integrable (fun z => ‖h z‖ ^ 2) ρ := hh.norm.integrable_sq
  have hpt : ∀ z, h z * starRingEnd ℂ (h z) = ((‖h z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnn : 0 ≤ ∫ z, ‖h z‖ ^ 2 ∂ρ := integral_nonneg fun z => by positivity
  have hI : ∫ z, h z * starRingEnd ℂ (h z) ∂ρ = ((∫ z, ‖h z‖ ^ 2 ∂ρ : ℝ) : ℂ) := by
    simp_rw [hpt]
    exact integral_ofReal
  rw [hI, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => by positivity)]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]


theorem yh_bdd_integrable {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (S : Set Z) (hS : MeasurableSet S)
    (hSf : ρ S ≠ ⊤) (g : Z → ℂ) (hg : AEStronglyMeasurable g ρ) (K : ℝ) (hK : ∀ z, ‖g z‖ ≤ K)
    (hgS : ∀ z, z ∉ S → g z = 0) : Integrable g ρ ∧ MemLp g 2 ρ := by
  have hgS' : g = S.indicator g := by
    funext z
    by_cases hz : z ∈ S
    · simp [hz]
    · simp [hz, hgS z hz]
  have : IsFiniteMeasure (ρ.restrict S) := isFiniteMeasure_restrict.mpr hSf
  have m1 : MemLp g 1 (ρ.restrict S) := MemLp.of_bound hg.restrict K (ae_of_all _ hK)
  have m2 : MemLp g 2 (ρ.restrict S) := MemLp.of_bound hg.restrict K (ae_of_all _ hK)
  refine ⟨?_, ?_⟩
  · rw [hgS']
    exact (integrable_indicator_iff hS).mpr (memLp_one_iff_integrable.mp m1)
  · rw [hgS']
    exact (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr m2


theorem yh_absorb_half (A B : ℝ≥0∞) (hA : A ≠ ⊤) (h : A ≤ A ^ ((1 : ℝ) / 2) * B) : A ≤ B ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = A ^ ((1 : ℝ) / 2) := ⟨_, rfl⟩
  have hsq : a ^ 2 = A := by
    rw [ha, yh_pow_rpow, show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, pow_one]
  rw [← ha] at h
  by_cases ha0 : a = 0
  · rw [← hsq, ha0]; simp
  have haT : a ≠ ⊤ := by
    intro ht
    apply hA
    rw [← hsq, ht]
    simp
  have h' : a * a ≤ a * B := by
    rw [← sq, hsq]; exact h
  have hab : a ≤ B := yh_cancel a a B ha0 haT h'
  rw [← hsq]
  exact pow_le_pow_left₀ zero_le hab 2


theorem yh_absorb_quarter (A B : ℝ≥0∞) (hA : A ≠ ⊤) (h : A ≤ A ^ ((1 : ℝ) / 4) * B) : A ^ 3 ≤ B ^ 4 := by
  obtain ⟨a, ha⟩ : ∃ a, a = A ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  have h4 : a ^ 4 = A := by
    rw [ha, yh_pow_rpow, show (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, pow_one]
  rw [← ha] at h
  by_cases ha0 : a = 0
  · rw [← h4, ha0]; simp
  have haT : a ≠ ⊤ := by
    intro ht
    apply hA
    rw [← h4, ht]
    simp
  have h' : a * a ^ 3 ≤ a * B := by
    calc a * a ^ 3 = a ^ 4 := by ring
      _ ≤ a * B := by rw [h4]; exact h
  have hab : a ^ 3 ≤ B := yh_cancel a _ B ha0 haT h'
  calc A ^ 3 = (a ^ 3) ^ 4 := by rw [← h4]; ring
    _ ≤ B ^ 4 := pow_le_pow_left₀ zero_le hab 4


theorem yh_absorb_twothirds (I B : ℝ≥0∞) (hI : I ≠ ⊤) (h : I ≤ B * I ^ ((2 : ℝ) / 3)) : I ≤ B ^ 3 := by
  obtain ⟨c, hc⟩ : ∃ c, c = I ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have hc3 : c ^ 3 = I := by
    rw [hc, yh_pow_rpow, show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, pow_one]
  have hc2 : I ^ ((2 : ℝ) / 3) = c ^ 2 := by
    rw [hc, yh_pow_rpow, show (1 : ℝ) / 3 * ((2 : ℕ) : ℝ) = (2 : ℝ) / 3 by norm_num]
  rw [hc2] at h
  rw [← hc3] at h ⊢
  by_cases hc0 : c = 0
  · rw [hc0]; simp
  have hcT : c ≠ ⊤ := by
    intro ht
    apply hI
    rw [← hc3, ht]
    simp
  have h4 : c ^ 2 * c ≤ c ^ 2 * B := by
    calc c ^ 2 * c = c ^ 3 := by ring
      _ ≤ B * c ^ 2 := h
      _ = c ^ 2 * B := by ring
  have hcB : c ≤ B := yh_cancel _ _ _ (pow_ne_zero 2 hc0) (ENNReal.pow_ne_top hcT) h4
  exact pow_le_pow_left₀ zero_le hcB 3


end GwExponent.Algebra
