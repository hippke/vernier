-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhSurfL6
import GwExponent.Algebra.YhHolder

/-!
# Yh package: a priori bound on the restriction profile (fixed-`s` restriction `L^{6/5} → L²`)

Needed to bound the NUMBER of levels in the level-set argument (`O(log)` levels): `u_φ(s) ≤ (4π²)^{1/3} ‖φ‖_{6/5}²` for every
`s`. This is the dual of the fixed-`s` `L² → L⁶` estimate (`yh_surf_L6`); not in the note (the note interpolates).

Plan (about 120 lines):
1. For `R : ℕ` put `g_R q = if |q.2| ≤ R then kerFT φ (yhSurf s q) else 0` (on `yhQ`). It is measurable (`yh_kerFT_continuous`,
   `yh_surf_continuous`, `Measurable.ite`), bounded by `∫ ‖φ‖` (`yh_kerFT_norm_le`) and vanishes off
   `Set.Icc (-R) R` in `v`; on `volume.restrict yhQ` it is integrable and in `L²` (`yh_bdd_integrable` with
   `S = Set.Icc 1 2 ×ˢ Set.Icc (-R) R`). Put `A_R = ∫⁻ q in yhQ, ‖g_R q‖ₑ ^ 2 < ⊤`.
2. `g_R · conj (kerFT φ ∘ yhSurf s) = g_R · conj g_R` pointwise, so `A_R = ‖∫ g_R · conj(kerFT φ (yhSurf s q))‖ₑ`
   (`yh_enorm_integral_mul_conj`), and by `yh_duality (volume.restrict yhQ) (yhSurf s)` this is
   `‖∫ yhExtS s g_R λ · conj (φ λ) dλ‖ₑ`.
3. `yh_pair_holder` with `p = 6`, `q = 6/5`: `A_R ≤ (∫ ‖yhExtS s g_R‖ₑ^6)^{1/6} (∫ ‖φ‖ₑ^{6/5})^{5/6}`
   (convert `‖·‖ₑ ^ (6:ℝ)` to the `ℕ` power, `ENNReal.rpow_natCast`), and `yh_surf_L6`:
   `≤ (4π²)^{1/6} A_R^{1/2} (∫ ‖φ‖ₑ^{6/5})^{5/6}` (`ENNReal.mul_rpow_of_nonneg`, `← ENNReal.rpow_natCast`, `← ENNReal.rpow_mul`).
4. `yh_absorb_half`: `A_R ≤ (4π²)^{1/3} (∫ ‖φ‖ₑ^{6/5})^{5/3}` (`ENNReal.ofReal_rpow_of_nonneg`, `← ENNReal.rpow_natCast`,
   `← ENNReal.rpow_mul`, `norm_num`).
5. `yhProf φ s = ⨆ R, A_R`: `lintegral_iSup` for the monotone sequence `‖g_R‖ₑ²` (monotone in `R`; pointwise
   supremum is `‖kerFT φ (yhSurf s q)‖ₑ²` by `exists_nat_ge |q.2|`), then `iSup_le`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The truncated restriction profile: `kerFT φ ∘ yhSurf s` cut off to `1 ≤ H ≤ 2`, `|v| ≤ R`. -/
private noncomputable def yhTrunc (φ : ℝ × ℝ × ℝ → ℂ) (s : ℝ) (R : ℕ) (q : ℝ × ℝ) : ℂ :=
  (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-(R : ℝ)) R).indicator (fun q => OneSided.kerFT φ (yhSurf s q)) q

private lemma yhTrunc_meas (φ : ℝ × ℝ × ℝ → ℂ) (hφ : Integrable φ) (s : ℝ) (R : ℕ) :
    Measurable (yhTrunc φ s R) := by
  unfold yhTrunc
  refine Measurable.indicator ?_ (measurableSet_Icc.prod measurableSet_Icc)
  exact ((yh_kerFT_continuous φ hφ).comp (yh_surf_continuous s)).measurable

private lemma yhTrunc_bdd (φ : ℝ × ℝ × ℝ → ℂ) (s : ℝ) (R : ℕ) (q : ℝ × ℝ) :
    ‖yhTrunc φ s R q‖ ≤ ∫ l, ‖φ l‖ := by
  unfold yhTrunc
  by_cases hq : q ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-(R : ℝ)) R
  · rw [Set.indicator_of_mem hq]; exact yh_kerFT_norm_le φ _
  · rw [Set.indicator_of_notMem hq, norm_zero]; exact integral_nonneg fun _ => norm_nonneg _

private lemma yhTrunc_memLp (φ : ℝ × ℝ × ℝ → ℂ) (hφ : Integrable φ) (s : ℝ) (R : ℕ) :
    Integrable (yhTrunc φ s R) (volume.restrict yhQ) ∧ MemLp (yhTrunc φ s R) 2 (volume.restrict yhQ) := by
  have hS : MeasurableSet (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-(R : ℝ)) R) :=
    measurableSet_Icc.prod measurableSet_Icc
  refine yh_bdd_integrable (volume.restrict yhQ) _ hS ?_ _ (yhTrunc_meas φ hφ s R).aestronglyMeasurable
    _ (yhTrunc_bdd φ s R) ?_
  · refine ne_top_of_le_ne_top ?_ (Measure.restrict_le_self _)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · intro z hz
    unfold yhTrunc
    rw [Set.indicator_of_notMem hz]

/-- The a priori bound for the truncated profile `A_R`. -/
private lemma yhTrunc_A_le (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (hφ1 : Integrable φ) (s : ℝ) (R : ℕ) :
    ∫⁻ q in yhQ, ‖yhTrunc φ s R q‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * (∫⁻ y, ‖φ y‖ₑ ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 3) := by
  set g := yhTrunc φ s R with hg
  obtain ⟨hg1, hg2⟩ := yhTrunc_memLp φ hφ1 s R
  set A := ∫⁻ q in yhQ, ‖g q‖ₑ ^ 2 with hA
  set P := ∫⁻ y, ‖φ y‖ₑ ^ ((6 : ℝ) / 5) with hP
  have hAfin : A ≠ ⊤ := by
    have := hg2.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hg2.aestronglyMeasurable] at this
    simpa [hA, ENNReal.rpow_two] using this.ne
  -- A = ‖∫ g conj g‖
  have hconj : ∫ q, g q * starRingEnd ℂ (OneSided.kerFT φ (yhSurf s q)) ∂(volume.restrict yhQ) =
      ∫ q, g q * starRingEnd ℂ (g q) ∂(volume.restrict yhQ) := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [hg, yhTrunc]
    by_cases hq : q ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-(R : ℝ)) R
    · rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]; simp
  have h1 : A = ‖∫ lam, yhExtS s g lam * starRingEnd ℂ (φ lam)‖ₑ := by
    have := yh_duality (volume.restrict yhQ) (yhSurf s) (yh_surf_continuous s).measurable g hg1 φ hφm hφ1
    unfold yhExtS
    rw [this, hconj, yh_enorm_integral_mul_conj _ g hg2]
  -- Hölder
  have hext : Continuous (yhExtS s g) := yh_ext_continuous _ _ (yh_surf_continuous s).measurable g hg1
  have hpq : (6 : ℝ).HolderConjugate (6 / 5) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 := yh_pair_holder volume (yhExtS s g) φ hext.measurable.aemeasurable hφm.aemeasurable 6 (6 / 5) hpq
  have h6 : ∫⁻ lam, ‖yhExtS s g lam‖ₑ ^ (6 : ℝ) ≤ ENNReal.ofReal (4 * Real.pi ^ 2) * A ^ 3 := by
    have := yh_surf_L6 s g hg1 hg2
    have e : ∀ x : ℝ≥0∞, x ^ (6 : ℝ) = x ^ (6 : ℕ) := fun x => by exact_mod_cast ENNReal.rpow_natCast x 6
    simp only [e]
    exact this
  have h3 : (∫⁻ lam, ‖yhExtS s g lam‖ₑ ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) ≤
      ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 6)) * A ^ ((1 : ℝ) / 2) := by
    calc (∫⁻ lam, ‖yhExtS s g lam‖ₑ ^ (6 : ℝ)) ^ ((1 : ℝ) / 6)
        ≤ (ENNReal.ofReal (4 * Real.pi ^ 2) * A ^ 3) ^ ((1 : ℝ) / 6) :=
          ENNReal.rpow_le_rpow h6 (by norm_num)
      _ = ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 6)) * A ^ ((1 : ℝ) / 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast A 3,
            ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          norm_num
  have e65 : (1 : ℝ) / (6 / 5) = 5 / 6 := by norm_num
  have h4 : A ≤ A ^ ((1 : ℝ) / 2) *
      (ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 6)) * P ^ ((5 : ℝ) / 6)) := by
    calc A = _ := h1
      _ ≤ _ := h2
      _ ≤ (ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 6)) * A ^ ((1 : ℝ) / 2)) * P ^ ((5 : ℝ) / 6) := by
          rw [e65]; exact mul_le_mul_left h3 _
      _ = _ := by ring
  have h5 := yh_absorb_half A _ hAfin h4
  refine h5.trans (le_of_eq ?_)
  have hc : ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 6)) ^ 2 =
      ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hp : (P ^ ((5 : ℝ) / 6)) ^ 2 = P ^ ((5 : ℝ) / 3) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, hc, hp]

theorem yh_sup_bound (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (hφ1 : Integrable φ) (s : ℝ) :
    yhProf φ s ≤
      ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * (∫⁻ y, ‖φ y‖ₑ ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 3) := by
  have hmono : Monotone fun (R : ℕ) q => ‖yhTrunc φ s R q‖ₑ ^ 2 := by
    intro R R' hRR' q
    simp only
    unfold yhTrunc
    by_cases hq : q ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-(R : ℝ)) R
    · have hR : (R : ℝ) ≤ R' := by exact_mod_cast hRR'
      have hq' : q ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-(R' : ℝ)) R' :=
        ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq']
    · rw [Set.indicator_of_notMem hq]; simp
  have hQ : MeasurableSet yhQ :=
    (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_fst measurable_const)
  have hle : ∀ q ∈ yhQ, ‖OneSided.kerFT φ (yhSurf s q)‖ₑ ^ 2 ≤ ⨆ R : ℕ, ‖yhTrunc φ s R q‖ₑ ^ 2 := by
    intro q hq
    obtain ⟨R, hR⟩ := exists_nat_ge |q.2|
    refine le_trans (le_of_eq ?_) (le_iSup (fun R : ℕ => ‖yhTrunc φ s R q‖ₑ ^ 2) R)
    have hmem : q ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-(R : ℝ)) R :=
      ⟨hq, abs_le.mp hR⟩
    simp only [yhTrunc, Set.indicator_of_mem hmem]
  calc yhProf φ s
      ≤ ∫⁻ q in yhQ, ⨆ R : ℕ, ‖yhTrunc φ s R q‖ₑ ^ 2 := by
        unfold yhProf
        exact setLIntegral_mono' hQ hle
    _ = ⨆ R : ℕ, ∫⁻ q in yhQ, ‖yhTrunc φ s R q‖ₑ ^ 2 :=
        lintegral_iSup (fun R => ((yhTrunc_meas φ hφ1 s R).eNorm.pow_const 2)) hmono
    _ ≤ _ := iSup_le fun R => yhTrunc_A_le φ hφm hφ1 s R

end GwExponent.Algebra
