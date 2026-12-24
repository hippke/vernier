-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmFubini
import GwPaper.CmFirstDeriv

/-!
# CmTailA: `∫_{|a| > 336, 0 ≤ b ≤ 112, 0 ≤ c ≤ 32} ‖G‖^n ≤ 1/10000` for `n = 20, 32` (package)

Values (mpmath): `5.2e-15` and `4.7e-26`.
Plan. `cm_first_deriv` with `μ = |a| - 2b - 3c ≥ |a| - 320 ≥ 16`: `‖G‖ ≤ 2/(|a| - 320)`. `cm_lint_iter`; inner
`∫_{|a| > 336} (2/(|a|-320))^n da = 2 · 2^n 16^{1-n}/(n-1)` (two half-lines, `integral_Ioi_rpow_of_lt` after the shift
`a ↦ a - 320`); outer area `112 · 32`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private def cmtaH (n : ℕ) (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((42 / |a|) ^ n)

private lemma cmta_half (n : ℕ) (hn : 2 ≤ n) :
    ∫⁻ a in Ioi (336 : ℝ), cmtaH n a = ENNReal.ofReal (42 ^ n / 336 ^ (n - 1) / ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : -(n : ℝ) < -1 := by linarith
  have hI : IntegrableOn (fun t : ℝ => 42 ^ n * t ^ (-(n : ℝ))) (Ioi 336) :=
    (integrableOn_Ioi_rpow_of_lt hlt (by norm_num : (0:ℝ) < 336)).const_mul _
  have hval : ∫ t in Ioi (336 : ℝ), (42:ℝ) ^ n * t ^ (-(n : ℝ)) = 42 ^ n / 336 ^ (n - 1) / ((n : ℝ) - 1) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt (by norm_num : (0:ℝ) < 336)]
    have h1 : (336 : ℝ) ^ (-(n : ℝ) + 1) = 1 / 336 ^ (n - 1) := by
      have : -(n : ℝ) + 1 = -((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [h1]
    have h2 : -(n : ℝ) + 1 = -((n : ℝ) - 1) := by ring
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    rw [h2]
    field_simp
  have hcongr : ∫⁻ a in Ioi (336 : ℝ), cmtaH n a =
      ∫⁻ a in Ioi (336 : ℝ), ENNReal.ofReal ((42:ℝ) ^ n * a ^ (-(n : ℝ))) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro a ha
    have ha0 : (0:ℝ) < a := by have := mem_Ioi.1 ha; linarith
    simp only [cmtaH]
    congr 1
    rw [abs_of_pos ha0, div_pow, Real.rpow_neg ha0.le, Real.rpow_natCast]
    field_simp
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hI, hval]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have : (0:ℝ) < t := by have := mem_Ioi.1 ht; linarith
  simp only [Pi.zero_apply]
  positivity


private lemma cmta_H_meas (n : ℕ) : Measurable (cmtaH n) := by
  unfold cmtaH
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

private lemma cmta_K (n : ℕ) (hn : 2 ≤ n) :
    ∫⁻ a, {a : ℝ | 336 < |a|}.indicator (cmtaH n) a ≤
      2 * ENNReal.ofReal (42 ^ n / 336 ^ (n - 1) / ((n : ℝ) - 1)) := by
  have hS : MeasurableSet {a : ℝ | 336 < |a|} := measurableSet_lt measurable_const (by fun_prop)
  rw [lintegral_indicator hS]
  have hset : {a : ℝ | 336 < |a|} = Ioi 336 ∪ Iio (-336) := by
    ext a
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio]
    rw [lt_abs]
    constructor
    · rintro (h | h)
      · left; exact h
      · right; linarith
    · rintro (h | h)
      · left; exact h
      · right; linarith
  have hneg : ∫⁻ a in Iio (-336 : ℝ), cmtaH n a = ∫⁻ a in Ioi (336 : ℝ), cmtaH n a := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (cmtaH n) (Ioi 336)
    have h2 : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 336 = Iio (-336) := by
      ext a; simp
    rw [h2] at h1
    rw [← h1]
    apply setLIntegral_congr_fun measurableSet_Iio
    intro a _
    simp [cmtaH, abs_neg]
  rw [hset]
  calc ∫⁻ a in Ioi (336 : ℝ) ∪ Iio (-336), cmtaH n a
      ≤ (∫⁻ a in Ioi (336 : ℝ), cmtaH n a) + ∫⁻ a in Iio (-336 : ℝ), cmtaH n a :=
        lintegral_union_le _ _ _
    _ = 2 * ENNReal.ofReal (42 ^ n / 336 ^ (n - 1) / ((n : ℝ) - 1)) := by
        rw [hneg, cmta_half n hn, two_mul]

private lemma cmta_pt (n : ℕ) (_hn : 2 ≤ n) (y : Θ) (hy : y ∈ cmTailASet) :
    cmF n y ≤ cmtaH n (y 0) := by
  obtain ⟨ha, hb0, hb1, hc0, hc1⟩ := hy
  simp only [cmAM, cmBM, cmCM] at ha hb1 hc1
  have hmu : 0 < |y 0| - 320 := by linarith
  have h1 := cm_first_deriv (y 0) (y 1) (y 2) (|y 0| - 320) hb0 hc0 hmu (by linarith)
  have hy' : (![y 0, y 1, y 2] : Θ) = y := by
    funext i; fin_cases i <;> simp
  rw [hy'] at h1
  have h2 : ‖cdG y‖ ≤ 42 / |y 0| := by
    have hpos : 0 < |y 0| := by linarith
    have h3 : ‖cdG y‖ ≤ 2 / (|y 0| - 320) := by
      rw [le_div_iff₀ hmu]; exact h1
    refine h3.trans ?_
    rw [div_le_div_iff₀ hmu hpos]
    nlinarith
  unfold cmF cmtaH
  have hp : 0 ≤ 42 / |y 0| := by positivity
  rw [ENNReal.ofReal_pow hp]
  have : ((‖cdG y‖₊ : ℝ≥0∞)) = ENNReal.ofReal ‖cdG y‖ := by rw [ofReal_norm]; rfl
  rw [this]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal h2) n

private lemma cmta_main (n : ℕ) (hn : 2 ≤ n) :
    ∫⁻ y in cmTailASet, cmF n y ≤
      ENNReal.ofReal (112 * 32 * (2 * (42 ^ n / 336 ^ (n - 1) / ((n : ℝ) - 1)))) := by
  have hS : MeasurableSet cmTailASet := by
    unfold cmTailASet
    simp only [ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
    all_goals first
      | exact measurableSet_lt measurable_const (by fun_prop)
      | exact measurableSet_le measurable_const (by fun_prop)
      | exact measurableSet_le (by fun_prop) measurable_const
  set K : ℝ≥0∞ := ∫⁻ a, {a : ℝ | 336 < |a|}.indicator (cmtaH n) a with hK
  have hF : Measurable fun y : Θ => cmTailASet.indicator (fun y : Θ => cmtaH n (y 0)) y :=
    ((cmta_H_meas n).comp (by fun_prop)).indicator hS
  have step1 : ∫⁻ y in cmTailASet, cmF n y ≤ ∫⁻ y in cmTailASet, cmtaH n (y 0) :=
    setLIntegral_mono' hS (fun y hy => cmta_pt n hn y hy)
  have step2 : ∫⁻ y in cmTailASet, cmtaH n (y 0) =
      ∫⁻ y, cmTailASet.indicator (fun y : Θ => cmtaH n (y 0)) y := (lintegral_indicator hS _).symm
  refine (step1.trans step2.le).trans ?_
  rw [cm_lint_iter _ hF]
  have hinner : ∀ q : ℝ × ℝ, ∫⁻ a : ℝ, cmTailASet.indicator (fun y : Θ => cmtaH n (y 0)) ![a, q.1, q.2]
      = (Icc (0:ℝ) 112 ×ˢ Icc (0:ℝ) 32).indicator (fun _ => K) q := by
    intro q
    by_cases hq : q ∈ Icc (0:ℝ) 112 ×ˢ Icc (0:ℝ) 32
    · rw [indicator_of_mem hq]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      apply lintegral_congr
      intro a
      by_cases ha : 336 < |a|
      · rw [indicator_of_mem (a := ![a, q.1, q.2]), indicator_of_mem (a := a)]
        · simp
        · exact ha
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [cmAM, cmBM, cmCM, *]
      · rw [indicator_of_notMem (a := ![a, q.1, q.2]), indicator_of_notMem (a := a)]
        · exact ha
        · intro h; apply ha; have := h.1; simpa [cmAM] using this
    · rw [indicator_of_notMem hq]
      have : ∀ a : ℝ, cmTailASet.indicator (fun y : Θ => cmtaH n (y 0)) ![a, q.1, q.2] = 0 := by
        intro a
        apply indicator_of_notMem
        intro h
        obtain ⟨_, h1, h2, h3, h4⟩ := h
        apply hq
        simp only [cmBM, cmCM] at h2 h4
        simp at h1 h3 h2 h4
        exact ⟨⟨h1, h2⟩, h3, h4⟩
      simp [this]
  simp_rw [hinner]
  rw [lintegral_indicator_const (measurableSet_Icc.prod measurableSet_Icc)]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hK2 := cmta_K n hn
  calc K * (ENNReal.ofReal (112 - 0) * ENNReal.ofReal (32 - 0))
      ≤ (2 * ENNReal.ofReal (42 ^ n / 336 ^ (n - 1) / ((n : ℝ) - 1))) *
        (ENNReal.ofReal (112 - 0) * ENNReal.ofReal (32 - 0)) := by gcongr
    _ = _ := by
        have hnn : (0:ℝ) ≤ 42 ^ n / 336 ^ (n - 1) / ((n : ℝ) - 1) := by
          have : (2:ℝ) ≤ n := by exact_mod_cast hn
          have : (0:ℝ) < (n:ℝ) - 1 := by linarith
          positivity
        rw [show (112 * 32 * (2 * (42 ^ n / 336 ^ (n - 1) / ((n : ℝ) - 1))) : ℝ) =
          (2 * (42 ^ n / 336 ^ (n - 1) / ((n : ℝ) - 1))) * ((112 - 0) * (32 - 0)) by ring,
          ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

private theorem cmta_core :
    (∫⁻ y in cmTailASet, cmF 20 y ≤ ENNReal.ofReal (1 / 10000)) ∧
      ∫⁻ y in cmTailASet, cmF 32 y ≤ ENNReal.ofReal (1 / 10000) := by
  constructor
  · refine (cmta_main 20 (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    norm_num
  · refine (cmta_main 32 (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    norm_num

theorem cm_tail_a :
    (∫⁻ y in cmTailASet, cmF 20 y ≤ ENNReal.ofReal (1 / 10000)) ∧
      ∫⁻ y in cmTailASet, cmF 32 y ≤ ENNReal.ofReal (1 / 10000) := by
  exact cmta_core

end GwPaper.Cr
