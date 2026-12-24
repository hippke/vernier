-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmFubini
import GwPaper.CmS2Decay
import GwPaper.CdPlanch

/-!
# CmTailB: `∫_{b > 112, 0 ≤ c ≤ 32} ‖G‖^n ≤ 1/10000` for `n = 20, 32` (package)

Values (mpmath): `1.5e-6` and `3.3e-12`.
Plan. As `CmTailC`: for `b > 112`, `0 ≤ c ≤ 32`: `2b - 6c ≥ 2b - 192 ≥ 32 > 0`, `cm_S2_decay` gives
`‖G‖² ≤ 4/(2b - 192)`, so `‖G‖^n ≤ (4/(2b-192))^{(n-2)/2} ‖G‖²`; `cd_parseval_le`; then
`∫_0^{32} ∫_{112}^∞ π (4/(2b-192))^q db dc = 32 π 4^q 32^{1-q}/(2(q-1))` (`q = 9, 15`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cmtb_lint_b (q : ℕ) (hq : 2 ≤ q) :
    ∫⁻ b in Ioi (112:ℝ), ENNReal.ofReal ((14 / b) ^ q)
      = ENNReal.ofReal (14 ^ q * (112:ℝ) ^ (1 - (q:ℝ)) / ((q:ℝ) - 1)) := by
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have ha : -(q:ℝ) < -1 := by linarith
  have hint := integrableOn_Ioi_rpow_of_lt ha (by norm_num : (0:ℝ) < 112)
  have h1 : ∫⁻ b in Ioi (112:ℝ), ENNReal.ofReal ((14 / b) ^ q)
      = ∫⁻ b in Ioi (112:ℝ), ENNReal.ofReal (14 ^ q * b ^ (-(q:ℝ))) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro b hb
    have hb0 : 0 < b := lt_trans (by norm_num : (0:ℝ) < 112) hb
    beta_reduce
    rw [Real.rpow_neg hb0.le, Real.rpow_natCast, div_pow, div_eq_mul_inv]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt ha (by norm_num)]
    congr 1
    have : -(q:ℝ) + 1 = 1 - q := by ring
    rw [this]
    have h2 : (1 - (q:ℝ)) ≠ 0 := by linarith
    have h3 : ((q:ℝ) - 1) ≠ 0 := by linarith
    field_simp
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    have hb0 : 0 < b := lt_trans (by norm_num : (0:ℝ) < 112) hb
    simp only [Pi.zero_apply]
    positivity

private lemma cmtb_pt (q : ℕ) (a b c : ℝ) (hb : 112 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 32) :
    cmF (2 * q + 2) ![a, b, c] ≤ ENNReal.ofReal ((14 / b) ^ q) * cmF 2 ![a, b, c] := by
  have hS := cm_S2_decay a b c hc0 (by linarith)
  have hb0 : 0 < b := by linarith
  have h14 : ‖cdG ![a, b, c]‖ ^ 2 ≤ 14 / b := by
    rw [le_div_iff₀ hb0]
    have h2 : 2 * b / 7 ≤ 2 * b - 6 * c := by linarith
    have h3 : 0 ≤ ‖cdG ![a, b, c]‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have e : ∀ n : ℕ, cmF n ![a, b, c] = ENNReal.ofReal (‖cdG ![a, b, c]‖ ^ n) := by
    intro n
    unfold cmF
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  rw [e, e, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have : ‖cdG ![a, b, c]‖ ^ (2 * q + 2) = (‖cdG ![a, b, c]‖ ^ 2) ^ q * ‖cdG ![a, b, c]‖ ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h14 q) (by positivity)

private lemma cmtb_lint_b' (q : ℕ) (hq : 2 ≤ q) :
    ∫⁻ b in Ioi (112:ℝ), ENNReal.ofReal ((14 / b) ^ q)
      = ENNReal.ofReal (14 ^ q / (112:ℝ) ^ (q - 1) / ((q:ℝ) - 1)) := by
  rw [cmtb_lint_b q hq]
  congr 1
  have h : (1 - (q:ℝ)) = -((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  field_simp

private lemma cmtb_meas_F (n : ℕ) : Measurable (cmF n) := by
  unfold cmF
  exact (ENNReal.continuous_coe.comp (continuous_nnNorm.comp cd_continuous_G)).measurable.pow_const n

private lemma cmtb_meas_set : MeasurableSet cmTailBSet := by
  unfold cmTailBSet
  have h1 : Measurable fun y : Θ => y 1 := measurable_pi_apply 1
  have h2 : Measurable fun y : Θ => y 2 := measurable_pi_apply 2
  exact (measurableSet_lt (measurable_const (a := cmBM)) h1).inter
    ((measurableSet_le (measurable_const (a := (0:ℝ))) h2).inter (measurableSet_le h2 (measurable_const (a := cmCM))))

private lemma cmtb_mem (a b c : ℝ) :
    (![a, b, c] : Θ) ∈ cmTailBSet ↔ 112 < b ∧ 0 ≤ c ∧ c ≤ 32 := by
  simp [cmTailBSet, cmBM, cmCM]

theorem cmtb_general (q : ℕ) (hq : 2 ≤ q) :
    ∫⁻ y in cmTailBSet, cmF (2 * q + 2) y
      ≤ ENNReal.ofReal (14 ^ q / (112:ℝ) ^ (q - 1) / ((q:ℝ) - 1) * π * 32) := by
  set g : Θ → ℝ≥0∞ := fun y => ENNReal.ofReal ((14 / y 1) ^ q) * cmF 2 y with hg
  have hgm : Measurable g := by
    have : Measurable fun y : Θ => ENNReal.ofReal ((14 / y 1) ^ q) := by
      have h1 : Measurable fun y : Θ => y 1 := measurable_pi_apply 1
      exact (((measurable_const.div h1).pow_const q)).ennreal_ofReal
    exact this.mul (cmtb_meas_F 2)
  set T : Set (ℝ × ℝ) := Ioi (112:ℝ) ×ˢ Icc (0:ℝ) 32 with hT
  set h : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((14 / p.1) ^ q) * ENNReal.ofReal π with hh
  have hhm : Measurable h := by
    have : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((14 / p.1) ^ q) :=
      ((measurable_const.div measurable_fst).pow_const q).ennreal_ofReal
    exact this.mul measurable_const
  have hTm : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Icc
  calc ∫⁻ y in cmTailBSet, cmF (2 * q + 2) y ≤ ∫⁻ y in cmTailBSet, g y := by
        apply setLIntegral_mono hgm
        intro y hy
        have hy' : (![y 0, y 1, y 2] : Θ) = y := by
          funext i; fin_cases i <;> rfl
        rw [← hy'] at hy
        obtain ⟨h1, h2, h3⟩ := (cmtb_mem _ _ _).1 hy
        have := cmtb_pt q (y 0) (y 1) (y 2) h1 h2 h3
        rw [hy'] at this
        exact this
    _ = ∫⁻ y, cmTailBSet.indicator g y := (lintegral_indicator cmtb_meas_set g).symm
    _ = ∫⁻ p : ℝ × ℝ, ∫⁻ a : ℝ, cmTailBSet.indicator g ![a, p.1, p.2] :=
        cm_lint_iter _ (hgm.indicator cmtb_meas_set)
    _ ≤ ∫⁻ p : ℝ × ℝ, T.indicator h p := by
        apply lintegral_mono
        intro p
        by_cases hp : p ∈ T
        · rw [Set.indicator_of_mem hp]
          obtain ⟨hp1, hp2⟩ := hp
          have hmem : ∀ a : ℝ, (![a, p.1, p.2] : Θ) ∈ cmTailBSet := fun a =>
            (cmtb_mem _ _ _).2 ⟨hp1, hp2.1, hp2.2⟩
          calc ∫⁻ a : ℝ, cmTailBSet.indicator g ![a, p.1, p.2]
              = ∫⁻ a : ℝ, ENNReal.ofReal ((14 / p.1) ^ q) * cmF 2 ![a, p.1, p.2] := by
                congr 1; ext a
                rw [Set.indicator_of_mem (hmem a)]
                simp [hg]
            _ = ENNReal.ofReal ((14 / p.1) ^ q) * ∫⁻ a : ℝ, cmF 2 ![a, p.1, p.2] :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ h p := by
                rw [hh]
                exact mul_le_mul_right (cd_parseval_le p.1 p.2) _
        · rw [Set.indicator_of_notMem hp]
          have : ∀ a : ℝ, cmTailBSet.indicator g ![a, p.1, p.2] = 0 := by
            intro a
            apply Set.indicator_of_notMem
            intro hm
            obtain ⟨h1, h2, h3⟩ := (cmtb_mem _ _ _).1 hm
            exact hp ⟨h1, h2, h3⟩
          simp [this]
    _ = ∫⁻ p in T, h p := lintegral_indicator hTm h
    _ = ∫⁻ b in Ioi (112:ℝ), ∫⁻ c in Icc (0:ℝ) 32, h (b, c) := by
        rw [hT, Measure.volume_eq_prod, setLIntegral_prod _ hhm.aemeasurable]
    _ = ∫⁻ b in Ioi (112:ℝ), ENNReal.ofReal ((14 / b) ^ q) * ENNReal.ofReal π * ENNReal.ofReal 32 := by
        apply lintegral_congr
        intro b
        simp only [hh]
        rw [setLIntegral_const, Real.volume_Icc]
        simp
    _ = _ := by
        rw [lintegral_mul_const', lintegral_mul_const', cmtb_lint_b' q hq,
          ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul]
        · have : (0:ℝ) < (q:ℝ) - 1 := by
            have : (2:ℝ) ≤ q := by exact_mod_cast hq
            linarith
          have := Real.pi_pos
          positivity
        · have : (0:ℝ) < (q:ℝ) - 1 := by
            have : (2:ℝ) ≤ q := by exact_mod_cast hq
            linarith
          positivity
        · exact ENNReal.ofReal_ne_top
        · exact ENNReal.ofReal_ne_top

theorem cm_tail_b :
    (∫⁻ y in cmTailBSet, cmF 20 y ≤ ENNReal.ofReal (1 / 10000)) ∧
      ∫⁻ y in cmTailBSet, cmF 32 y ≤ ENNReal.ofReal (1 / 10000) := by
  have hpi := Real.pi_lt_d2
  constructor
  · have h := cmtb_general 9 (by norm_num)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    norm_num
    nlinarith
  · have h := cmtb_general 15 (by norm_num)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    norm_num
    nlinarith

end GwPaper.Cr
