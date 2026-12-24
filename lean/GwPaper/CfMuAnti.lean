-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfMuClosed

/-!
# CfMuAnti: `muHat 201 ≤ muHat m` for `1 ≤ m ≤ 200`

Numerically checked (non-increasing on 1..201).

## Plan
* `m ≥ 16`: `cf_muHat_closed` for `m` and `201` with `κ_m = kapW m ≥ 6/5 = κ_201`; `(1 + 3/(10x)) / x^{3/2}` is antitone in
  `x > 0` (product of two positive antitone factors: `div_le_div_of_nonneg_left`, `Real.rpow_le_rpow`).
* `10 ≤ m < 16`: `κ_m = kapW m ≥ 6/5` (Cm table) and the same monotone factor.
* `m ≤ 9`: `muHat 10 ≤ mu1B` (crude: `cfCmu ≤ 1e-21` from `π ≥ 3`, `√13608000 ≤ 3700`, so `muHat 10 < 1e-22`, while
  `mu1B = cfMu1p/cfMu1q > 6e-11`); `m = 1`: done; `2 ≤ m ≤ 9`: `cf_muHat_small`, and `x^a y^b ≥ y^a y^b = y^{a+b} = y`
  for `x ≥ y > 0`, `a, b ≥ 0`, `a + b = 1` (`Real.rpow_le_rpow`, `← Real.rpow_add`); then `muHat 10 ≥ muHat 201`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private lemma cfma_muHat10 : muHat 10 = IhatW 10 / volgK := by
  simp [muHat]

private lemma cfma_IhatW10_le : IhatW 10 ≤ 3 := by
  unfold IhatW
  have hk : kapW 10 = 5 := by norm_num [kapW]
  rw [hk]
  have hx : (0 : ℝ) < π / ((10 : ℕ) : ℝ) := by positivity
  have h1 : π / ((10 : ℕ) : ℝ) ≤ 2 / 5 := by
    have := Real.pi_lt_four
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    linarith
  have h2 : (π / ((10 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤ (π / ((10 : ℕ) : ℝ)) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx (le_trans h1 (by norm_num)) (by norm_num)
  rw [Real.rpow_one] at h2
  have h3 : (0 : ℝ) ≤ (π / ((10 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hx.le _
  have h4 : (π / ((10 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤ 2 / 5 := le_trans h2 h1
  push_cast at h4 ⊢
  nlinarith

private lemma cfma_volgK_ge : 27 * Tspan ^ 6 / 3700 * (5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3)) ≤ volgK := by
  unfold volgK sqrtDetG
  have hs : Real.sqrt 13608000 ≤ 3700 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hs0 : (0 : ℝ) < Real.sqrt 13608000 := Real.sqrt_pos.2 (by norm_num)
  have hpi3 : (27 : ℝ) ≤ π ^ 3 := by
    have := Real.pi_gt_three
    nlinarith [sq_nonneg π, mul_pos (by linarith : (0:ℝ) < π) (by linarith : (0:ℝ) < π)]
  have hKv : 0 < 5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3) := by unfold fHi fLo tauSD; norm_num
  have hT : 0 < Tspan ^ 6 := by unfold Tspan; positivity
  apply mul_le_mul_of_nonneg_right _ hKv.le
  calc 27 * Tspan ^ 6 / 3700 ≤ 27 * Tspan ^ 6 / Real.sqrt 13608000 := by
        apply div_le_div_of_nonneg_left (by positivity) hs0 hs
    _ ≤ π ^ 3 * Tspan ^ 6 / Real.sqrt 13608000 := by
        apply div_le_div_of_nonneg_right _ hs0.le
        nlinarith

private lemma cfma_muHat10_le : muHat 10 ≤ mu1B := by
  rw [cfma_muHat10]
  have hv : 0 < volgK := by
    refine lt_of_lt_of_le ?_ cfma_volgK_ge
    unfold Tspan fHi fLo tauSD; norm_num
  rw [div_le_iff₀ hv]
  have h3 := cfma_IhatW10_le
  have : 3 ≤ mu1B * (27 * Tspan ^ 6 / 3700 * (5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3))) := by
    unfold mu1B Tspan fHi fLo tauSD; norm_num
  have h4 : mu1B * (27 * Tspan ^ 6 / 3700 * (5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3))) ≤ mu1B * volgK := by
    apply mul_le_mul_of_nonneg_left cfma_volgK_ge
    unfold mu1B Tspan fHi fLo; norm_num
  linarith

private lemma cfma_anti_closed (m : ℕ) (h10 : 10 ≤ m) (h201 : m ≤ 201) : muHat 201 ≤ muHat m := by
  rw [cf_muHat_closed m h10, cf_muHat_closed 201 (by norm_num)]
  have hC := cfCmu_pos
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmle : (m : ℝ) ≤ 201 := by exact_mod_cast h201
  have hm10 : (10 : ℝ) ≤ m := by exact_mod_cast h10
  have hκ : ((cfKn 201 : ℕ) : ℝ) / cfKd 201 ≤ (cfKn m : ℝ) / cfKd m := by
    have h201' : cfKn 201 = 6 := by simp [cfKn]
    have h201'' : cfKd 201 = 5 := by simp [cfKd]
    rw [h201', h201'', ← cf_kap_eq m]
    have := kapW_ge_six_fifths m
    norm_num at this ⊢
    linarith
  have hκ0 : (0 : ℝ) < (cfKn m : ℝ) / cfKd m := by
    rw [← cf_kap_eq m]; exact kapW_pos m
  have hp : ((m : ℝ)) ^ ((3 : ℝ) / 2) ≤ (201 : ℝ) ^ ((3 : ℝ) / 2) := by
    apply Real.rpow_le_rpow hmpos.le hmle (by norm_num)
  have hpm : (0 : ℝ) < (m : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hmpos _
  have hg : (1 + 3 / (10 * ((201 : ℕ) : ℝ))) / ((201 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)
      ≤ (1 + 3 / (10 * (m : ℝ))) / (m : ℝ) ^ ((3 : ℝ) / 2) := by
    push_cast
    have hn : 1 + 3 / (10 * (201 : ℝ)) ≤ 1 + 3 / (10 * (m : ℝ)) := by
      have : 3 / (10 * (201 : ℝ)) ≤ 3 / (10 * (m : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hn0 : (0 : ℝ) ≤ 1 + 3 / (10 * (201 : ℝ)) := by positivity
    calc (1 + 3 / (10 * (201 : ℝ))) / (201 : ℝ) ^ ((3 : ℝ) / 2)
        ≤ (1 + 3 / (10 * (201 : ℝ))) / (m : ℝ) ^ ((3 : ℝ) / 2) :=
          div_le_div_of_nonneg_left hn0 hpm hp
      _ ≤ _ := div_le_div_of_nonneg_right hn hpm.le
  have hκ1 : (0 : ℝ) < (cfKn 201 : ℝ) / cfKd 201 := by
    simp [cfKn, cfKd]
  have e1 : ∀ (k a b : ℝ), cfCmu * k * a / b = cfCmu * (k * (a / b)) := fun k a b => by ring
  rw [e1, e1]
  have : ((cfKn 201 : ℕ) : ℝ) / cfKd 201 * ((1 + 3 / (10 * ((201 : ℕ) : ℝ))) / ((201 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))
      ≤ (cfKn m : ℝ) / cfKd m * ((1 + 3 / (10 * (m : ℝ))) / (m : ℝ) ^ ((3 : ℝ) / 2)) := by
    apply mul_le_mul hκ hg (by positivity) hκ0.le
  exact mul_le_mul_of_nonneg_left this hC.le

private lemma cfma_anti_small (m : ℕ) (h2 : 2 ≤ m) (h9 : m ≤ 9) : muHat 10 ≤ muHat m := by
  rw [cf_muHat_small m h2 h9]
  have hle := cfma_muHat10_le
  have hpos := cf_muHat_pos 10
  have hmu1 : 0 < mu1B := lt_of_lt_of_le hpos hle
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h2
  have hm9 : (m : ℝ) ≤ 9 := by exact_mod_cast h9
  have ha : 0 ≤ (10 - (m : ℝ)) / 9 := by apply div_nonneg <;> linarith
  have hb : 0 ≤ ((m : ℝ) - 1) / 9 := by apply div_nonneg <;> linarith
  have hab : (10 - (m : ℝ)) / 9 + ((m : ℝ) - 1) / 9 = 1 := by ring
  calc muHat 10 = muHat 10 ^ ((10 - (m : ℝ)) / 9) * muHat 10 ^ (((m : ℝ) - 1) / 9) := by
        rw [← Real.rpow_add hpos, hab, Real.rpow_one]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right
        · exact Real.rpow_le_rpow hpos.le hle ha
        · exact (Real.rpow_pos_of_pos hpos _).le

theorem cf_muHat_anti_aux : ∀ m ∈ Finset.Icc 1 200, muHat 201 ≤ muHat m := by
  intro m hm
  rw [Finset.mem_Icc] at hm
  obtain ⟨h1, h200⟩ := hm
  have h10 := cfma_anti_closed 10 (by norm_num) (by norm_num)
  by_cases hm10 : 10 ≤ m
  · exact cfma_anti_closed m hm10 (by omega)
  · by_cases hm1 : m = 1
    · subst hm1
      have : muHat 1 = mu1B := by simp [muHat]
      rw [this]
      exact h10.trans cfma_muHat10_le
    · exact h10.trans (cfma_anti_small m (by omega) (by omega))

end GwPaper.Cr
