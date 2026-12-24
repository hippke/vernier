-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfDefs

/-!
# CfMuClosed: closed forms of the overlap-moment table `muHat`

* `m ≥ 10`: `muHat m = IhatW m / volgK = cfCmu κ_m (1 + 3/(10m)) / m^{3/2}`, `cfCmu = √13608000 / (π^{3/2} T⁶ Kv)`,
  `Kv = 5(f₁³ - f₀³)/(3τ³)` (since `(π/m)^{3/2} = π^{3/2}/m^{3/2}` and `volgK = π³T⁶/√13608000 · Kv`).
* `2 ≤ m ≤ 9`: the Hölder interpolation `muHat m = mu1B^{(10-m)/9} muHat 10^{(m-1)/9}`.
* `muHat 1 = mu1B = cfMu1p / cfMu1q`; `muHat m > 0`.

## Plan
`unfold muHat IhatW volgK sqrtDetG cfCmu`; `Real.div_rpow (pi_pos.le) (Nat.cast_nonneg m)`,
`π^3 = π^{3/2} π^{3/2}` (`← Real.rpow_natCast`, `← Real.rpow_add pi_pos`), `split_ifs` for `κ_m` and
`cfKn`, `cfKd` (`push_cast`), `field_simp; ring`. `cf_muHat_one`: `unfold muHat mu1B Tspan fHi fLo cfMu1p cfMu1q;
norm_num`. Positivity: `Real.rpow_pos_of_pos`, `Real.sqrt_pos`, `pi_pos`, `tauSD`, `Tspan` positive by `norm_num`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private lemma cfmc_Kv_pos : 0 < 5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3) := by
  unfold fHi fLo tauSD; norm_num

private lemma cfmc_T_pos : 0 < Tspan := by unfold Tspan; norm_num

private lemma cfmc_pi32 : π ^ ((3 : ℝ) / 2) * π ^ ((3 : ℝ) / 2) = π ^ 3 := by
  rw [← Real.rpow_add Real.pi_pos]
  norm_num

private lemma cfmc_volgK : volgK = π ^ 3 * Tspan ^ 6 / Real.sqrt 13608000 *
    (5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3)) := by
  unfold volgK sqrtDetG; rfl

private lemma cfmc_volgK_pos : 0 < volgK := by
  rw [cfmc_volgK]
  have := cfmc_Kv_pos
  have := cfmc_T_pos
  have := Real.pi_pos
  positivity

private lemma cfmc_IhatW_pos (m : ℕ) (hm : 1 ≤ m) : 0 < IhatW m := by
  unfold IhatW
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have := Real.pi_pos
  have hk : (0 : ℝ) < kapW m := kapW_pos m
  exact mul_pos (mul_pos hk (by positivity)) (by positivity)

/-- The slack table of `CrDefs` as the natural-number ratio of `CfDefs` (Cm repair). -/
theorem cf_kap_eq (m : ℕ) : kapW m = (cfKn m : ℝ) / cfKd m := by
  by_cases h10 : m = 10
  · subst h10; norm_num [kapW, cfKn, cfKd]
  by_cases h11 : m = 11
  · subst h11; norm_num [kapW, cfKn, cfKd]
  by_cases h12 : m = 12
  · subst h12; norm_num [kapW, cfKn, cfKd]
  by_cases h13 : m = 13
  · subst h13; norm_num [kapW, cfKn, cfKd]
  by_cases h14 : m = 14
  · subst h14; norm_num [kapW, cfKn, cfKd]
  by_cases h15 : m = 15
  · subst h15; norm_num [kapW, cfKn, cfKd]
  by_cases h16 : m = 16
  · subst h16; norm_num [kapW, cfKn, cfKd]
  by_cases h17 : m = 17
  · subst h17; norm_num [kapW, cfKn, cfKd]
  by_cases h18 : m = 18
  · subst h18; norm_num [kapW, cfKn, cfKd]
  by_cases h19 : m = 19
  · subst h19; norm_num [kapW, cfKn, cfKd]
  by_cases h20 : m = 20
  · subst h20; norm_num [kapW, cfKn, cfKd]
  simp only [kapW, cfKn, cfKd, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, ↓reduceIte]
  split_ifs <;> norm_num

theorem cfCmu_pos : 0 < cfCmu := by
  unfold cfCmu
  have := cfmc_Kv_pos
  have := cfmc_T_pos
  have := Real.pi_pos
  have : (0 : ℝ) < Real.sqrt 13608000 := Real.sqrt_pos.2 (by norm_num)
  positivity

theorem cf_muHat_closed (m : ℕ) (hm : 10 ≤ m) :
    muHat m = cfCmu * ((cfKn m : ℝ) / cfKd m) * (1 + 3 / (10 * (m : ℝ))) / (m : ℝ) ^ ((3 : ℝ) / 2) := by
  have hm1 : ¬ m ≤ 1 := by omega
  have hm2 : ¬ m < 10 := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hKv := cfmc_Kv_pos
  have hT := cfmc_T_pos
  have hpi := Real.pi_pos
  have hs : (0 : ℝ) < Real.sqrt 13608000 := Real.sqrt_pos.2 (by norm_num)
  have hm32 : (0 : ℝ) < (m : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hmpos _
  have hp32 : (0 : ℝ) < π ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hpi _
  simp only [muHat, hm1, hm2, ite_false]
  rw [cfmc_volgK]
  unfold IhatW cfCmu
  rw [cf_kap_eq m]
  rw [Real.div_rpow hpi.le hmpos.le]
  generalize (5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3)) = Kv at *
  have h3 : π ^ 3 = π ^ ((3 : ℝ) / 2) * π ^ ((3 : ℝ) / 2) := cfmc_pi32.symm
  rw [h3]
  have hKd : (0 : ℝ) < cfKd m := by
    have h := kapW_pos m
    rw [cf_kap_eq m] at h
    by_contra hc
    have : (cfKd m : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    rw [this, div_zero] at h
    exact lt_irrefl 0 h
  field_simp

theorem cf_muHat_small (m : ℕ) (h2 : 2 ≤ m) (h9 : m ≤ 9) :
    muHat m = mu1B ^ ((10 - (m : ℝ)) / 9) * muHat 10 ^ (((m : ℝ) - 1) / 9) := by
  have hm1 : ¬ m ≤ 1 := by omega
  have hm2 : m < 10 := by omega
  have h10 : muHat 10 = IhatW 10 / volgK := by
    simp [muHat]
  rw [h10]
  simp only [muHat, hm1, hm2, ite_false, ite_true]

theorem cf_muHat_one : muHat 1 = (cfMu1p : ℝ) / cfMu1q := by
  unfold muHat mu1B Tspan fHi fLo cfMu1p cfMu1q
  norm_num

theorem cf_muHat_pos (m : ℕ) : 0 < muHat m := by
  have hmu1 : 0 < mu1B := by unfold mu1B Tspan fHi fLo; norm_num
  unfold muHat
  by_cases h1 : m ≤ 1
  · simp [h1, hmu1]
  · by_cases h10 : m < 10
    · simp only [h1, h10, ite_false, ite_true]
      have := cfmc_IhatW_pos 10 (by norm_num)
      have := cfmc_volgK_pos
      apply mul_pos (Real.rpow_pos_of_pos hmu1 _) (Real.rpow_pos_of_pos (by positivity) _)
    · simp only [h1, h10, ite_false]
      exact div_pos (cfmc_IhatW_pos m (by omega)) cfmc_volgK_pos

end GwPaper.Cr
