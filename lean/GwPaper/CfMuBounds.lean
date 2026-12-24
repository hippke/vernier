-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfMuClosed
import GwPaper.CfNumCmu
import GwPaper.CfKerMu

/-!
# CfMuBounds: the `muHat` table bounds from the kernel check `cfKerMu`

`muHat m ≤ MU_m / 2^200` for `1 ≤ m ≤ 201` and `ML / 2^200 ≤ muHat 201`.

## Plan
`cfKerMu` splits (`Bool.and_eq_true`, `List.all_eq_true`, `List.mem_range`, `Nat.ble_eq`) into the four checks.
`cfCmu ≤ CU/2^300`, `CL/2^300 ≤ cfCmu` from `cf_Cmu_bounds` (`unfold cfCmu Tspan tauSD fHi fLo; norm_num` to match).
* `m = 1`: `cf_muHat_one`, cast of `p 2^200 ≤ MU_1 q`.
* `10 ≤ m ≤ 201`: `cf_muHat_closed`; `y := muHat m ≥ 0`; `y² ≤ (CU κ (10m+3) / (2^300 10m))² / m³` by
  `(m^{3/2})² = m³` (`← Real.rpow_natCast`, `← Real.rpow_mul`); the kernel inequality cast to ℝ gives
  `y² ≤ (MU_m/2^200)²`, then `abs_le_abs`/`pow_le_pow_left` inverse: `sq_le_sq'` / `Real.sqrt_le_sqrt` (`y ≥ 0`).
* `2 ≤ m ≤ 9`: `cf_muHat_small`; `muHat 10 ≤ MU_10/2^200` (previous case), monotonicity of `rpow` in the base
  (`Real.rpow_le_rpow`); `a^{(10-m)/9} b^{(m-1)/9} = (a^{10-m} b^{m-1})^{1/9}` (`Real.mul_rpow`, `← Real.rpow_natCast`,
  `← Real.rpow_mul`); the kernel inequality `mu1B^{10-m} (MU_10/2^200)^{m-1} ≤ (MU_m/2^200)^9` and
  `Real.rpow_le_rpow` with exponent `1/9`, `(x^9)^{1/9} = x` (`Real.pow_rpow_inv_natCast`).
* `ML`: `cf_muHat_closed 201`, `κ = 6/5`; from `(ML 2^100 · 5 · 2010)² 201³ ≤ (CL · 6 · 2013)²` and `CL ≤ cfCmu 2^300`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private lemma cfmb_parts :
    cfMu1p * 2 ^ 200 ≤ cfMUList.getD 1 0 * cfMu1q ∧
    (∀ i, i < 8 →
      cfMu1p ^ (10 - (i + 2)) * (cfMUList.getD 10 0) ^ (i + 1) * 2 ^ (200 * (10 - (i + 2))) ≤
        (cfMUList.getD (i + 2) 0) ^ 9 * cfMu1q ^ (10 - (i + 2))) ∧
    (∀ i, i < 192 →
      (cfCU * cfKn (i + 10) * (10 * (i + 10) + 3)) ^ 2 * 2 ^ 400 ≤
        (cfMUList.getD (i + 10) 0 * 2 ^ 300 * cfKd (i + 10) * 10 * (i + 10)) ^ 2 * (i + 10) ^ 3) ∧
    (cfML * 2 ^ 100 * 5 * 2010) ^ 2 * 201 ^ 3 ≤ (cfCL * 6 * 2013) ^ 2 := by
  have h := cfKerMu
  unfold cfMuAll at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq, Nat.mul_eq,
    Nat.pow_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, ?_, ?_, h4⟩
  · intro i hi
    have := h2 i hi
    simpa [Nat.ble_eq] using this
  · intro i hi
    have := h3 i hi
    simpa [Nat.ble_eq] using this

private lemma cfmb_Cmu_le : cfCmu ≤ (cfCU : ℝ) / 2 ^ 300 := by
  have := (cf_Cmu_bounds).2
  unfold cfCmu Tspan tauSD fHi fLo
  unfold cfCU
  norm_num at this ⊢
  linarith

private lemma cfmb_Cmu_ge : (cfCL : ℝ) / 2 ^ 300 ≤ cfCmu := by
  have := (cf_Cmu_bounds).1
  unfold cfCmu Tspan tauSD fHi fLo
  unfold cfCL
  norm_num at this ⊢
  linarith

private lemma cfmb_kappa (m : ℕ) : (0 : ℝ) < (cfKn m : ℝ) / cfKd m := by
  rw [← cf_kap_eq m]; exact kapW_pos m

private lemma cfmb_kd (m : ℕ) : (0 : ℝ) < cfKd m := by
  have h := cfmb_kappa m
  by_contra hc
  have : (cfKd m : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
  rw [this, div_zero] at h
  exact lt_irrefl 0 h

private lemma cfmb_kn (m : ℕ) : (0 : ℝ) < cfKn m := by
  have h := cfmb_kappa m
  have hd := cfmb_kd m
  exact (div_pos_iff_of_pos_right hd).1 h

private lemma cfmb_mono {C C' A B : ℝ} (h : C ≤ C') (hA : 0 ≤ A) (hB : 0 ≤ B) : C * A * B ≤ C' * A * B :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hA) hB

/-- abstract core, real scale `t` -/
private lemma cfmb_core1 (t CU MU kn kd m x : ℝ) (ht : 0 < t) (hCU : 0 ≤ CU) (hMU : 0 ≤ MU)
    (hkn : 0 < kn) (hkd : 0 < kd) (hm : 0 < m) (hx : 0 < x) (hx2 : x ^ 2 = m ^ 3)
    (hk : (CU * kn * (10 * m + 3)) ^ 2 * t ^ 4 ≤ (MU * t ^ 3 * kd * 10 * m) ^ 2 * m ^ 3) :
    CU / t ^ 3 * (kn / kd) * (1 + 3 / (10 * m)) ≤ MU / t ^ 2 * x := by
  have e : CU / t ^ 3 * (kn / kd) * (1 + 3 / (10 * m)) = CU * kn * (10 * m + 3) / (t ^ 3 * kd * (10 * m)) := by
    field_simp
  rw [e]
  have h0 : (0 : ℝ) ≤ MU / t ^ 2 * x := by positivity
  apply le_of_sq_le_sq _ h0
  have e2 : (MU / t ^ 2 * x) ^ 2 = MU ^ 2 * m ^ 3 / (t ^ 2) ^ 2 := by
    rw [mul_pow, hx2, div_pow]; ring
  rw [e2, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hk]

private lemma cfmb_core2 (P Q M10 M : ℕ) (a b : ℕ) (hab : a + b = 9) (hQ : 0 < Q)
    (hk : P ^ a * M10 ^ b * 2 ^ (200 * a) ≤ M ^ 9 * Q ^ a) :
    ((P : ℝ) / Q) ^ a * ((M10 : ℝ) / 2 ^ 200) ^ b ≤ ((M : ℝ) / 2 ^ 200) ^ 9 := by
  have hkR : ((P : ℝ)) ^ a * (M10 : ℝ) ^ b * 2 ^ (200 * a) ≤ (M : ℝ) ^ 9 * (Q : ℝ) ^ a := by
    exact_mod_cast hk
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e1 : ((2 : ℝ) ^ 200) ^ 9 = (2 : ℝ) ^ (200 * a) * ((2 : ℝ) ^ 200) ^ b := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  rw [div_pow, div_pow, div_pow, div_mul_div_comm, e1, div_le_div_iff₀ (by positivity) (by positivity)]
  have hb0 : (0 : ℝ) < ((2 : ℝ) ^ 200) ^ b := by positivity
  have := mul_le_mul_of_nonneg_right hkR hb0.le
  generalize ((2 : ℝ) ^ 200) ^ b = T at *
  generalize (2 : ℝ) ^ (200 * a) = S at *
  clear hk hQ
  clear e1
  nlinarith [this]

private lemma cfmb_core3 (ML CL : ℕ) (x : ℝ) (hx : 0 < x) (hx2 : x ^ 2 = 201 ^ 3)
    (h : (ML * 2 ^ 100 * 5 * 2010) ^ 2 * 201 ^ 3 ≤ (CL * 6 * 2013) ^ 2) :
    (ML : ℝ) / 2 ^ 200 * x ≤ (CL : ℝ) / 2 ^ 300 * (6 / 5) * (1 + 3 / (10 * 201)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 ^ 100 := ⟨_, rfl⟩
  have hR : ((ML : ℝ) * t * 5 * 2010) ^ 2 * 201 ^ 3 ≤ ((CL : ℝ) * 6 * 2013) ^ 2 := by
    rw [ht]; exact_mod_cast h
  have htpos : 0 < t := by rw [ht]; positivity
  have h2 : (2 : ℝ) ^ 200 = t ^ 2 := by rw [ht, ← pow_mul]
  have h3 : (2 : ℝ) ^ 300 = t ^ 3 := by rw [ht, ← pow_mul]
  rw [h2, h3]
  have e : (CL : ℝ) / t ^ 3 * (6 / 5) * (1 + 3 / (10 * 201)) = (CL * 6 * 2013) / (t ^ 3 * 5 * 2010) := by
    field_simp; ring
  rw [e]
  have h0 : (0 : ℝ) ≤ (CL * 6 * 2013) / (t ^ 3 * 5 * 2010) := by positivity
  apply le_of_sq_le_sq _ h0
  have e2 : ((ML : ℝ) / t ^ 2 * x) ^ 2 = (ML : ℝ) ^ 2 * 201 ^ 3 / (t ^ 2) ^ 2 := by
    rw [mul_pow, hx2, div_pow]; ring
  rw [e2, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hR (pow_nonneg htpos.le 4)
  clear h
  nlinarith [this]

private lemma cfmb_big (m : ℕ) (h10 : 10 ≤ m) (h201 : m ≤ 201) :
    muHat m ≤ ((cfMUList.getD m 0 : ℕ) : ℝ) / 2 ^ 200 := by
  obtain ⟨-, -, h3, -⟩ := cfmb_parts
  have hk := h3 (m - 10) (by omega)
  have e : m - 10 + 10 = m := by omega
  rw [e] at hk
  rw [cf_muHat_closed m h10]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm32 : (0 : ℝ) < (m : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hmpos _
  have hsq : ((m : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (m : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]; norm_num
  have hkap := cfmb_kappa m
  have hCle := cfmb_Cmu_le
  have hCpos := cfCmu_pos
  have hkn : (0 : ℝ) < cfKn m := cfmb_kn m
  have hkd : (0 : ℝ) < cfKd m := cfmb_kd m
  have hkR : (((cfCU * cfKn m * (10 * m + 3)) ^ 2 * 2 ^ 400 : ℕ) : ℝ) ≤
      (((cfMUList.getD m 0 * 2 ^ 300 * cfKd m * 10 * m) ^ 2 * m ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hk
  push_cast at hkR
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 ^ 100 := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; positivity
  have h2 : (2 : ℝ) ^ 200 = t ^ 2 := by rw [ht, ← pow_mul]
  have h3' : (2 : ℝ) ^ 300 = t ^ 3 := by rw [ht, ← pow_mul]
  have h4' : (2 : ℝ) ^ 400 = t ^ 4 := by rw [ht, ← pow_mul]
  rw [h3', h4'] at hkR
  have core := cfmb_core1 t cfCU (cfMUList.getD m 0) (cfKn m) (cfKd m) m _ htpos (by positivity)
    (by positivity) hkn hkd hmpos hm32 hsq hkR
  rw [h2]
  have step1 : cfCmu * ((cfKn m : ℝ) / cfKd m) * (1 + 3 / (10 * (m : ℝ))) / (m : ℝ) ^ ((3 : ℝ) / 2) ≤
      ((cfCU : ℝ) / t ^ 3 * ((cfKn m : ℝ) / cfKd m) * (1 + 3 / (10 * (m : ℝ)))) / (m : ℝ) ^ ((3 : ℝ) / 2) := by
    apply div_le_div_of_nonneg_right _ hm32.le
    rw [← h3']
    exact cfmb_mono hCle hkap.le (by positivity)
  refine step1.trans ?_
  rw [div_le_iff₀ hm32]
  exact core

theorem cf_muHat_le (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 201) :
    muHat m ≤ ((cfMUList.getD m 0 : ℕ) : ℝ) / 2 ^ 200 := by
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨hp1, -, -, -⟩ := cfmb_parts
    rw [cf_muHat_one]
    have hq : (0 : ℝ) < cfMu1q := by unfold cfMu1q; norm_num
    rw [div_le_div_iff₀ hq (by positivity)]
    exact_mod_cast hp1
  by_cases hm10 : 10 ≤ m
  · exact cfmb_big m hm10 h2
  have hm2' : 2 ≤ m := by omega
  have hm9' : m ≤ 9 := by omega
  have e : m - 2 + 2 = m := by omega
  have hbm : m - 2 + 1 = m - 1 := by omega
  have hab : (10 - m) + (m - 1) = 9 := by omega
  have hlt : m - 2 < 8 := by omega
  have hae : ((10 - m : ℕ) : ℝ) = 10 - m := by push_cast [Nat.cast_sub (by omega : m ≤ 10)]; ring
  have hbe : ((m - 1 : ℕ) : ℝ) = m - 1 := by push_cast [Nat.cast_sub h1]; ring
  obtain ⟨-, hp2, -, -⟩ := cfmb_parts
  have h10 := cfmb_big 10 le_rfl (by norm_num)
  have hq : 0 < cfMu1q := by unfold cfMu1q; norm_num
  have hmu1 : 0 < mu1B := by unfold mu1B Tspan fHi fLo; norm_num
  have hmu1e : mu1B = (cfMu1p : ℝ) / cfMu1q := by
    have h1 : muHat 1 = mu1B := by unfold muHat; simp
    exact h1.symm.trans cf_muHat_one
  refine le_of_eq_of_le (cf_muHat_small m hm2' hm9') ?_
  have hk := hp2 (m - 2) hlt
  rw [e, hbm] at hk
  have core := cfmb_core2 cfMu1p cfMu1q (cfMUList.getD 10 0) (cfMUList.getD m 0) (10 - m) (m - 1) hab hq hk
  have hpos10 := cf_muHat_pos 10
  set u : ℝ := mu1B ^ ((10 - (m : ℝ)) / 9) * muHat 10 ^ (((m : ℝ) - 1) / 9) with hu
  have hunn : 0 ≤ u := by positivity
  have hpw : ∀ (x : ℝ), 0 < x → ∀ k : ℕ, (x ^ ((k : ℝ) / 9)) ^ 9 = x ^ k := by
    intro x hx k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have : (k : ℝ) / 9 * ((9 : ℕ) : ℝ) = (k : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hu9 : u ^ 9 = mu1B ^ (10 - m) * muHat 10 ^ (m - 1) := by
    rw [hu, mul_pow, ← hae, ← hbe, hpw _ hmu1, hpw _ hpos10]
  have hineq : u ^ 9 ≤ (((cfMUList.getD m 0 : ℕ) : ℝ) / 2 ^ 200) ^ 9 := by
    rw [hu9]
    calc mu1B ^ (10 - m) * muHat 10 ^ (m - 1)
        ≤ mu1B ^ (10 - m) * (((cfMUList.getD 10 0 : ℕ) : ℝ) / 2 ^ 200) ^ (m - 1) := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos10.le h10 _) (by positivity)
      _ ≤ _ := by rw [hmu1e]; exact core
  exact (pow_le_pow_iff_left₀ hunn (by positivity) (by norm_num)).1 hineq

theorem cf_muHat201_ge : ((cfML : ℕ) : ℝ) / 2 ^ 200 ≤ muHat 201 := by
  obtain ⟨-, -, -, h4⟩ := cfmb_parts
  rw [cf_muHat_closed 201 (by norm_num)]
  have hkn : cfKn 201 = 6 := by simp [cfKn]
  have hkd : cfKd 201 = 5 := by simp [cfKd]
  rw [hkn, hkd]
  have hCge := cfmb_Cmu_ge
  have hm32 : (0 : ℝ) < (201 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : ((201 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (201 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have core := cfmb_core3 cfML cfCL _ hm32 hsq h4
  push_cast
  have step : (cfCL : ℝ) / 2 ^ 300 * (6 / 5) * (1 + 3 / (10 * 201)) / (201 : ℝ) ^ ((3 : ℝ) / 2) ≤
      cfCmu * (6 / 5) * (1 + 3 / (10 * 201)) / (201 : ℝ) ^ ((3 : ℝ) / 2) := by
    apply div_le_div_of_nonneg_right _ hm32.le
    exact cfmb_mono hCge (by norm_num) (by norm_num)
  refine le_trans ?_ step
  rw [le_div_iff₀ hm32]
  exact core

end GwPaper.Cr
