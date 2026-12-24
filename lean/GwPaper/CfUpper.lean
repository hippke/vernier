-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfWeights
import GwPaper.CfTruncMean
import GwPaper.CfTruncSecond
import GwPaper.CfTruncChaos
import GwPaper.CfLagSound
import GwPaper.CfE2Sound
import GwPaper.CfVSSound
import GwPaper.CfFinalSound
import GwPaper.CfVarRed
import GwPaper.CfKerA0
import GwPaper.CfKerE2
import GwPaper.CfKerVS0
import GwPaper.CfKerVS1
import GwPaper.CfKerVS2
import GwPaper.CfKerFinal
import GwPaper.CfNumExp65
import GwPaper.CfMuBounds
import GwPaper.CfMuAnti

/-!
# CfUpper: assembly of the capped bound at `D = 143`

`capBound 0.01 (radMean h) (varBound h 200 muHat) < 0.9` for `h = htr 130 cfWhat 100` (mirror value 0.898440).

## Plan
Let `ε = exp(-65)`, `εl = cfEXlo/2^160 ≤ ε ≤ εh = cfEXhi/2^160` (`cf_exp65_bounds`, `norm_num [cfEXlo, cfEXhi]`).
Apply `cfFinal_sound cfKerFinal` with `E = radMean h`, `V = varBound h 200 muHat`:
* `hE`: `cf_radMean_eq`; `cfA0lo ≤ (cfAList cfWList 1).getD 0 .1` (from `cfKerA0`: `cfAList cfWList 1 = [cfDot cfWList
  (cfSTab.drop 1) 0 1]` by `rfl`) `≤ cfPp 0 2^320` (`cfAList_sound 1 0`), times `εl ≤ ε` (both factors `≥ 0`).
* `hV`: `cf_varBound_eq`; split `Finset.Icc 1 200 = Ioc 0 100 ∪ Ioc 100 150 ∪ Ioc 150 200` (`Finset.sum_Ioc_consecutive`);
  for each range apply `cfVSR_sound` with `x_m = chaosCoef h m (μ_m - μ_201) 2^1160 / εh²`:
  `x_m ≥ 0` (`cf_muHat_anti_aux`, `chaosCoef ≥ 0`), and `x_m ≤ QQ_m (MU_m - ML)/(m+1)` from `cf_chaos_eq`,
  `ε ≤ εh`, `cfQQ_sound K m` (`K = 101, 151, 201`), `cf_muHat_le m`, `cf_muHat201_ge`; then `cfKerVS0..2`.
  Rest: `radSecond h - radMean h² ≤ εh cfE2N/2^544 - (εl A0lo/2^320)²` (`cf_radSecond_eq`, `cfE2_sound`, `cfKerE2`,
  `hE` squared, `radMean ≥ 0`), times `muHat 201 ≤ MU_201/2^200` (the factor is `≥ 0` by the first conjunct of
  `cfKerFinal`, i.e. `cfFinal_sound`'s hypothesis form) and `muHat 201 > 0`.
Collect with `field_simp`/`linarith`; all scales are powers of two (`cfsS = 2^256`: `norm_num [cfsS]`).
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

/-- Abstract real-number step of one chaos term. -/
private lemma cfu_abs (T Z eh e P Q Mu Ml d c : ℝ) (hT : 0 < T) (hZ : 0 < Z) (heh : 0 < eh) (he : 0 ≤ e)
    (hee : e ≤ eh / T) (hP : (P * T ^ 2) ^ 2 ≤ Q) (hd0 : 0 ≤ d) (hd : d ≤ (Mu - Ml) / Z) (hc : 0 < c) :
    0 ≤ (e * P) ^ 2 / c * d * (T ^ 2 * T ^ 4 * Z) / eh ^ 2 ∧
      (e * P) ^ 2 / c * d * (T ^ 2 * T ^ 4 * Z) / eh ^ 2 ≤ Q * (Mu - Ml) / c := by
  have hdZ : d * Z ≤ Mu - Ml := by
    rw [le_div_iff₀ hZ] at hd; exact hd
  have hMl : 0 ≤ Mu - Ml := le_trans (by positivity) hdZ
  constructor
  · positivity
  · have he2 : (e * T) ^ 2 ≤ eh ^ 2 := by
      have : e * T ≤ eh := by rwa [le_div_iff₀ hT] at hee
      exact pow_le_pow_left₀ (by positivity) this 2
    have h1 : (e * P) ^ 2 * T ^ 2 ≤ eh ^ 2 * P ^ 2 := by
      have : (e * P) ^ 2 * T ^ 2 = (e * T) ^ 2 * P ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right he2 (sq_nonneg P)
    have h2 : (e * P) ^ 2 / c * d * (T ^ 2 * T ^ 4 * Z) / eh ^ 2 = ((e * P) ^ 2 * T ^ 2) * (d * Z) * T ^ 4 / (c * eh ^ 2) := by
      field_simp
    rw [h2, div_le_div_iff₀ (by positivity) hc]
    have h3 : ((e * P) ^ 2 * T ^ 2) * (d * Z) ≤ (eh ^ 2 * P ^ 2) * (Mu - Ml) :=
      mul_le_mul h1 hdZ (by positivity) (by positivity)
    have h4 : (eh ^ 2 * P ^ 2) * (Mu - Ml) * T ^ 4 ≤ eh ^ 2 * Q * (Mu - Ml) := by
      have : (eh ^ 2 * P ^ 2) * (Mu - Ml) * T ^ 4 = eh ^ 2 * (P * T ^ 2) ^ 2 * (Mu - Ml) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hP (sq_nonneg eh)
      nlinarith
    calc ((e * P) ^ 2 * T ^ 2) * (d * Z) * T ^ 4 * c ≤ (eh ^ 2 * P ^ 2) * (Mu - Ml) * T ^ 4 * c :=
          by gcongr
      _ ≤ eh ^ 2 * Q * (Mu - Ml) * c := by gcongr
      _ = Q * (Mu - Ml) * (c * eh ^ 2) := by ring

private lemma cfu_sS : (cfsS : ℝ) = 2 ^ 256 := by
  rw [show cfsS = 2 ^ 256 from rfl, Nat.cast_pow, Nat.cast_ofNat]

private lemma cfu_exp_hi : Real.exp (-65) ≤ (cfEXhi : ℝ) / 2 ^ 160 := by
  have := (cf_exp65_bounds).2
  have e : (cfEXhi : ℝ) = 86229928492438776903 := by norm_num [cfEXhi]
  rw [e]; exact this

private lemma cfu_exp_lo : (cfEXlo : ℝ) / 2 ^ 160 ≤ Real.exp (-65) := by
  have := (cf_exp65_bounds).1
  have e : (cfEXlo : ℝ) = 86229911246454803013 := by norm_num [cfEXlo]
  rw [e]; exact this

private lemma cfu_chunk (K m0 n V : ℕ) (hK : K ≤ 201) (hn : m0 + n < K) (_hm0 : m0 + n ≤ 200)
    (hker : Nat.ble (cfVSR (cfUTab cfWList K) cfMUList cfML m0 n) V = true) :
    ∑ m ∈ Finset.Ioc m0 (m0 + n), chaosCoef (htr 130 cfWhat 100) m * (muHat m - muHat 201) ≤
      (cfEXhi : ℝ) ^ 2 * (V : ℝ) / 2 ^ 1160 := by
  have hehpos : (0 : ℝ) < cfEXhi := by norm_num [cfEXhi]
  set x : ℕ → ℝ := fun m => chaosCoef (htr 130 cfWhat 100) m * (muHat m - muHat 201) * 2 ^ 1160 /
    (cfEXhi : ℝ) ^ 2 with hx
  have hpt : ∀ m ∈ Finset.Ioc m0 (m0 + n), 0 ≤ x m ∧
      x m ≤ (cfQQ (cfUTab cfWList K) m : ℝ) * (((cfMUList.getD m 0 : ℕ) : ℝ) - (cfML : ℝ)) / ((m : ℝ) + 1) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hmK : m < K := by omega
    have hm200 : m ≤ 200 := by omega
    have hm1 : 1 ≤ m := by omega
    have hQ := cfQQ_sound K m hK hmK
    have hle := cf_muHat_le m hm1 (by omega)
    have hge := cf_muHat201_ge
    have hanti := cf_muHat_anti_aux m (Finset.mem_Icc.2 ⟨hm1, hm200⟩)
    have hS := cfu_sS
    have hQ' : (cfProjR m * (2 ^ 160) ^ 2) ^ 2 ≤ (cfQQ (cfUTab cfWList K) m : ℝ) := by
      have : cfProjR m * 2 ^ 64 * (cfsS : ℝ) = cfProjR m * (2 ^ 160) ^ 2 := by
        rw [hS, mul_assoc, ← pow_add, ← pow_mul]
      rw [this] at hQ; exact hQ
    have hcm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have key := cfu_abs (2 ^ 160) (2 ^ 200) (cfEXhi : ℝ) (Real.exp (-65)) (cfProjR m)
      (cfQQ (cfUTab cfWList K) m : ℝ) ((cfMUList.getD m 0 : ℕ) : ℝ) (cfML : ℝ) (muHat m - muHat 201)
      ((m : ℝ) + 1) (by positivity) (by positivity) hehpos (Real.exp_pos _).le cfu_exp_hi hQ'
      (by linarith) (by
        have : ((cfMUList.getD m 0 : ℕ) : ℝ) / 2 ^ 200 - (cfML : ℝ) / 2 ^ 200 =
          (((cfMUList.getD m 0 : ℕ) : ℝ) - (cfML : ℝ)) / 2 ^ 200 := by ring
        rw [← this]; linarith) hcm
    have e1 : (2 : ℝ) ^ 1160 = (2 ^ 160) ^ 2 * (2 ^ 160) ^ 4 * 2 ^ 200 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    simp only [hx, cf_chaos_eq m]
    rw [e1]
    exact key
  have hsum := cfVSR_sound (cfUTab cfWList K) cfMUList cfML m0 n x (fun m hm => (hpt m hm).1)
    (fun m hm => (hpt m hm).2)
  have hker' : (cfVSR (cfUTab cfWList K) cfMUList cfML m0 n : ℝ) ≤ (V : ℝ) := by
    exact_mod_cast Nat.ble_eq.mp hker
  have hxs : ∀ m, chaosCoef (htr 130 cfWhat 100) m * (muHat m - muHat 201) =
      x m * ((cfEXhi : ℝ) ^ 2 / 2 ^ 1160) := by
    intro m; simp only [hx]; field_simp
  simp only [hxs]
  rw [← Finset.sum_mul]
  calc (∑ m ∈ Finset.Ioc m0 (m0 + n), x m) * ((cfEXhi : ℝ) ^ 2 / 2 ^ 1160)
      ≤ (V : ℝ) * ((cfEXhi : ℝ) ^ 2 / 2 ^ 1160) :=
        mul_le_mul_of_nonneg_right (hsum.trans hker') (by positivity)
    _ = (cfEXhi : ℝ) ^ 2 * (V : ℝ) / 2 ^ 1160 := by ring

private lemma cfu_final_nonneg : cfEXlo ^ 2 * cfA0lo ^ 2 ≤ cfEXhi * cfE2N * 2 ^ 416 := by
  have h := cfKerFinal
  unfold cfFinal at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Nat.sub_eq] at h
  exact h.1.1

private lemma cfu_A0 : (cfA0lo : ℝ) ≤ cfPp 0 * 2 ^ 320 := by
  have hget : (cfAList cfWList 1).getD 0 (0, 0) = cfDot cfWList (cfSTab.drop 1) 0 1 := by
    unfold cfAList
    rw [List.getD_eq_getElem?_getD]
    simp
  have hs := cfAList_sound 1 0 (by norm_num) (by norm_num)
  rw [hget] at hs
  have hk : cfA0lo ≤ (cfDot cfWList (cfSTab.drop 1) 0 1).1 := Nat.ble_eq.mp cfKerA0
  have hk' : (cfA0lo : ℝ) ≤ ((cfDot cfWList (cfSTab.drop 1) 0 1).1 : ℝ) := by exact_mod_cast hk
  have := le_trans hk' hs.1
  rw [mul_assoc, cfu_sS, ← pow_add] at this
  exact this

theorem cf_upper :
    capBound (1 / 100) (radMean (htr 130 cfWhat 100)) (varBound (htr 130 cfWhat 100) 200 muHat) < 9 / 10 := by
  have hεl := cfu_exp_lo
  have hεh := cfu_exp_hi
  have hA := cfu_A0
  have hPp : (0 : ℝ) ≤ cfPp 0 := by
    have hA0 : (0 : ℝ) ≤ cfA0lo := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ cfPp 0 * 2 ^ 320 := le_trans hA0 hA
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hmean : (cfEXlo : ℝ) * cfA0lo / 2 ^ 480 ≤ radMean (htr 130 cfWhat 100) := by
    rw [cf_radMean_eq]
    have e : (cfEXlo : ℝ) * cfA0lo / 2 ^ 480 = ((cfEXlo : ℝ) / 2 ^ 160) * ((cfA0lo : ℝ) / 2 ^ 320) := by
      rw [show (2 : ℝ) ^ 480 = 2 ^ 160 * 2 ^ 320 by rw [← pow_add]]
      field_simp
    rw [e]
    have h2 : (cfA0lo : ℝ) / 2 ^ 320 ≤ cfPp 0 := by
      rw [div_le_iff₀ (by positivity)]; exact hA
    exact mul_le_mul hεl h2 (by positivity) (Real.exp_pos _).le
  refine cfFinal_sound cfKerFinal hmean ?_
  rw [cf_varBound_eq]
  -- chaos part
  have hIcc : Finset.Icc 1 200 = Finset.Ioc 0 200 := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsplit : ∑ m ∈ Finset.Icc 1 200, chaosCoef (htr 130 cfWhat 100) m * (muHat m - muHat 201) =
      ∑ m ∈ Finset.Ioc 0 (0 + 100), chaosCoef (htr 130 cfWhat 100) m * (muHat m - muHat 201) +
      ∑ m ∈ Finset.Ioc 100 (100 + 50), chaosCoef (htr 130 cfWhat 100) m * (muHat m - muHat 201) +
      ∑ m ∈ Finset.Ioc 150 (150 + 50), chaosCoef (htr 130 cfWhat 100) m * (muHat m - muHat 201) := by
    rw [hIcc, Finset.sum_Ioc_consecutive _ (by norm_num) (by norm_num),
      Finset.sum_Ioc_consecutive _ (by norm_num) (by norm_num)]
  have c0 := cfu_chunk 101 0 100 cfVS0 (by norm_num) (by norm_num) (by norm_num) cfKerVS0
  have c1 := cfu_chunk 151 100 50 cfVS1 (by norm_num) (by norm_num) (by norm_num) cfKerVS1
  have c2 := cfu_chunk 201 150 50 cfVS2 (by norm_num) (by norm_num) (by norm_num) cfKerVS2
  rw [hsplit]
  -- rest part
  have hE2 : cfE2R * 2 ^ 384 ≤ (cfE2N : ℝ) := by
    have h1 := cfE2_sound
    have h2 : (cfE2 cfWList cfWList 0 1 : ℝ) ≤ (cfE2N : ℝ) := by exact_mod_cast Nat.ble_eq.mp cfKerE2
    rw [mul_assoc, cfu_sS, ← pow_add] at h1
    exact le_trans h1 h2
  have hE2N : (0 : ℝ) ≤ cfE2N := Nat.cast_nonneg _
  have hsec : radSecond (htr 130 cfWhat 100) ≤ (cfEXhi : ℝ) * cfE2N / 2 ^ 544 := by
    rw [cf_radSecond_eq]
    have h1 : cfE2R ≤ (cfE2N : ℝ) / 2 ^ 384 := by
      rw [le_div_iff₀ (by positivity)]; exact hE2
    have e : (cfEXhi : ℝ) * cfE2N / 2 ^ 544 = ((cfEXhi : ℝ) / 2 ^ 160) * ((cfE2N : ℝ) / 2 ^ 384) := by
      rw [show (2 : ℝ) ^ 544 = 2 ^ 160 * 2 ^ 384 by rw [← pow_add]]
      field_simp
    rw [e]
    calc Real.exp (-65) * cfE2R ≤ Real.exp (-65) * ((cfE2N : ℝ) / 2 ^ 384) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ ((cfEXhi : ℝ) / 2 ^ 160) * ((cfE2N : ℝ) / 2 ^ 384) :=
          mul_le_mul_of_nonneg_right hεh (by positivity)
  have hEl0 : (0 : ℝ) ≤ (cfEXlo : ℝ) * cfA0lo / 2 ^ 480 := by positivity
  have hmean2 : ((cfEXlo : ℝ) * cfA0lo / 2 ^ 480) ^ 2 ≤ radMean (htr 130 cfWhat 100) ^ 2 :=
    pow_le_pow_left₀ hEl0 hmean 2
  have hmu0 : 0 < muHat 201 := cf_muHat_pos 201
  have hmu1 := cf_muHat_le 201 (by norm_num) le_rfl
  have hnn := cfu_final_nonneg
  have hnn' : (0 : ℝ) ≤ (cfEXhi : ℝ) * cfE2N * 2 ^ 416 - (cfEXlo : ℝ) ^ 2 * (cfA0lo : ℝ) ^ 2 := by
    have : ((cfEXlo ^ 2 * cfA0lo ^ 2 : ℕ) : ℝ) ≤ ((cfEXhi * cfE2N * 2 ^ 416 : ℕ) : ℝ) := by exact_mod_cast hnn
    push_cast at this
    linarith
  have hF : radSecond (htr 130 cfWhat 100) - radMean (htr 130 cfWhat 100) ^ 2 ≤
      ((cfEXhi : ℝ) * cfE2N * 2 ^ 416 - (cfEXlo : ℝ) ^ 2 * (cfA0lo : ℝ) ^ 2) / 2 ^ 960 := by
    have e : ((cfEXhi : ℝ) * cfE2N * 2 ^ 416 - (cfEXlo : ℝ) ^ 2 * (cfA0lo : ℝ) ^ 2) / 2 ^ 960 =
        (cfEXhi : ℝ) * cfE2N / 2 ^ 544 - ((cfEXlo : ℝ) * cfA0lo / 2 ^ 480) ^ 2 := by
      rw [show (2 : ℝ) ^ 960 = 2 ^ 544 * 2 ^ 416 by rw [← pow_add], div_pow,
        show ((2 : ℝ) ^ 480) ^ 2 = 2 ^ 544 * 2 ^ 416 by rw [← pow_mul, ← pow_add]]
      field_simp
    rw [e]; linarith
  have hrest : (radSecond (htr 130 cfWhat 100) - radMean (htr 130 cfWhat 100) ^ 2) * muHat 201 ≤
      ((cfEXhi : ℝ) * cfE2N * 2 ^ 416 - (cfEXlo : ℝ) ^ 2 * (cfA0lo : ℝ) ^ 2) * (cfMUList.getD 201 0 : ℕ) / 2 ^ 1160 := by
    calc (radSecond (htr 130 cfWhat 100) - radMean (htr 130 cfWhat 100) ^ 2) * muHat 201
        ≤ (((cfEXhi : ℝ) * cfE2N * 2 ^ 416 - (cfEXlo : ℝ) ^ 2 * (cfA0lo : ℝ) ^ 2) / 2 ^ 960) * muHat 201 :=
          mul_le_mul_of_nonneg_right hF hmu0.le
      _ ≤ (((cfEXhi : ℝ) * cfE2N * 2 ^ 416 - (cfEXlo : ℝ) ^ 2 * (cfA0lo : ℝ) ^ 2) / 2 ^ 960) *
            (((cfMUList.getD 201 0 : ℕ) : ℝ) / 2 ^ 200) :=
          mul_le_mul_of_nonneg_left hmu1 (by positivity)
      _ = _ := by
          rw [show (2 : ℝ) ^ 1160 = 2 ^ 960 * 2 ^ 200 by rw [← pow_add]]
          field_simp
  have e1160 : ((cfEXhi : ℝ) ^ 2 * ((cfVS0 + cfVS1 + cfVS2 : ℕ) : ℝ) +
      ((cfEXhi : ℝ) * cfE2N * 2 ^ 416 - (cfEXlo : ℝ) ^ 2 * (cfA0lo : ℝ) ^ 2) * (cfMUList.getD 201 0 : ℕ)) / 2 ^ 1160 =
      (cfEXhi : ℝ) ^ 2 * (cfVS0 : ℝ) / 2 ^ 1160 + (cfEXhi : ℝ) ^ 2 * (cfVS1 : ℝ) / 2 ^ 1160 +
      (cfEXhi : ℝ) ^ 2 * (cfVS2 : ℝ) / 2 ^ 1160 +
      ((cfEXhi : ℝ) * cfE2N * 2 ^ 416 - (cfEXlo : ℝ) ^ 2 * (cfA0lo : ℝ) ^ 2) * (cfMUList.getD 201 0 : ℕ) / 2 ^ 1160 := by
    push_cast; ring
  rw [e1160]
  linarith

end GwPaper.Cr
