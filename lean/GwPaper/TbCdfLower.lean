-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbCdfMeas
import GwPaper.TbCdfAlg
import GwPaper.TbCap
import GwPaper.TbBall
import GwPaper.TbBoxCell
import GwPaper.TbCovRad

/-!
# Tb package `TbCdfLower`: the certified offset CDF lower bound `bccCdfLb`

Statements:
* `tb_cellUnif_apply`: `cellUnif volume F S = 4⁻¹ · vol (F ∩ S)` for a measurable fundamental cell `F`, measurable `S`;
* `tb_bccCdfLb_of_neg`: `bccCdfLb t = 0` for `t < 0`;
* `tb_capVol_nonneg`: `0 ≤ capVol ρ d` for `0 ≤ ρ`, `0 ≤ d`;
* `tb_vol_inter_ge`: for `t ≥ 0`, `ρ = √(5t/4)`: `ofReal (4π/3 ρ³ - 6 capVol ρ 1 - 8 capVol ρ (√3/2)) ≤ vol (F ∩ tbBall ρ)`;
* `tb_cdf_lb_aux` (= `tb_cdf_lower` of `TbMain`): `ofReal (bccCdfLb t) ≤ cellUnif volume F {x | sqn x ≤ 5/4 · t}`.

Proof plan.
1. `tb_cellUnif_apply`: `unfold GwReach.cellUnif`; `Measure.smul_apply`, `smul_eq_mul`, `Measure.restrict_apply hS`,
   `tb_vol_fund F hF hFm`, `Set.inter_comm`.
2. `tb_bccCdfLb_of_neg`: `unfold bccCdfLb`; `if_neg (by linarith)`, `max_eq_right ht.le`, `Real.sqrt_zero`;
   `capVol 0 d = 0` for `d > 0` (`max_eq_left`, the `h = 0`); `Real.sqrt_pos`, `div_pos`; `simp`.
3. `tb_capVol_nonneg`: `h := max 0 (ρ - d)` satisfies `0 ≤ h ≤ ρ` (`le_max_left`, `max_le`); so
   `3ρ - h ≥ 0`; `positivity`-style `mul_nonneg`/`div_nonneg` with `pi_pos.le`, `sq_nonneg`.
4. `tb_vol_inter_ge`: `ρ ≥ 0` (`Real.sqrt_nonneg`). From `tb_cdf_meas F hsup ρ`; bound the 14 cap terms with
   `tb_cap_le` (unit normals: `tb_sqN_unit`, `tb_hexN_unit`; distances `1 ≥ 0`, `√3/2 ≥ 0`; the sets match by
   `tb_ball_inter_half`), `Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_univ`
   (`Fintype.card (Fin 3 × Bool) = 6`, `Fintype.card (Fin 3 → Bool) = 8`: `simp`/`rfl`/`decide`), `nsmul_eq_mul`.
   `vol (tbBall ρ) = ofReal (4π/3 ρ³)` is `tb_vol_ball3 ρ hρ` (`tbBall ρ` unfolds to `{x | sqn x ≤ ρ ^ 2}`).
   With `e := 6 capVol ρ 1 + 8 capVol ρ (√3/2) ≥ 0` (3): `ofReal (a - e) = ofReal a - ofReal e`
   (`ENNReal.ofReal_sub _ he`) and `tsub_le_iff_right` turns the goal into `ofReal a ≤ vol (F ∩ B) + ofReal e`;
   `ofReal e = 6 ofReal(..) + 8 ofReal(..)` by `ENNReal.ofReal_add`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`
   (or `ENNReal.ofReal_ofNat`); `calc` with `add_assoc`.
5. `tb_cdf_lb_aux`: three cases.
   * `t < 0`: `tb_bccCdfLb_of_neg`, `ENNReal.ofReal_zero`, `zero_le`.
   * `1 ≤ t`: `bccCdfLb t = 1` (`if_pos`); `F ⊆ {x | sqn x ≤ 5/4 t}` (`tb_cov_rad x (hsub hx)` and `5/4 ≤ 5/4 t`), so by 1
     the value is `4⁻¹ · vol F = 4⁻¹ · 4 = 1` (`Set.inter_eq_left.2`, `tb_vol_fund`, `ENNReal.inv_mul_cancel`).
     Measurability of `{x | sqn x ≤ c}`: `measurableSet_le (by fun_prop) measurable_const` (or `isClosed_le`).
   * `0 ≤ t < 1`: `ρ = √(5/4 t)`, `ρ² = 5/4 t` (`Real.sq_sqrt`), so `{x | sqn x ≤ 5/4 t} = tbBall ρ`. By 1 and 4:
     `4⁻¹ · ofReal (a - e) ≤` the right side, and `4⁻¹ · ofReal y = ofReal (y / 4)` (`ENNReal.ofReal_div_of_pos`,
     `ENNReal.ofReal_ofNat`, `div_eq_inv_mul`). By `tb_cdf_alg t ht0` the normalised expression `X` inside `bccCdfLb`
     equals `(a - e)/4`; `bccCdfLb t = max 0 (min 1 X)` (`if_neg`). Finish with
     `ofReal (max 0 (min 1 X)) ≤ ofReal X`: `max 0 (min 1 X) ≤ max 0 X` (`max_le_max le_rfl (min_le_right _ _)`)
     and `ENNReal.ofReal (max 0 X) = ENNReal.ofReal X` (if `X ≤ 0` both are `0`: `ENNReal.ofReal_of_nonpos`;
     else `max_eq_right`). Note the summand order in `tb_cdf_alg`
     (`- 6 capVol ρ 1 - 8 capVol ρ (√3/2)`) vs. `bccCdfLb` (`- 8 capVol (hex) - 6 capVol (square)`), handled by
     `tb_cdf_alg` itself.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_cellUnif_apply (F : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F)
    (S : Set (Fin 3 → ℝ)) (hS : MeasurableSet S) :
    GwReach.cellUnif volume F S = 4⁻¹ * volume (F ∩ S) := by
  unfold GwReach.cellUnif
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, tb_vol_fund F hF hFm, Set.inter_comm]

theorem tb_bccCdfLb_of_neg (t : ℝ) (ht : t < 0) : bccCdfLb t = 0 := by
  unfold bccCdfLb
  rw [if_neg (by linarith), max_eq_right ht.le, Real.sqrt_zero]
  have h1 : capVol 0 (Real.sqrt (3 / 5)) = 0 := by
    have : 0 < Real.sqrt (3 / 5) := Real.sqrt_pos.mpr (by norm_num)
    unfold capVol
    rw [show max 0 (0 - Real.sqrt (3 / 5)) = 0 from max_eq_left (by linarith)]
    simp
  have h2 : capVol 0 (2 / Real.sqrt 5) = 0 := by
    have : 0 < 2 / Real.sqrt 5 := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    unfold capVol
    rw [show max 0 (0 - 2 / Real.sqrt 5) = 0 from max_eq_left (by linarith)]
    simp
  rw [h1, h2]
  simp

theorem tb_capVol_nonneg (ρ d : ℝ) (hρ : 0 ≤ ρ) (hd : 0 ≤ d) : 0 ≤ capVol ρ d := by
  unfold capVol
  have h0 : 0 ≤ max 0 (ρ - d) := le_max_left _ _
  have h1 : max 0 (ρ - d) ≤ ρ := max_le hρ (by linarith)
  have h2 : 0 ≤ 3 * ρ - max 0 (ρ - d) := by linarith
  have := Real.pi_pos.le
  positivity

theorem tb_vol_inter_ge (F : Set (Fin 3 → ℝ)) (hsup : truncOctOpen ⊆ F) (t : ℝ) (ht0 : 0 ≤ t) :
    ENNReal.ofReal (4 * π / 3 * Real.sqrt (5 / 4 * t) ^ 3 - 6 * capVol (Real.sqrt (5 / 4 * t)) 1
        - 8 * capVol (Real.sqrt (5 / 4 * t)) (Real.sqrt 3 / 2)) ≤
      volume (F ∩ tbBall (Real.sqrt (5 / 4 * t))) := by
  set ρ := Real.sqrt (5 / 4 * t) with hρdef
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have h3 : (0:ℝ) ≤ Real.sqrt 3 / 2 := by positivity
  have hm := tb_cdf_meas F hsup ρ
  have hsq : ∀ p : Fin 3 × Bool, volume (tbBall ρ ∩ tbHalf (tbSqN p) 1) ≤ ENNReal.ofReal (capVol ρ 1) := by
    intro p
    rw [tb_ball_inter_half]
    exact tb_cap_le _ (tb_sqN_unit p) ρ 1 hρ zero_le_one
  have hhx : ∀ σ : Fin 3 → Bool, volume (tbBall ρ ∩ tbHalf (tbHexN σ) (Real.sqrt 3 / 2)) ≤
      ENNReal.ofReal (capVol ρ (Real.sqrt 3 / 2)) := by
    intro σ
    rw [tb_ball_inter_half]
    exact tb_cap_le _ (tb_hexN_unit σ) ρ _ hρ h3
  have s1 : ∑ p : Fin 3 × Bool, volume (tbBall ρ ∩ tbHalf (tbSqN p) 1) ≤
      6 * ENNReal.ofReal (capVol ρ 1) := by
    calc _ ≤ ∑ _p : Fin 3 × Bool, ENNReal.ofReal (capVol ρ 1) := Finset.sum_le_sum (fun p _ => hsq p)
      _ = 6 * ENNReal.ofReal (capVol ρ 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp
  have s2 : ∑ σ : Fin 3 → Bool, volume (tbBall ρ ∩ tbHalf (tbHexN σ) (Real.sqrt 3 / 2)) ≤
      8 * ENNReal.ofReal (capVol ρ (Real.sqrt 3 / 2)) := by
    calc _ ≤ ∑ _σ : Fin 3 → Bool, ENNReal.ofReal (capVol ρ (Real.sqrt 3 / 2)) :=
          Finset.sum_le_sum (fun σ _ => hhx σ)
      _ = 8 * ENNReal.ofReal (capVol ρ (Real.sqrt 3 / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp
  have hball : volume (tbBall ρ) = ENNReal.ofReal (4 * π / 3 * ρ ^ 3) := tb_vol_ball3 ρ hρ
  have c1 := tb_capVol_nonneg ρ 1 hρ zero_le_one
  have c2 := tb_capVol_nonneg ρ _ hρ h3
  set a := 4 * π / 3 * ρ ^ 3 with ha
  have he : 0 ≤ 6 * capVol ρ 1 + 8 * capVol ρ (Real.sqrt 3 / 2) := by positivity
  have hsub : a - 6 * capVol ρ 1 - 8 * capVol ρ (Real.sqrt 3 / 2) =
      a - (6 * capVol ρ 1 + 8 * capVol ρ (Real.sqrt 3 / 2)) := by ring
  rw [hsub, ENNReal.ofReal_sub _ he, tsub_le_iff_right]
  have hE : ENNReal.ofReal (6 * capVol ρ 1 + 8 * capVol ρ (Real.sqrt 3 / 2)) =
      6 * ENNReal.ofReal (capVol ρ 1) + 8 * ENNReal.ofReal (capVol ρ (Real.sqrt 3 / 2)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [hE, ← hball]
  calc volume (tbBall ρ) ≤ _ := hm
    _ ≤ volume (F ∩ tbBall ρ) + (6 * ENNReal.ofReal (capVol ρ 1) +
          8 * ENNReal.ofReal (capVol ρ (Real.sqrt 3 / 2))) := by
        rw [← add_assoc]; gcongr

theorem tb_cdf_lb_aux (F : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F)
    (hsub : F ⊆ truncOct) (hsup : truncOctOpen ⊆ F) (t : ℝ) :
    ENNReal.ofReal (bccCdfLb t) ≤ GwReach.cellUnif volume F {x | sqn x ≤ 5 / 4 * t} := by
  have hmeas : MeasurableSet {x : Fin 3 → ℝ | sqn x ≤ 5 / 4 * t} := by
    unfold sqn
    exact measurableSet_le (by fun_prop) measurable_const
  rw [tb_cellUnif_apply F hF hFm _ hmeas]
  rcases lt_or_ge t 0 with ht | ht
  · rw [tb_bccCdfLb_of_neg t ht, ENNReal.ofReal_zero]; exact zero_le
  rcases le_or_gt 1 t with h1 | h1
  · have : bccCdfLb t = 1 := by unfold bccCdfLb; rw [if_pos h1]
    rw [this, ENNReal.ofReal_one]
    have hsub' : F ⊆ {x | sqn x ≤ 5 / 4 * t} := fun x hx => by
      have := tb_cov_rad x (hsub hx)
      show sqn x ≤ 5 / 4 * t
      linarith
    rw [Set.inter_eq_left.2 hsub', tb_vol_fund F hF hFm]
    exact (ENNReal.inv_mul_cancel (by norm_num) (by norm_num)).ge
  · have hρ2 : Real.sqrt (5 / 4 * t) ^ 2 = 5 / 4 * t := Real.sq_sqrt (by linarith)
    have hset : {x : Fin 3 → ℝ | sqn x ≤ 5 / 4 * t} = tbBall (Real.sqrt (5 / 4 * t)) := by
      unfold tbBall; rw [hρ2]
    rw [hset]
    have hv := tb_vol_inter_ge F hsup t ht
    have halg := tb_cdf_alg t ht
    set X := (4 * π / 3 * Real.sqrt (max t 0) ^ 3 - 8 * capVol (Real.sqrt (max t 0)) (Real.sqrt (3 / 5))
        - 6 * capVol (Real.sqrt (max t 0)) (2 / Real.sqrt 5)) / (32 / (5 * Real.sqrt 5)) with hX
    have hb : bccCdfLb t = max 0 (min 1 X) := by
      unfold bccCdfLb; rw [if_neg (by linarith)]
    have hle : ENNReal.ofReal (bccCdfLb t) ≤ ENNReal.ofReal X := by
      rw [hb]
      calc ENNReal.ofReal (max 0 (min 1 X)) ≤ ENNReal.ofReal (max 0 X) :=
            ENNReal.ofReal_le_ofReal (max_le_max le_rfl (min_le_right _ _))
        _ = ENNReal.ofReal X := by
            rcases le_or_gt X 0 with h | h
            · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
            · rw [max_eq_right h.le]
    refine hle.trans ?_
    rw [← halg, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4), ENNReal.ofReal_ofNat,
      ENNReal.div_eq_inv_mul]
    exact mul_le_mul_right hv _

end GwPaper.Ct
