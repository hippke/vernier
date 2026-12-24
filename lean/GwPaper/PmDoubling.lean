-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmSemiDet
import GwPaper.PmCN

/-!
# PmDoubling: template factors 64 and 8 per doubling, and the twelfth root

Source: paper Sect. 3.1. Templates per unit parameter volume of a stage with `N` segments of length `T`:
`K(T, N) = √det G_semi(NT, N) = c(N) π³ T⁶ N³/(360√105)` (Eq. cm with `L = NT`). Then
* doubling `T`: `K(2T, N) = 64 K(T, N)` (exact);
* doubling `N` (= `L/T`) at fixed `T`: `K(T, 2N) = 8 (c(2N)/c(N)) K(T, N)`, ratio `→ 8` (`= 2 · 4`; see `PmResol` for the split);
* sensitivity model `D² = κ T √N` (the coherent `D² ∝ T` and incoherent `D² ∝ √N` laws; `PmSqrtLaw` proves the sufficiency half
  of the `√N` law): doubling `T` doubles `D²`, doubling `N` multiplies it by `√2`;
* twelfth root, exactly up to the bounded factor `c(N) ∈ [1, c(∞)]`:
  `κ⁶ (360√105/π³) K/c(∞) ≤ D¹² ≤ κ⁶ (360√105/π³) K`.

Proof plan:
* `templates_eq`: `PmSemiDet.sqrt_det_Gsemi_two (N*T)`, `PmCohDet.sqrt_det_Gcoh_two (N*T)`, `mul_pow`, `field_simp; ring`.
* `templates_doubleT`: `templates_eq` twice, `ring` (`(2T)^6 = 64 T^6`; note `N * (2*T)` is the span).
* `templates_doubleN`: `templates_eq` for `2N` and `N` (cast `((2N : ℕ) : ℝ) = 2N`, `push_cast`), `cN N ≥ 1 > 0`, `field_simp; ring`.
* `tendsto_templates_doubleN`: eventually (`N ≥ 1`) the ratio equals `8 * (cN (2N)/cN N)` (positivity of `K(T,N)`), then
  `PmCN.tendsto_cN_ratio.const_mul 8`, `mul_one`.
* `depth_doubling`: `ring`, `Real.sqrt_mul` (`√(2N) = √2 √N`).
* `twelfth_root`: `(κ T √N)^6 = κ⁶ T⁶ N³` (`Real.sq_sqrt`, `pow_mul`), `templates_eq`, `PmCN.one_le_cN`, `PmCN.cN_le_cInf`;
  `div_le_iff₀`, `mul_le_mul_of_nonneg_left`, `nlinarith`/`gcongr`.

Helper lemmas: `private` or prefix `pmDoub_`.
-/

open Real Filter Topology

noncomputable section

namespace GwPaper.Pm

theorem templates_eq (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    √((Gsemi 2 0 (N * T) N).det) = cN N * π ^ 3 * T ^ 6 * (N : ℝ) ^ 3 / (360 * √105) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNT : (0 : ℝ) < N * T := mul_pos hNpos hT
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have h105 : (√105 : ℝ) ≠ 0 := by positivity
  rw [sqrt_det_Gsemi_two (N * T) hNT N hN, sqrt_det_Gcoh_two (N * T) hNT]
  field_simp

theorem templates_doubleT (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    √((Gsemi 2 0 (N * (2 * T)) N).det) = 64 * √((Gsemi 2 0 (N * T) N).det) := by
  rw [templates_eq (2 * T) (by linarith) N hN, templates_eq T hT N hN]
  ring

theorem templates_doubleN (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    √((Gsemi 2 0 (((2 * N : ℕ) : ℝ) * T) (2 * N)).det) = 8 * (cN (2 * N) / cN N) * √((Gsemi 2 0 (N * T) N).det) := by
  have hN2 : 1 ≤ 2 * N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hc : cN N ≠ 0 := (lt_of_lt_of_le one_pos (one_le_cN N hN)).ne'
  have h105 : (√105 : ℝ) ≠ 0 := by positivity
  rw [templates_eq T hT (2 * N) hN2, templates_eq T hT N hN]
  push_cast
  field_simp
  ring

theorem tendsto_templates_doubleN (T : ℝ) (hT : 0 < T) :
    Tendsto (fun N : ℕ => √((Gsemi 2 0 (((2 * N : ℕ) : ℝ) * T) (2 * N)).det) / √((Gsemi 2 0 (N * T) N).det))
      atTop (𝓝 8) := by
  have h := (tendsto_cN_ratio).const_mul 8
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h105 : 0 < √105 := by positivity
  have hc : 0 < cN N := lt_of_lt_of_le one_pos (one_le_cN N hN)
  have hK : 0 < √((Gsemi 2 0 (N * T) N).det) := by
    rw [templates_eq T hT N hN]
    refine div_pos ?_ (mul_pos (by norm_num) h105)
    exact mul_pos (mul_pos (mul_pos hc (pow_pos Real.pi_pos 3)) (pow_pos hT 6)) (pow_pos hNpos 3)
  show 8 * (cN (2 * N) / cN N) = √((Gsemi 2 0 (((2 * N : ℕ) : ℝ) * T) (2 * N)).det) / √((Gsemi 2 0 (N * T) N).det)
  rw [templates_doubleN T hT N hN]
  field_simp

theorem depth_doubling (κ T : ℝ) (N : ℕ) :
    κ * (2 * T) * √(N : ℝ) = 2 * (κ * T * √(N : ℝ)) ∧
      κ * T * √(((2 * N : ℕ) : ℝ)) = √2 * (κ * T * √(N : ℝ)) := by
  constructor
  · ring
  · push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (N : ℝ)]
    ring

theorem twelfth_root (κ T : ℝ) (hκ : 0 < κ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    κ ^ 6 * (360 * √105 / π ^ 3) / cInf * √((Gsemi 2 0 (N * T) N).det) ≤ (κ * T * √(N : ℝ)) ^ 6 ∧
      (κ * T * √(N : ℝ)) ^ 6 ≤ κ ^ 6 * (360 * √105 / π ^ 3) * √((Gsemi 2 0 (N * T) N).det) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hc1 : 1 ≤ cN N := one_le_cN N hN
  have hcI : cN N ≤ cInf := cN_le_cInf N hN
  have hcpos : 0 < cN N := by linarith
  have hcInf : 0 < cInf := lt_of_lt_of_le hcpos hcI
  have hcInf0 : cInf ≠ 0 := hcInf.ne'
  have h105 : (√105 : ℝ) ≠ 0 := by positivity
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h6 : (√(N : ℝ)) ^ 6 = (N : ℝ) ^ 3 := by
    rw [show (√(N : ℝ)) ^ 6 = ((√(N : ℝ)) ^ 2) ^ 3 by ring, Real.sq_sqrt hNpos.le]
  have hsq : (κ * T * √(N : ℝ)) ^ 6 = κ ^ 6 * T ^ 6 * (N : ℝ) ^ 3 := by
    rw [mul_pow, mul_pow, h6]
  have hL : κ ^ 6 * (360 * √105 / π ^ 3) / cInf * √((Gsemi 2 0 (N * T) N).det)
      = κ ^ 6 * T ^ 6 * (N : ℝ) ^ 3 * (cN N / cInf) := by
    rw [templates_eq T hT N hN]
    field_simp
  have hR : κ ^ 6 * (360 * √105 / π ^ 3) * √((Gsemi 2 0 (N * T) N).det)
      = κ ^ 6 * T ^ 6 * (N : ℝ) ^ 3 * cN N := by
    rw [templates_eq T hT N hN]
    field_simp
  rw [hsq, hL, hR]
  have hA : 0 ≤ κ ^ 6 * T ^ 6 * (N : ℝ) ^ 3 := by positivity
  have hq : cN N / cInf ≤ 1 := (div_le_one hcInf).2 hcI
  constructor
  · exact mul_le_of_le_one_right hA hq
  · exact le_mul_of_one_le_right hA hc1

end GwPaper.Pm
