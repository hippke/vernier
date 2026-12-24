-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmSemiEntries

/-!
# PmResol: incoherent resolution factors `1/ℓ, 1/(ℓL), 1/(ℓL²)` and the factors `1, 2, 4` per doubling of `L/T`

Source: paper Sect. 3.1: "doubling the summed segment count L/T raises D² by √2 at 8 times the templates
(factors of 2 in ḟ and 4 in f̈, since an incoherent sum over span L resolves local kinematics to 1/ℓ, 1/(ℓL) and 1/(ℓL²))".
Precise version (semicoherent metric, segment length `T = ℓ`, `L = N T`, reference time 0): the diagonal entries are
`G₀₀ = π²T²/3` for every `N` and `G₁₁ ~ (π²/9) T²L²`, `G₂₂ ~ (π²/60) T²L⁴` as `N → ∞`, so the metric widths
(`1/√G_ii`) scale as `1/T, 1/(TL), 1/(TL²)`, and doubling `N` at fixed `T` multiplies `√G₁₁` by `→ 2` and `√G₂₂` by `→ 4`.

Proof plan: entries from `PmSemiEntries.Gsemi_two` (simp the literal: `Matrix.of_apply`, `Matrix.cons_val_one`, ...).
* `Gsemi_two_00`: direct.
* limits: rewrite `G₁₁/(T²(NT)²) = π²(5 - 1/N²)/45` (`field_simp; ring` for `N ≥ 1`, `Filter.EventuallyEq` on `atTop` via
  `Filter.eventually_ge_atTop 1`, `Tendsto.congr'`), then `tendsto_inv_atTop_zero.comp` with `N² → ∞`
  (`tendsto_natCast_atTop_atTop`, `Tendsto.atTop_mul_atTop`/`tendsto_pow_atTop`), `Tendsto.const_sub`, `Tendsto.div_const`;
  same for `G₂₂`: `π²(252 - 140/N² + 23/N⁴)/15120`.
* ratios: `√G₁₁(2N)/√G₁₁(N) = √((20N² - 1)/(5N² - 1))` (`Real.sqrt_div'`, `← Real.sqrt_div`), argument `→ 4`, then
  `Real.continuous_sqrt` and `√4 = 2`; `G₂₂`: argument `(4032N⁴ - 560N² + 23)/(252N⁴ - 140N² + 23) → 16`, `√16 = 4`.
  Cast: `((2 * N : ℕ) : ℝ) = 2 * N` (`push_cast`).

Helper lemmas: `private` or prefix `pmResol_`.
-/

open Real Filter Topology

noncomputable section

namespace GwPaper.Pm

/-- `u = 1/N²` tends to `0`. -/
private lemma pmResol_u_tendsto :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)

private lemma pmResol_G00 (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    Gsemi 2 0 (N * T) N 0 0 = π ^ 2 * T ^ 2 / 3 := by
  rw [Gsemi_two T hT N hN]
  simp

private lemma pmResol_G11 (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    Gsemi 2 0 (N * T) N 1 1 = π ^ 2 * T ^ 4 * (5 * (N : ℝ) ^ 2 - 1) / 45 := by
  rw [Gsemi_two T hT N hN]
  simp

private lemma pmResol_G22 (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    Gsemi 2 0 (N * T) N 2 2 = π ^ 2 * T ^ 6 * (252 * (N : ℝ) ^ 4 - 140 * (N : ℝ) ^ 2 + 23) / 15120 := by
  rw [Gsemi_two T hT N hN]
  simp

private lemma pmResol_G11_nonneg (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ Gsemi 2 0 (N * T) N 1 1 := by
  rw [pmResol_G11 T hT N hN]
  have h1 : (0 : ℝ) ≤ 5 * (N : ℝ) ^ 2 - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  exact div_nonneg (mul_nonneg (by positivity) h1) (by norm_num)

private lemma pmResol_P22_nonneg (N : ℕ) (hN : 1 ≤ N) :
    (0 : ℝ) ≤ 252 * (N : ℝ) ^ 4 - 140 * (N : ℝ) ^ 2 + 23 := by
  have ha : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have h4 : (N : ℝ) ^ 4 = ((N : ℝ) ^ 2) ^ 2 := by ring
  rw [h4]
  nlinarith

private lemma pmResol_G22_nonneg (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ Gsemi 2 0 (N * T) N 2 2 := by
  rw [pmResol_G22 T hT N hN]
  have h1 : (0 : ℝ) ≤ 252 * (N : ℝ) ^ 4 - 140 * (N : ℝ) ^ 2 + 23 := pmResol_P22_nonneg N hN
  exact div_nonneg (mul_nonneg (by positivity) h1) (by norm_num)

/-- Algebra behind the `1/N²`-substitution, `ℓ = 1`: `a = N²`, `u = 1/a`. -/
private lemma pmResol_alg11 (a u : ℝ) (h : u * a = 1) :
    (20 * a - 1) * (5 - u) = (20 - u) * (5 * a - 1) := by
  linear_combination (-15 : ℝ) * h

/-- Algebra behind the `1/N²`-substitution, `ℓ = 2`. -/
private lemma pmResol_alg22 (a u : ℝ) (h : u * a = 1) :
    (4032 * a ^ 2 - 560 * a + 23) * (252 - 140 * u + 23 * u ^ 2) =
      (4032 - 560 * u + 23 * u ^ 2) * (252 * a ^ 2 - 140 * a + 23) := by
  linear_combination
    (-((4032 * a ^ 2 - 560 * a + 23) * (252 * (1 + a * u) - 140 * u)
      - (252 * a ^ 2 - 140 * a + 23) * (4032 * (1 + a * u) - 560 * u))) * h

private lemma pmResol_ratio11 (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    Gsemi 2 0 (((2 * N : ℕ) : ℝ) * T) (2 * N) 1 1 / Gsemi 2 0 (N * T) N 1 1
      = (20 - ((N : ℝ) ^ 2)⁻¹) / (5 - ((N : ℝ) ^ 2)⁻¹) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hN0 : (N : ℝ) ≠ 0 := by intro h; rw [h] at hN1; norm_num at hN1
  have hu : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hN0)
  have h2N : 1 ≤ 2 * N := by omega
  rw [pmResol_G11 T hT (2 * N) h2N, pmResol_G11 T hT N hN]
  push_cast
  have hA : (5 * (N : ℝ) ^ 2 - 1) ≠ 0 := by
    have : (0 : ℝ) < 5 * (N : ℝ) ^ 2 - 1 := by nlinarith
    exact this.ne'
  have hD : π ^ 2 * T ^ 4 * (5 * (N : ℝ) ^ 2 - 1) / 45 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 4 hT.ne')) hA)
      (by norm_num)
  have hF : (5 - ((N : ℝ) ^ 2)⁻¹) ≠ 0 := by
    intro h
    have h5 : ((N : ℝ) ^ 2)⁻¹ = 5 := by linarith
    rw [h5] at hu
    nlinarith
  rw [div_eq_div_iff hD hF]
  linear_combination (π ^ 2 * T ^ 4 / 45) * pmResol_alg11 ((N : ℝ) ^ 2) (((N : ℝ) ^ 2)⁻¹) hu

private lemma pmResol_ratio22 (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    Gsemi 2 0 (((2 * N : ℕ) : ℝ) * T) (2 * N) 2 2 / Gsemi 2 0 (N * T) N 2 2
      = (4032 - 560 * ((N : ℝ) ^ 2)⁻¹ + 23 * (((N : ℝ) ^ 2)⁻¹) ^ 2)
        / (252 - 140 * ((N : ℝ) ^ 2)⁻¹ + 23 * (((N : ℝ) ^ 2)⁻¹) ^ 2) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hN0 : (N : ℝ) ≠ 0 := by intro h; rw [h] at hN1; norm_num at hN1
  have hu : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hN0)
  have h2N : 1 ≤ 2 * N := by omega
  rw [pmResol_G22 T hT (2 * N) h2N, pmResol_G22 T hT N hN]
  push_cast
  have hP : (252 * (N : ℝ) ^ 4 - 140 * (N : ℝ) ^ 2 + 23) ≠ 0 := by
    have : (0 : ℝ) < 252 * (N : ℝ) ^ 4 - 140 * (N : ℝ) ^ 2 + 23 := by
      have := pmResol_P22_nonneg N hN
      nlinarith
    exact this.ne'
  have hD : π ^ 2 * T ^ 6 * (252 * (N : ℝ) ^ 4 - 140 * (N : ℝ) ^ 2 + 23) / 15120 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 6 hT.ne')) hP)
      (by norm_num)
  have hp : (252 - 140 * ((N : ℝ) ^ 2)⁻¹ + 23 * (((N : ℝ) ^ 2)⁻¹) ^ 2) ≠ 0 := by
    nlinarith [sq_nonneg (23 * ((N : ℝ) ^ 2)⁻¹ - 70)]
  rw [div_eq_div_iff hD hp]
  linear_combination (π ^ 2 * T ^ 6 / 15120) * pmResol_alg22 ((N : ℝ) ^ 2) (((N : ℝ) ^ 2)⁻¹) hu

private lemma pmResol_sqrt11 :
    Tendsto (fun N : ℕ => √((20 - ((N : ℝ) ^ 2)⁻¹) / (5 - ((N : ℝ) ^ 2)⁻¹))) atTop (𝓝 2) := by
  have hf : Continuous (fun u : ℝ => 20 - u) := by fun_prop
  have hg : Continuous (fun u : ℝ => 5 - u) := by fun_prop
  have h0 : (5 : ℝ) - 0 ≠ 0 := by norm_num
  have hc : ContinuousAt (fun u : ℝ => (20 - u) / (5 - u)) 0 :=
    ContinuousAt.div hf.continuousAt hg.continuousAt h0
  have h : Tendsto (fun N : ℕ => (20 - ((N : ℝ) ^ 2)⁻¹) / (5 - ((N : ℝ) ^ 2)⁻¹)) atTop
      (𝓝 ((20 - 0) / (5 - 0))) :=
    hc.tendsto.comp pmResol_u_tendsto
  have e : ((20 : ℝ) - 0) / (5 - 0) = 4 := by norm_num
  rw [e] at h
  have h2 : Tendsto (fun N : ℕ => √((20 - ((N : ℝ) ^ 2)⁻¹) / (5 - ((N : ℝ) ^ 2)⁻¹))) atTop (𝓝 (√4)) :=
    (Real.continuous_sqrt.tendsto 4).comp h
  have e2 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [e2] at h2
  exact h2

private lemma pmResol_sqrt22 :
    Tendsto (fun N : ℕ => √((4032 - 560 * ((N : ℝ) ^ 2)⁻¹ + 23 * (((N : ℝ) ^ 2)⁻¹) ^ 2)
      / (252 - 140 * ((N : ℝ) ^ 2)⁻¹ + 23 * (((N : ℝ) ^ 2)⁻¹) ^ 2))) atTop (𝓝 4) := by
  have hf : Continuous (fun u : ℝ => 4032 - 560 * u + 23 * u ^ 2) := by fun_prop
  have hg : Continuous (fun u : ℝ => 252 - 140 * u + 23 * u ^ 2) := by fun_prop
  have h0 : (252 : ℝ) - 140 * 0 + 23 * 0 ^ 2 ≠ 0 := by norm_num
  have hc : ContinuousAt (fun u : ℝ => (4032 - 560 * u + 23 * u ^ 2) / (252 - 140 * u + 23 * u ^ 2)) 0 :=
    ContinuousAt.div hf.continuousAt hg.continuousAt h0
  have h : Tendsto (fun N : ℕ => (4032 - 560 * ((N : ℝ) ^ 2)⁻¹ + 23 * (((N : ℝ) ^ 2)⁻¹) ^ 2)
      / (252 - 140 * ((N : ℝ) ^ 2)⁻¹ + 23 * (((N : ℝ) ^ 2)⁻¹) ^ 2)) atTop
      (𝓝 ((4032 - 560 * 0 + 23 * 0 ^ 2) / (252 - 140 * 0 + 23 * 0 ^ 2))) :=
    hc.tendsto.comp pmResol_u_tendsto
  have e : ((4032 : ℝ) - 560 * 0 + 23 * 0 ^ 2) / (252 - 140 * 0 + 23 * 0 ^ 2) = 16 := by norm_num
  rw [e] at h
  have h2 : Tendsto (fun N : ℕ => √((4032 - 560 * ((N : ℝ) ^ 2)⁻¹ + 23 * (((N : ℝ) ^ 2)⁻¹) ^ 2)
      / (252 - 140 * ((N : ℝ) ^ 2)⁻¹ + 23 * (((N : ℝ) ^ 2)⁻¹) ^ 2))) atTop (𝓝 (√16)) :=
    (Real.continuous_sqrt.tendsto 16).comp h
  have e2 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [e2] at h2
  exact h2


theorem Gsemi_two_00 (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) : Gsemi 2 0 (N * T) N 0 0 = π ^ 2 * T ^ 2 / 3 := by
  exact pmResol_G00 T hT N hN

theorem tendsto_Gsemi_two_11 (T : ℝ) (hT : 0 < T) :
    Tendsto (fun N : ℕ => Gsemi 2 0 (N * T) N 1 1 / (T ^ 2 * (N * T) ^ 2)) atTop (𝓝 (π ^ 2 / 9)) := by
  have hc : Continuous (fun u : ℝ => π ^ 2 / 45 * (5 - u)) := by fun_prop
  have h : Tendsto (fun N : ℕ => π ^ 2 / 45 * (5 - ((N : ℝ) ^ 2)⁻¹)) atTop
      (𝓝 (π ^ 2 / 45 * (5 - 0))) :=
    (hc.tendsto 0).comp pmResol_u_tendsto
  have e : π ^ 2 / 45 * (5 - 0) = π ^ 2 / 9 := by ring
  rw [e] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hN0)
  rw [pmResol_G11 T hT N hN, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hT.ne')
    (pow_ne_zero 2 (mul_ne_zero hN0 hT.ne')))]
  linear_combination (-(π ^ 2 * T ^ 4 / 45)) * hu

theorem tendsto_Gsemi_two_22 (T : ℝ) (hT : 0 < T) :
    Tendsto (fun N : ℕ => Gsemi 2 0 (N * T) N 2 2 / (T ^ 2 * (N * T) ^ 4)) atTop (𝓝 (π ^ 2 / 60)) := by
  have hc : Continuous (fun u : ℝ => π ^ 2 / 15120 * (252 - 140 * u + 23 * u ^ 2)) := by fun_prop
  have h : Tendsto (fun N : ℕ => π ^ 2 / 15120 * (252 - 140 * ((N : ℝ) ^ 2)⁻¹ + 23 * (((N : ℝ) ^ 2)⁻¹) ^ 2))
      atTop (𝓝 (π ^ 2 / 15120 * (252 - 140 * 0 + 23 * 0 ^ 2))) :=
    (hc.tendsto 0).comp pmResol_u_tendsto
  have e : π ^ 2 / 15120 * (252 - 140 * 0 + 23 * 0 ^ 2) = π ^ 2 / 60 := by ring
  rw [e] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hN0)
  rw [pmResol_G22 T hT N hN, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hT.ne')
    (pow_ne_zero 4 (mul_ne_zero hN0 hT.ne')))]
  linear_combination (π ^ 2 * T ^ 6 / 15120 * (-140 * (N : ℝ) ^ 2 + 23 * (((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 + 1)))
    * hu

theorem tendsto_resolution_ratio_11 (T : ℝ) (hT : 0 < T) :
    Tendsto (fun N : ℕ => √(Gsemi 2 0 (((2 * N : ℕ) : ℝ) * T) (2 * N) 1 1) / √(Gsemi 2 0 (N * T) N 1 1))
      atTop (𝓝 2) := by
  refine Tendsto.congr' ?_ pmResol_sqrt11
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [← pmResol_ratio11 T hT N hN, Real.sqrt_div' _ (pmResol_G11_nonneg T hT N hN)]

theorem tendsto_resolution_ratio_22 (T : ℝ) (hT : 0 < T) :
    Tendsto (fun N : ℕ => √(Gsemi 2 0 (((2 * N : ℕ) : ℝ) * T) (2 * N) 2 2) / √(Gsemi 2 0 (N * T) N 2 2))
      atTop (𝓝 4) := by
  refine Tendsto.congr' ?_ pmResol_sqrt22
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [← pmResol_ratio22 T hT N hN, Real.sqrt_div' _ (pmResol_G22_nonneg T hT N hN)]

end GwPaper.Pm
