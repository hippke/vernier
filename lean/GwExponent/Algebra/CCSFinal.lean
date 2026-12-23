-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSChirpA
import GwExponent.Algebra.CCSRandExist
import GwExponent.Algebra.CCSDsel
import GwExponent.Algebra.CCSAmp
import GwExponent.Algebra.CCSEta

/-!
# Cor 4: for every `a > 1/2` and large `m`, some colour-coded product is a `(c, K₀)`-spread detector (package `CCSFinal`)

* `CF_ge_one`, `K0_pos`: `1 ≤ C_F`, `0 < K₀`.
* `ccs_spread_asymp`: for `a > 1/2`, `c > 0` there is `N0` such that for every `m ≥ N0` there is a colouring
  `col : Fin (m³) → Fin (2^d)`, `d = dSel a m`, for which `ccsCirc m (hPow a m) col d (eSel m)` has positive null
  variance and is `(c, K₀)`-spread for the chirp at `h = hPow a m = (log m³)^a`, `K₀ = 3 · 729 · Cbox8`.

Source: CCSPREAD Cor 4, with random colourings (Prop 3.2, here `ccs_rand_exists`) instead of residue classes.

Proof plan.
* `CF_ge_one`: `CF = 729 · Cbox8`, `Cbox8 ≥ 1` (`Cbox8`, `norm_num`, `Nat.cast`). `K0_pos`: `3 · CF > 0`.
* `ccs_spread_asymp`: `N0 = max (max N_D N_η) (max 3 N_c)` with `N_D` from `dSel_bounds ha`, `N_η` from `eta_small`,
  `N_c = ⌈2 c²⌉₊` (then `m⁶ ≥ m ≥ 2c²`). Fix `m ≥ N0`, `d = dSel a m`, `D = 2^d`, `e = eSel m`, `L = log(m³)`,
  `η = etaRnd m d`, `h = hPow a m`.
  - `h > 0` (`hPow`, `Real.rpow_pos_of_pos`, `L > 0`), so `h ≠ 0`; `2 m³ ≤ 2^e` (`eSel_spec`).
  - `eta_small`: `(D+1)η ≤ 1/100` (so `0 ≤ η ≤ 1/100 ≤ 2`, `η ≥ 0` by `Real.sqrt_nonneg`) and
    `m⁶((D+1)η)^D ≤ 1/100`; `m⁶ (2η)^D ≤ m⁶((D+1)η)^D` (`pow_le_pow_left`, `2 ≤ D + 1`).
  - `ccs_rand_exists` gives `col` with (G_η).
  - `ℓ = ccsLow D m⁶ η ≥ 1 - Dη - 1/100 ≥ 98/100` (Bernoulli `one_add_mul_le_pow` with `a = -η ≥ -2`);
    `U = ccsUp D m⁶ η C_F ≤ e·C_F + 1/100 ≤ (e + 1/100) C_F` (`CF_ge_one`), so `U/ℓ ≤ (2.7183 + 0.01)/0.98 · C_F ≤ 3 C_F`
    (`Real.exp_one_lt_d9`, `div_le_iff₀`).
  - Amplitude: `amp_bound` (with `dSel_bounds`) gives `(m³)^4 ≤ (h²/D)^D`; `c² m⁶ ≤ (98/100) m¹² ≤ (h²/D)^D ℓ`
    (`m⁶ ≥ 2c²`, `nlinarith`).
  - `ccs_chirp_spread_of_GEta` (with `hd : 4 ≤ d`) gives `0 < nullVar` and `(c, U/ℓ)`-spread; `ccs_isSpread_mono` (CCSNull)
    (`le_rfl`, `U/ℓ ≤ K₀`) finishes. Unfold `ccsCirc` to match. Casts: `((2^d : ℕ) : ℝ) = (2:ℝ)^d` (`push_cast`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The frame constant is at least one: `C_F = 729 · Cbox8` and `Cbox8 ≥ 1`. -/
theorem CF_ge_one : (1 : ℝ) ≤ CF := by
  have hC : (1 : ℕ) ≤ Cbox8 := by norm_num [Cbox8]
  have hC' : (1 : ℝ) ≤ (Cbox8 : ℝ) := by exact_mod_cast hC
  unfold CF
  linarith

/-- The spread constant `K₀ = 3 · C_F` is positive. -/
theorem K0_pos : (0 : ℝ) < K0 := by
  have := CF_ge_one
  unfold K0
  linarith

/-- Lower constant `ℓ ≥ 98/100` when `(D+1) η ≤ 1/100` and `m⁶ ((D+1) η)^D ≤ 1/100`
(`D = 2^d ≥ 1`, `0 ≤ η`). Bernoulli for `(1-η)^D` and `2η ≤ (D+1) η` for the cross term. -/
private lemma ccsLow_ge (D : ℕ) (hD : 1 ≤ D) (N η : ℝ) (hN : 0 ≤ N) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hDη : ((D : ℝ) + 1) * η ≤ 1 / 100) (hcross : N * (((D : ℝ) + 1) * η) ^ D ≤ 1 / 100) :
    98 / 100 ≤ ccsLow D N η := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hb : 1 + (D : ℝ) * (-η) ≤ (1 + -η) ^ D :=
    one_add_mul_le_pow (by linarith) D
  rw [← sub_eq_add_neg] at hb
  have hDη' : (D : ℝ) * η ≤ 1 / 100 := by nlinarith
  have hcr : N * (2 * η) ^ D ≤ 1 / 100 := by
    have h2 : (2 * η) ≤ ((D : ℝ) + 1) * η := by nlinarith
    have hpow : (2 * η) ^ D ≤ (((D : ℝ) + 1) * η) ^ D :=
      pow_le_pow_left₀ (by linarith) h2 D
    calc N * (2 * η) ^ D ≤ N * (((D : ℝ) + 1) * η) ^ D := mul_le_mul_of_nonneg_left hpow hN
      _ ≤ 1 / 100 := hcross
  unfold ccsLow
  linarith

/-- Upper constant `U ≤ (e + 1/100) C_F` when `N ((D+1)η)^D ≤ 1/100`, `C_F ≥ 1`. -/
private lemma ccsUp_le (D : ℕ) (N η : ℝ) (hcross : N * (((D : ℝ) + 1) * η) ^ D ≤ 1 / 100) :
    ccsUp D N η CF ≤ 3 * CF * (98 / 100) := by
  have hCF := CF_ge_one
  unfold ccsUp
  have he := Real.exp_one_lt_d9
  have hprod : Real.exp 1 * CF ≤ 2.7182818286 * CF :=
    mul_le_mul_of_nonneg_right he.le (by linarith)
  linarith

/-- Cor 4 (asymptotic form): for `a > 1/2` and `c > 0`, for all large `m` some colour-coded
product (with random colouring) is a `(c, K₀)`-spread detector with positive null variance. -/
theorem ccs_spread_asymp {a c : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∃ col : Fin (m ^ 3) → Fin (2 ^ dSel a m),
      0 < nullVar (cubeFn (ccsCirc m (hPow a m) col (dSel a m) (eSel m))) ∧
      IsSpread (chirpMean m (hPow a m)) (cubeFn (ccsCirc m (hPow a m) col (dSel a m) (eSel m))) c K0 := by
  obtain ⟨ND, hND⟩ := dSel_bounds ha
  obtain ⟨Ne, hNe⟩ := eta_small
  refine ⟨max (max ND Ne) (max 3 ⌈2 * c ^ 2⌉₊), fun m hm => ?_⟩
  have h1 : ND ≤ m := (le_max_left ND Ne).trans ((le_max_left _ _).trans hm)
  have h2 : Ne ≤ m := (le_max_right ND Ne).trans ((le_max_left _ _).trans hm)
  have h3 : 3 ≤ m := (le_max_left 3 _).trans ((le_max_right _ _).trans hm)
  have h4 : ⌈2 * c ^ 2⌉₊ ≤ m := (le_max_right 3 _).trans ((le_max_right _ _).trans hm)
  obtain ⟨hd4, hdL, hd2, _⟩ := hND m h1
  obtain ⟨hDη, hcross⟩ := hNe m h2 (dSel a m) hd4 hd2
  -- basic real facts about m
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hm3 : (1 : ℝ) < (m : ℝ) ^ 3 := by
    have h8 : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := by gcongr
    norm_num at h8
    linarith
  have hL : 0 < Real.log ((m : ℝ) ^ 3) := Real.log_pos hm3
  -- the chirp parameter h
  have hh : 0 < hPow a m := by
    unfold hPow
    exact Real.rpow_pos_of_pos hL a
  -- the colouring and its parameters
  have hD : (1 : ℕ) ≤ 2 ^ dSel a m := Nat.one_le_two_pow
  have hDc : ((2 ^ dSel a m : ℕ) : ℝ) = (2 : ℝ) ^ dSel a m := by push_cast; ring
  have hη0 : 0 ≤ etaRnd m (dSel a m) := by
    unfold etaRnd
    exact Real.sqrt_nonneg _
  have hP0 : (0 : ℝ) ≤ (2 : ℝ) ^ dSel a m := by positivity
  have hPη : 0 ≤ (2 : ℝ) ^ dSel a m * etaRnd m (dSel a m) := mul_nonneg hP0 hη0
  have hη1' : etaRnd m (dSel a m) ≤ 1 / 100 := by nlinarith
  have hη2 : etaRnd m (dSel a m) ≤ 2 := by linarith
  have hη1 : etaRnd m (dSel a m) ≤ 1 := by linarith
  -- the colouring with restricted-overlap bound (G_η)
  obtain ⟨col, hG⟩ := ccs_rand_exists m (by omega) hh.ne' (dSel a m) (eSel_spec m) hη2
  -- smallness of η in the form used by `ccsLow_ge` and `ccsUp_le`
  have hDη2 : (((2 ^ dSel a m : ℕ) : ℝ) + 1) * etaRnd m (dSel a m) ≤ 1 / 100 := by
    rw [hDc]; exact hDη
  have hcross2 : (m : ℝ) ^ 6 * ((((2 ^ dSel a m : ℕ) : ℝ) + 1) * etaRnd m (dSel a m)) ^ (2 ^ dSel a m)
      ≤ 1 / 100 := by
    rw [hDc]; exact hcross
  -- lower and upper constants
  have hℓ : 98 / 100 ≤ ccsLow (2 ^ dSel a m) ((m : ℝ) ^ 6) (etaRnd m (dSel a m)) :=
    ccsLow_ge (2 ^ dSel a m) hD _ _ (by positivity) hη0 hη1 hDη2 hcross2
  have hℓpos : 0 < ccsLow (2 ^ dSel a m) ((m : ℝ) ^ 6) (etaRnd m (dSel a m)) := by linarith
  have hU : ccsUp (2 ^ dSel a m) ((m : ℝ) ^ 6) (etaRnd m (dSel a m)) CF ≤ 3 * CF * (98 / 100) :=
    ccsUp_le _ _ _ hcross2
  -- amplitude: (m³)⁴ ≤ (h²/D)^D from `amp_bound`
  have hamp0 : ((m : ℝ) ^ 3) ^ 4 ≤ (hPow a m ^ 2 / ((2 ^ dSel a m : ℕ) : ℝ)) ^ (2 ^ dSel a m) :=
    amp_bound ha (by omega) hD (by rw [hDc]; exact hd2) (by rw [hDc]; exact hdL)
  rw [hDc] at hamp0
  have hm12 : ((m : ℝ) ^ 3) ^ 4 = (m : ℝ) ^ 12 := by ring
  rw [hm12] at hamp0
  have hXnn : 0 ≤ (hPow a m ^ 2 / (2 : ℝ) ^ dSel a m) ^ (2 ^ dSel a m) := by positivity
  have hprod : (m : ℝ) ^ 12 * (98 / 100) ≤ (hPow a m ^ 2 / (2 : ℝ) ^ dSel a m) ^ (2 ^ dSel a m) *
      ccsLow (2 ^ dSel a m) ((m : ℝ) ^ 6) (etaRnd m (dSel a m)) :=
    mul_le_mul hamp0 hℓ (by norm_num) hXnn
  -- m⁶ ≥ 2c² (from m ≥ ⌈2c²⌉₊)
  have hc2 : 2 * c ^ 2 ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h4)
  have hm6 : (m : ℝ) ≤ (m : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have hc2' : 2 * c ^ 2 ≤ (m : ℝ) ^ 6 := le_trans hc2 hm6
  have hcm : c ^ 2 * (m : ℝ) ^ 6 ≤ (m : ℝ) ^ 12 * (98 / 100) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc2') (pow_nonneg hm0 6), pow_nonneg hm0 12]
  have hamp : c ^ 2 * (m : ℝ) ^ 6 ≤ (hPow a m ^ 2 / (2 : ℝ) ^ dSel a m) ^ (2 ^ dSel a m) *
      ccsLow (2 ^ dSel a m) ((m : ℝ) ^ 6) (etaRnd m (dSel a m)) :=
    hcm.trans hprod
  -- the upper/lower ratio is at most K₀
  have hKle : ccsUp (2 ^ dSel a m) ((m : ℝ) ^ 6) (etaRnd m (dSel a m)) CF /
      ccsLow (2 ^ dSel a m) ((m : ℝ) ^ 6) (etaRnd m (dSel a m)) ≤ K0 := by
    rw [div_le_iff₀ hℓpos]
    unfold K0
    exact hU.trans (mul_le_mul_of_nonneg_left hℓ (by have := CF_ge_one; linarith))
  -- the chirp spread theorem
  have hm1 : 1 ≤ m := by omega
  have hsp := ccs_chirp_spread_of_GEta m hm1 hh.ne' (colAddr m col (eSel m)) hd4 hη0 hη1 hG hℓpos
    hc.le hamp
  exact ⟨col, hsp.1, ccs_isSpread_mono hsp.2 le_rfl hKle⟩

end GwExponent.Algebra
