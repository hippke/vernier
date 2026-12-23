-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSFinal

/-!
# Cor 4 for every colouring with (G_η) (package `XeSpreadCol`)

Statement.
* `ccs_spread_of_col ha hc`: for `a > 1/2`, `c > 0` there is `N0` such that for every `m ≥ N0` and EVERY colouring
  `col : Fin (m³) → Fin (2^d)` (`d = dSel a m`) satisfying (G_η) at `η = etaRnd m d`, `H = h²`, `h = hPow a m`, the
  circuit `ccsCirc m h col d (eSel m)` has positive null variance and is `(c, K₀)`-spread for the chirp.

This is `ccs_spread_asymp` (CCSFinal) with the colouring as an input instead of an existential output: the proof there
only uses (G_η) of the colouring that `ccs_rand_exists` returns. Needed because `P_m` fixes the colouring
(`XeDefs.colStar`).

Proof plan. Copy the proof of `ccs_spread_asymp` (CCSFinal.lean, from `obtain ⟨ND, hND⟩ := dSel_bounds ha` to the end)
with these changes:
* copy the two private lemmas `ccsLow_ge` and `ccsUp_le` of CCSFinal.lean verbatim as private lemmas `xeLow_ge`,
  `xeUp_le` of this file (they are private there, so they cannot be used from here);
* the statement is `∀ col, GEta ... → ...`: after the `N0` and `m` setup, `intro col hG`;
* delete the line `obtain ⟨col, hG⟩ := ccs_rand_exists ...` (the hypothesis `hG` replaces it); the facts
  `hη2 : etaRnd ≤ 2` and `hm`-facts are then unused except where the original proof uses them;
* the last line stays `exact ⟨hsp.1, ccs_isSpread_mono hsp.2 le_rfl hKle⟩`.
`N0 = max (max ND Ne) (max 3 ⌈2 c²⌉₊)` as in the original.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Lower constant `ℓ ≥ 98/100` when `(D+1) η ≤ 1/100` and `m⁶ ((D+1) η)^D ≤ 1/100`
(copy of `ccsLow_ge` from CCSFinal, which is private there). -/
private lemma xeLow_ge (D : ℕ) (hD : 1 ≤ D) (N η : ℝ) (hN : 0 ≤ N) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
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

/-- Upper constant `U ≤ 3 C_F (98/100)` when `N ((D+1)η)^D ≤ 1/100`, `C_F ≥ 1`
(copy of `ccsUp_le` from CCSFinal, which is private there). -/
private lemma xeUp_le (D : ℕ) (N η : ℝ) (hcross : N * (((D : ℝ) + 1) * η) ^ D ≤ 1 / 100) :
    ccsUp D N η CF ≤ 3 * CF * (98 / 100) := by
  have hCF := CF_ge_one
  unfold ccsUp
  have he := Real.exp_one_lt_d9
  have hprod : Real.exp 1 * CF ≤ 2.7182818286 * CF :=
    mul_le_mul_of_nonneg_right he.le (by linarith)
  linarith

/-- Cor 4 with the colouring as an input: for `a > 1/2` and `c > 0`, for all large `m` and every
colouring satisfying (G_η), the colour-coded circuit has positive null variance and is a
`(c, K₀)`-spread detector for the chirp. Copy of `ccs_spread_asymp` (CCSFinal) with `col` and `hG`
as inputs. -/
theorem ccs_spread_of_col {a c : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ col : Fin (m ^ 3) → Fin (2 ^ dSel a m),
      GEta (chirpMean m (hPow a m)) (colAddr m col (eSel m)) (dSel a m) (eSel m) (etaRnd m (dSel a m))
        (hPow a m ^ 2) →
      0 < nullVar (cubeFn (ccsCirc m (hPow a m) col (dSel a m) (eSel m))) ∧
      IsSpread (chirpMean m (hPow a m)) (cubeFn (ccsCirc m (hPow a m) col (dSel a m) (eSel m))) c K0 := by
  obtain ⟨ND, hND⟩ := dSel_bounds ha
  obtain ⟨Ne, hNe⟩ := eta_small
  refine ⟨max (max ND Ne) (max 3 ⌈2 * c ^ 2⌉₊), fun m hm col hG => ?_⟩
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
  -- the colouring parameters
  have hD : (1 : ℕ) ≤ 2 ^ dSel a m := Nat.one_le_two_pow
  have hDc : ((2 ^ dSel a m : ℕ) : ℝ) = (2 : ℝ) ^ dSel a m := by push_cast; ring
  have hη0 : 0 ≤ etaRnd m (dSel a m) := by
    unfold etaRnd
    exact Real.sqrt_nonneg _
  have hP0 : (0 : ℝ) ≤ (2 : ℝ) ^ dSel a m := by positivity
  have hPη : 0 ≤ (2 : ℝ) ^ dSel a m * etaRnd m (dSel a m) := mul_nonneg hP0 hη0
  have hη1' : etaRnd m (dSel a m) ≤ 1 / 100 := by nlinarith
  have hη1 : etaRnd m (dSel a m) ≤ 1 := by linarith
  -- smallness of η in the form used by `xeLow_ge` and `xeUp_le`
  have hDη2 : (((2 ^ dSel a m : ℕ) : ℝ) + 1) * etaRnd m (dSel a m) ≤ 1 / 100 := by
    rw [hDc]; exact hDη
  have hcross2 : (m : ℝ) ^ 6 * ((((2 ^ dSel a m : ℕ) : ℝ) + 1) * etaRnd m (dSel a m)) ^ (2 ^ dSel a m)
      ≤ 1 / 100 := by
    rw [hDc]; exact hcross
  -- lower and upper constants
  have hℓ : 98 / 100 ≤ ccsLow (2 ^ dSel a m) ((m : ℝ) ^ 6) (etaRnd m (dSel a m)) :=
    xeLow_ge (2 ^ dSel a m) hD _ _ (by positivity) hη0 hη1 hDη2 hcross2
  have hℓpos : 0 < ccsLow (2 ^ dSel a m) ((m : ℝ) ^ 6) (etaRnd m (dSel a m)) := by linarith
  have hU : ccsUp (2 ^ dSel a m) ((m : ℝ) ^ 6) (etaRnd m (dSel a m)) CF ≤ 3 * CF * (98 / 100) :=
    xeUp_le _ _ _ hcross2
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
  -- the chirp spread theorem, with the given colouring
  have hm1 : 1 ≤ m := by omega
  have hsp := ccs_chirp_spread_of_GEta m hm1 hh.ne' (colAddr m col (eSel m)) hd4 hη0 hη1 hG hℓpos
    hc.le hamp
  exact ⟨hsp.1, ccs_isSpread_mono hsp.2 le_rfl hKle⟩

end GwExponent.Algebra
