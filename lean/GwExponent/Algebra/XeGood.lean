-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeDigit
import GwExponent.Algebra.CCSFinal

/-!
# The canonical colouring satisfies (G_η) for all large `m` (package `XeGood`)

Statements (for `a > 1/2`; nothing depends on the spread parameter `c`).
* `goodCode_eventually ha`: for all large `m` the least good code `goodK a m` is good and `< (2^d)^(m³)`
  (`d = dSel a m`), i.e. the search defining `P_m` is finite and succeeds.
* `colStar_GEta ha`: for all large `m`, (G_η) holds for the canonical addresses `addrStar a m` at
  `η = etaRnd m d`, `H = h²`, `h = hPow a m`.

Source: CCSPREAD Prop 3.2 in the form of part CCS (`ccs_rand_exists`: some colouring satisfies (G_η)).

Proof plan.
* `goodCode_eventually`: `obtain ⟨ND, hND⟩ := dSel_bounds ha`, `obtain ⟨Ne, hNe⟩ := eta_small`;
  `N0 = max (max ND Ne) 3`. For `m ≥ N0`, with `d = dSel a m`:
  - `obtain ⟨hd4, -, hd2, -⟩ := hND m _` (`hd2 : 2^d ≤ log(m³)`), `obtain ⟨hDη, -⟩ := hNe m _ d hd4 hd2`.
  - `0 ≤ etaRnd m d` (`Real.sqrt_nonneg`), `0 ≤ 2^d` (`positivity`), so from `(2^d + 1) η ≤ 1/100`:
    `η ≤ 2` (`nlinarith`).
  - `h = hPow a m > 0` exactly as in `ccs_spread_asymp` (CCSFinal): `1 < m³` from `m ≥ 2`, `Real.log_pos`,
    `Real.rpow_pos_of_pos`.
  - `obtain ⟨col, hG⟩ := ccs_rand_exists m (by omega) hh.ne' d (eSel_spec m) hη2`.
  - `obtain ⟨k, hk, hkc⟩ := digitCol_surj m d col`; `have hgood : GoodCode a m k := by unfold GoodCode; rw [hkc]; exact hG`.
  - `Nat.sInf_mem ⟨k, hgood⟩ : GoodCode a m (goodK a m)` (unfold `goodK`; the set is `{k | GoodCode a m k}`), and
    `Nat.sInf_le hgood : goodK a m ≤ k`, so `goodK a m < (2^d)^(m³)` (`lt_of_le_of_lt`).
* `colStar_GEta`: from `goodCode_eventually`: `unfold addrStar colStar`; the first conjunct is exactly the claim
  (`GoodCode` unfolds to `GEta ... (colAddr m (digitCol m d (goodK a m)) e) ...`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- For large `m` some base-`2^d` code is good (from `ccs_rand_exists` and `digitCol_surj`), so the least
good code exists and is below the number of codes `(2^d)^(m³)`. -/
theorem goodCode_eventually {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      GoodCode a m (goodK a m) ∧ goodK a m < (2 ^ dSel a m) ^ (m ^ 3) := by
  obtain ⟨ND, hND⟩ := dSel_bounds ha
  obtain ⟨Ne, hNe⟩ := eta_small
  refine ⟨max (max ND Ne) 3, fun m hm => ?_⟩
  have h1 : ND ≤ m := (le_max_left ND Ne).trans ((le_max_left _ _).trans hm)
  have h2 : Ne ≤ m := (le_max_right ND Ne).trans ((le_max_left _ _).trans hm)
  have h3 : 3 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hd4, -, hd2, -⟩ := hND m h1
  obtain ⟨hDη, -⟩ := hNe m h2 (dSel a m) hd4 hd2
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have hm3 : (1 : ℝ) < (m : ℝ) ^ 3 := by
    have h8 : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := by gcongr
    norm_num at h8
    linarith
  have hL : 0 < Real.log ((m : ℝ) ^ 3) := Real.log_pos hm3
  have hh : 0 < hPow a m := by
    unfold hPow
    exact Real.rpow_pos_of_pos hL a
  have hη0 : 0 ≤ etaRnd m (dSel a m) := by
    unfold etaRnd
    exact Real.sqrt_nonneg _
  have hP0 : (0 : ℝ) ≤ (2 : ℝ) ^ dSel a m := by positivity
  have hPη : 0 ≤ (2 : ℝ) ^ dSel a m * etaRnd m (dSel a m) := mul_nonneg hP0 hη0
  have hη2 : etaRnd m (dSel a m) ≤ 2 := by nlinarith
  obtain ⟨col, hG⟩ := ccs_rand_exists m (by omega) hh.ne' (dSel a m) (eSel_spec m) hη2
  obtain ⟨k, hk, hkc⟩ := digitCol_surj m (dSel a m) col
  have hgood : GoodCode a m k := by
    unfold GoodCode
    rw [hkc]
    exact hG
  have hmem : GoodCode a m (goodK a m) := by
    unfold goodK
    exact Nat.sInf_mem (⟨k, hgood⟩ : Set.Nonempty {k : ℕ | GoodCode a m k})
  have hle : goodK a m ≤ k := Nat.sInf_le hgood
  exact ⟨hmem, lt_of_le_of_lt hle hk⟩

/-- (G_η) for the canonical addresses `addrStar a m` at `η = etaRnd m d`, for all large `m`: this is the first
conjunct of `goodCode_eventually`, after unfolding `addrStar`, `colStar` and `GoodCode`. -/
theorem colStar_GEta {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      GEta (chirpMean m (hPow a m)) (addrStar a m) (dSel a m) (eSel m) (etaRnd m (dSel a m)) (hPow a m ^ 2) := by
  obtain ⟨N0, hN0⟩ := goodCode_eventually ha
  refine ⟨N0, fun m hm => ?_⟩
  have hG := (hN0 m hm).1
  unfold GoodCode at hG
  unfold addrStar colStar
  exact hG

end GwExponent.Algebra
