-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeGood
import GwExponent.Algebra.XeSpreadCol
import GwExponent.Algebra.XeDeg
import GwExponent.Algebra.XeFDeg
import GwExponent.Algebra.CCSMain
import GwExponent.Algebra.StrML

/-!
# Properties of the explicit detector `P_m` (package `XePm`)

Statements (`d = dSel a m`, `D = 2^d`, `e = eSel m`, `h = hPow a m`, `n = m³`).
* `pm_structured a m`: `PmCirc a m` is structured with the split rule `spStar a m` (syntactic and semantic form);
  every `a`, `m`.
* `pm_ML a m`: `P_m` is multilinear (`IsML`).
* `pm_size_le ha`: for large `m`, `size (PmCirc a m) ≤ 6 m⁹ = 6 n³`.
* `pm_degree_range ha`: for large `m`, `16 ≤ D`, `D ≤ log n`, and `4 log n ≤ (2a - 1) log log n · D`
  (so `D` is between `4 log n/((2a-1) log log n)` and `log n`).
* `pm_spread ha hc`: for large `m`, `0 < nullVar (PmCube a m)` and `PmCube a m` is `(c, K₀)`-spread for the chirp at
  amplitude `h = (log n)^a`.

Source: CCSPREAD Thm A / Cor 4 via part CCS, with the canonical colouring of `XeDefs`.

Proof plan.
* `pm_structured`: `have hE := eSel_spec m`;
  `have hs := cc_structured (univ : Finset (Label m)).toList (fun _ => (1 : ℝ)) (chirpMean m (hPow a m))
     (addrStar a m) (dSel a m) (eSel m) (colAddr_inj m (colStar a m) hE) (colAddr_lt m (dSel a m) (colStar a m) hE)`;
  `exact ⟨hs, structured_of_syn hs⟩` (`PmCirc`, `ccsCirc`, `spStar`, `addrStar` unfold definitionally).
* `pm_ML`: `rw [← pmCirc_toPoly]; exact out_ML (pm_structured a m).2`.
* `pm_size_le`: as the size part of `ccs_exists` (CCSMain): `dSel_bounds ha` gives `N2` and `2^d ≤ log(m³)`;
  `N0 = max N2 1`; `ccsCirc_size_le m h (colStar a m) d e`, cast (`Nat.cast_le`, `push_cast`); `log(m³) ≤ m³`
  (`Real.log_le_sub_one_of_pos`); `2^d + 4m³ + 1 ≤ 6 m³`; `m⁶ · 6m³ = 6 m⁹` (`ring`).
* `pm_degree_range`: `dSel_bounds ha` gives `4 ≤ d` (so `16 = 2^4 ≤ 2^d`, `Nat.pow_le_pow_right`) and the two real
  inequalities directly.
* `pm_spread`: `obtain ⟨N1, h1⟩ := colStar_GEta ha`, `obtain ⟨N2, h2⟩ := ccs_spread_of_col ha hc`, `N0 = max N1 N2`;
  `h2 m _ (colStar a m) (h1 m _)` gives the claim for `cubeFn (ccsCirc m h (colStar a m) d e) = cubeFn (PmCirc a m)`;
  rewrite with `pmCirc_cube`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `P_m` is computed by the canonical structured circuit: the colour-coded circuit `ccExpr` of part CCS, with
the trie split rule on the canonical addresses (`cc_structured`), and structured in the semantic sense too. -/
theorem pm_structured (a : ℝ) (m : ℕ) :
    StructuredSyn (PmCirc a m) (spStar a m) ∧ Structured (PmCirc a m) (spStar a m) := by
  have hE := eSel_spec m
  have hs := cc_structured (univ : Finset (Label m)).toList (fun _ => (1 : ℝ)) (chirpMean m (hPow a m))
    (addrStar a m) (dSel a m) (eSel m) (colAddr_inj m (colStar a m) hE)
    (colAddr_lt m (dSel a m) (colStar a m) hE)
  exact ⟨hs, structured_of_syn hs⟩

/-- `P_m` is multilinear: it is the polynomial of the structured circuit `PmCirc a m` (`out_ML`). -/
theorem pm_ML (a : ℝ) (m : ℕ) : IsML (PmPoly a m) := by
  rw [← pmCirc_toPoly a m]
  exact out_ML (pm_structured a m).2

/-- Size of `PmCirc a m`: for `m` large, `2^d ≤ log m³ ≤ m³`, so `m⁶ (2^d + 4m³ + 1) ≤ 6 m⁹`. -/
theorem pm_size_le {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ((PmCirc a m).size : ℝ) ≤ 6 * (m : ℝ) ^ 9 := by
  obtain ⟨N2, h2⟩ := dSel_bounds ha
  refine ⟨max N2 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hb := h2 m (le_trans (le_max_left _ _) hm)
  have hpos : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hlog : Real.log ((m : ℝ) ^ 3) ≤ (m : ℝ) ^ 3 - 1 := Real.log_le_sub_one_of_pos hpos
  have hpowR : (2 : ℝ) ^ dSel a m ≤ (m : ℝ) ^ 3 := by linarith [hb.2.2.1]
  have hpow : 2 ^ dSel a m ≤ m ^ 3 := by exact_mod_cast hpowR
  have hm3 : 0 < m ^ 3 := pow_pos (by omega) 3
  have hsz : (PmCirc a m).size ≤ m ^ 6 * (2 ^ dSel a m + 4 * m ^ 3 + 1) :=
    ccsCirc_size_le m (hPow a m) (colStar a m) (dSel a m) (eSel m)
  have hnat : (PmCirc a m).size ≤ 6 * m ^ 9 := by
    calc (PmCirc a m).size ≤ m ^ 6 * (2 ^ dSel a m + 4 * m ^ 3 + 1) := hsz
      _ ≤ m ^ 6 * (6 * m ^ 3) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * m ^ 9 := by ring
  exact_mod_cast hnat

/-- Degree range: `4 ≤ d` gives `16 = 2⁴ ≤ 2^d`; the two real inequalities are part of `dSel_bounds`. -/
theorem pm_degree_range {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      16 ≤ 2 ^ dSel a m ∧ (2 : ℝ) ^ dSel a m ≤ Real.log ((m : ℝ) ^ 3) ∧
      4 * Real.log ((m : ℝ) ^ 3) ≤ (2 * a - 1) * Real.log (Real.log ((m : ℝ) ^ 3)) * (2 : ℝ) ^ dSel a m := by
  obtain ⟨N0, h0⟩ := dSel_bounds ha
  refine ⟨N0, fun m hm => ?_⟩
  obtain ⟨h4, h4log, hlog2, _⟩ := h0 m hm
  refine ⟨?_, hlog2, h4log⟩
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ dSel a m := Nat.pow_le_pow_right (by norm_num) h4

/-- Spread of `P_m`: the colour-coded circuit with the good colouring `colStar` has nonzero null variance and is
`(c, K₀)`-spread (`ccs_spread_of_col`), and its cube function is `PmCube a m` (`pmCirc_cube`). -/
theorem pm_spread {a c : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      0 < nullVar (PmCube a m) ∧ IsSpread (chirpMean m (hPow a m)) (PmCube a m) c K0 := by
  obtain ⟨N1, h1⟩ := colStar_GEta ha
  obtain ⟨N2, h2⟩ := ccs_spread_of_col ha hc
  refine ⟨max N1 N2, fun m hm => ?_⟩
  have hG := h1 m (le_trans (le_max_left _ _) hm)
  have key := h2 m (le_trans (le_max_right _ _) hm) (colStar a m) hG
  have hP : cubeFn (ccsCirc m (hPow a m) (colStar a m) (dSel a m) (eSel m)) = PmCube a m := pmCirc_cube a m
  rw [hP] at key
  exact key

end GwExponent.Algebra
