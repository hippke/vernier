-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSFinal
import GwExponent.Algebra.CCSSizeCC
import GwExponent.Algebra.StrMain

/-!
# Part CCS headlines: a structured circuit that is a spread detector (package `CCSMain`)

Source: `CCSPREAD.md` (Thm A, Cor A, Prop 3.2, Cor 4, "Tightness statement"),
with the deviations of the design report.

Headlines (all for the Boolean chirp, `n = m³`, `h = hPow a m = (log n)^a`, `K₀ = 3 · 729 · Cbox8`):
* `ccs_exists` (**non-vacuity of part Str**): for `a > 1/2`, `c > 0` and all large `m` there are a circuit `C` and
  a split rule `sp` with `StructuredSyn C sp`, `Structured C sp`, `0 < nullVar (cubeFn C)`, `(c, K₀)`-spread, and
  `size C ≤ 6 m⁹ = 6 n³` (the formula `ccExpr`; the notes' `O(n² polylog)` shared front end is not formalised).
* `ccs_two_sided`: with `str_lower_asymp`: for all large `m`, the least size `s*` of a structured `(c, K₀)`-spread
  chirp detector with positive null variance satisfies `n^(2-ε)/K₀ < s* ≤ 6 n³` (both sides stated: existence with
  size `≤ 6 n³`, and the lower bound for every such circuit).
* `cc_lower_asymp_premise`: the premise of `cc_lower_asymp` is satisfied (labels `univ.toList`, weights `1`, matched
  forms, addresses `colAddr`, `d = dSel a m`, `e = eSel m`).
* `ccs_residue_of_GEta`: the residue-class colouring of the notes, with (G_η) as the one named hypothesis
  (Kusmin-Landau route, CCSPREAD Prop 3.1, not formalised here): structured, positive null variance, spread with the
  explicit constant `ccsUp/ccsLow`.

Proof plan.
* `ccs_exists`: `ccs_spread_asymp ha hc` gives `N1` and `col`; `dSel_bounds ha` gives `N2` with `2^d ≤ L`;
  `N0 = max (max N1 N2) 2`. `C = ccsCirc m (hPow a m) col d e`, `sp = trieSplit (colAddr m col e) (d + e)`;
  `cc_structured` with `colAddr_inj`, `colAddr_lt` (`eSel_spec`); `structured_of_syn`. Size: `ccsCirc_size_le`
  and `2^d ≤ L = log(m³) ≤ m³` (`Real.log_le_sub_one_of_pos`, cast `2^d ≤ m³` via `Nat.cast_le`/`exact_mod_cast`),
  so `size ≤ m⁶ (5 m³ + 1) ≤ 6 m⁹` (`m ≥ 1`; `push_cast`, `nlinarith`).
* `ccs_two_sided`: `ccs_exists ha hc` (`N1`) and `str_lower_asymp (by linarith : 0 < a) hc hε` (`N2`),
  `N0 = max N1 N2`; the second conjunct is `hN2 m _ C sp K0 K0_pos hS hσ hsp`.
* `cc_lower_asymp_premise`: from `ccs_spread_asymp` with the data above, `colAddr_inj`, `colAddr_lt`, `eSel_spec`;
  unfold `ccsCirc`.
* `ccs_residue_of_GEta`: `ccs_chirp_spread_of_GEta` with `addr = colAddr m (resCol m d) e`, plus `cc_structured`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem ccs_exists {a c : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∃ (C : Circuit (CIdx m)) (sp : Finset (CIdx m) → Finset (CIdx m)),
      StructuredSyn C sp ∧ Structured C sp ∧ 0 < nullVar (cubeFn C) ∧
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K0 ∧ (C.size : ℝ) ≤ 6 * (m : ℝ) ^ 9 := by
  obtain ⟨N1, hN1⟩ := ccs_spread_asymp ha hc
  obtain ⟨N2, hN2⟩ := dSel_bounds ha
  refine ⟨max (max N1 N2) 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm1' : N1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2' : N2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  obtain ⟨col, hnull, hspr⟩ := hN1 m hm1'
  obtain ⟨-, -, hD, -⟩ := hN2 m hm2'
  have hE := eSel_spec m
  have hstr : StructuredSyn (ccsCirc m (hPow a m) col (dSel a m) (eSel m))
      (trieSplit (colAddr m col (eSel m)) (dSel a m + eSel m)) :=
    cc_structured (Finset.univ : Finset (Label m)).toList (fun _ => (1 : ℝ)) (chirpMean m (hPow a m))
      (colAddr m col (eSel m)) (dSel a m) (eSel m) (colAddr_inj m col hE)
      (colAddr_lt m (dSel a m) col hE)
  refine ⟨ccsCirc m (hPow a m) col (dSel a m) (eSel m),
    trieSplit (colAddr m col (eSel m)) (dSel a m + eSel m), hstr, structured_of_syn hstr,
    hnull, hspr, ?_⟩
  -- size: `size ≤ m⁶ (2^d + 4m³ + 1)` and `2^d ≤ log m³ ≤ m³`
  have hsz := ccsCirc_size_le m (hPow a m) col (dSel a m) (eSel m)
  have hsz' : ((ccsCirc m (hPow a m) col (dSel a m) (eSel m)).size : ℝ) ≤
      (m : ℝ) ^ 6 * ((2 : ℝ) ^ dSel a m + 4 * (m : ℝ) ^ 3 + 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr hsz
    push_cast at this
    exact this
  have hm3 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hone : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm3
  have hlog : Real.log ((m : ℝ) ^ 3) ≤ (m : ℝ) ^ 3 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)
    linarith
  have h2 : (2 : ℝ) ^ dSel a m + 4 * (m : ℝ) ^ 3 + 1 ≤ 6 * (m : ℝ) ^ 3 := by
    linarith
  calc ((ccsCirc m (hPow a m) col (dSel a m) (eSel m)).size : ℝ)
      ≤ (m : ℝ) ^ 6 * ((2 : ℝ) ^ dSel a m + 4 * (m : ℝ) ^ 3 + 1) := hsz'
    _ ≤ (m : ℝ) ^ 6 * (6 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6 * (m : ℝ) ^ 9 := by ring

theorem ccs_two_sided {a c ε : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      (∃ (C : Circuit (CIdx m)) (sp : Finset (CIdx m) → Finset (CIdx m)),
        Structured C sp ∧ 0 < nullVar (cubeFn C) ∧ IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K0 ∧
        (C.size : ℝ) ≤ 6 * (m : ℝ) ^ 9) ∧
      (∀ (C : Circuit (CIdx m)) (sp : Finset (CIdx m) → Finset (CIdx m)), Structured C sp →
        0 < nullVar (cubeFn C) → IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K0 →
        ((m : ℝ) ^ 3) ^ (2 - ε) < K0 * C.size) := by
  obtain ⟨N1, hN1⟩ := ccs_exists ha hc
  obtain ⟨N2, hN2⟩ := str_lower_asymp (a := a) (c := c) (ε := ε) (by linarith) hc hε
  refine ⟨max N1 N2, fun m hm => ⟨?_, ?_⟩⟩
  · obtain ⟨C, sp, -, hS, hσ, hsp, hsz⟩ := hN1 m (le_trans (le_max_left _ _) hm)
    exact ⟨C, sp, hS, hσ, hsp, hsz⟩
  · intro C sp hS hσ hsp
    exact hN2 m (le_trans (le_max_right _ _) hm) C sp K0 K0_pos hS hσ hsp

theorem cc_lower_asymp_premise {a c : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∃ (l : List (Label m)) (wt : Label m → ℝ) (al : Label m → CIdx m → ℝ) (addr : CIdx m → ℕ) (d e : ℕ),
        Function.Injective addr ∧ (∀ i, addr i < 2 ^ (d + e)) ∧
        0 < nullVar (cubeFn (ccExpr l wt al addr d e).toCirc) ∧
        IsSpread (chirpMean m (hPow a m)) (cubeFn (ccExpr l wt al addr d e).toCirc) c K0 := by
  obtain ⟨N0, hN0⟩ := ccs_spread_asymp ha hc
  refine ⟨N0, fun m hm => ?_⟩
  obtain ⟨col, hnull, hspr⟩ := hN0 m hm
  have hE := eSel_spec m
  exact ⟨(Finset.univ : Finset (Label m)).toList, fun _ => (1 : ℝ), chirpMean m (hPow a m),
    colAddr m col (eSel m), dSel a m, eSel m, colAddr_inj m col hE, fun i => colAddr_lt m (dSel a m) col hE i,
    hnull, hspr⟩

theorem ccs_residue_of_GEta (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) {d e : ℕ} (hd : 4 ≤ d)
    (he : 2 * m ^ 3 ≤ 2 ^ e) {η c : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hG : GEta (chirpMean m h) (colAddr m (resCol m d) e) d e η (h ^ 2))
    (hℓ : 0 < ccsLow (2 ^ d) ((m : ℝ) ^ 6) η) (hc : 0 ≤ c)
    (hamp : c ^ 2 * (m : ℝ) ^ 6 ≤ (h ^ 2 / (2 : ℝ) ^ d) ^ (2 ^ d) * ccsLow (2 ^ d) ((m : ℝ) ^ 6) η) :
    StructuredSyn (ccsCirc m h (resCol m d) d e) (trieSplit (colAddr m (resCol m d) e) (d + e)) ∧
      0 < nullVar (cubeFn (ccsCirc m h (resCol m d) d e)) ∧
      IsSpread (chirpMean m h) (cubeFn (ccsCirc m h (resCol m d) d e)) c
        (ccsUp (2 ^ d) ((m : ℝ) ^ 6) η CF / ccsLow (2 ^ d) ((m : ℝ) ^ 6) η) := by
  obtain ⟨hnull, hspr⟩ := ccs_chirp_spread_of_GEta m hm hh (colAddr m (resCol m d) e) hd hη0 hη1 hG hℓ hc hamp
  exact ⟨cc_structured (Finset.univ : Finset (Label m)).toList (fun _ => (1 : ℝ)) (chirpMean m h)
    (colAddr m (resCol m d) e) d e (colAddr_inj m (resCol m d) he) (colAddr_lt m d (resCol m d) he),
    hnull, hspr⟩

end GwExponent.Algebra
