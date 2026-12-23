-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSShift
import GwExponent.Algebra.CCSMoment
import GwExponent.Algebra.CCSNull

/-!
# Cor A: the colour-coded product is a spread detector under (G_η) and (F) (package `CCSThmA`)

**Statement** (CCSPREAD.md sect. 2, Cor A, generic). Under the hypotheses of Thm A (`ccs_shift_bounds`), if moreover
`ℓ = ccsLow D N η > 0`, `c ≥ 0` and `c² N ≤ (H/D)^D ℓ`, then the compiled circuit
`ccExpr univ.toList 1 μ addr d e` has positive null variance and is `(c, U/ℓ)`-spread, `U = ccsUp D N η C_F`.

Proof plan.
* Put `A = (H/2^d)^(2^d) > 0` (`pow_pos`, `div_pos`), `r θ = ccPoly … (μ θ)`; `ccs_shift_bounds` gives
  `A ℓ ≤ r θ ≤ A U`; `moment_of_bounds` gives `A ℓ ≤ eθ r` and `eθ r² ≤ (U/ℓ)(eθ r)²`.
* `ccs_nullVar` (CCSNull, copy of `cc_nullVar`) + `ccVar_univ_eq`: `nullVar = N · eθ r > 0` (`mul_pos`, `Fintype.card_pos`).
* `ccs_isSpread_iff` (CCSNull, copy of `cc_isSpread_iff`): second conjunct is the moment bound. First: `c √(N g) ≤ g` with `g = eθ r > 0`:
  `Real.sqrt_le_sqrt`-free route: `c √(N g) = √(c² N g)` (`Real.sqrt_mul_self`, `Real.sqrt_mul`, `c ≥ 0`) and
  `c² N g ≤ g · g` (from `c² N ≤ A ℓ ≤ g`, `mul_le_mul_of_nonneg_right`), so `√(c² N g) ≤ √(g²) = g`
  (`Real.sqrt_le_sqrt`, `Real.sqrt_sq`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The square-root step of Cor A: if `c ≥ 0`, `N ≥ 0`, `g > 0` and `c² N ≤ g`, then `c √(N g) ≤ g`.
Squaring: `(c √(N g))² = c² N g ≤ g²`, and both sides are nonnegative. -/
private lemma ccsA_sqrt_step {c N g : ℝ} (hc : 0 ≤ c) (hN : 0 ≤ N) (hg : 0 < g) (hB : c ^ 2 * N ≤ g) :
    c * Real.sqrt (N * g) ≤ g := by
  have hs : Real.sqrt (N * g) ^ 2 = N * g := Real.sq_sqrt (mul_nonneg hN hg.le)
  have hs0 : 0 ≤ Real.sqrt (N * g) := Real.sqrt_nonneg _
  have hcs : 0 ≤ c * Real.sqrt (N * g) := mul_nonneg hc hs0
  have key : (c * Real.sqrt (N * g)) ^ 2 ≤ g ^ 2 := by
    calc (c * Real.sqrt (N * g)) ^ 2 = (c ^ 2 * N) * g := by rw [mul_pow, hs]; ring
      _ ≤ g * g := mul_le_mul_of_nonneg_right hB hg.le
      _ = g ^ 2 := by ring
  nlinarith [key, hcs, hg]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem ccs_spread_of_overlap [Nonempty Θ] (μ : Θ → ι → ℝ) (addr : ι → ℕ) {d e : ℕ} (hd : 4 ≤ d)
    {η H CF c : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hH : 0 < H)
    (hnorm : ∀ θ, ovl (μ θ) (μ θ) = H) (hG : GEta μ addr d e η H)
    (hF : ∀ θs : Θ, ∑ θ, ovl (μ θs) (μ θ) ^ 16 ≤ CF * H ^ 16)
    (hℓ : 0 < ccsLow (2 ^ d) (Fintype.card Θ) η) (hc : 0 ≤ c)
    (hamp : c ^ 2 * (Fintype.card Θ : ℝ) ≤ (H / (2 : ℝ) ^ d) ^ (2 ^ d) * ccsLow (2 ^ d) (Fintype.card Θ) η) :
    0 < nullVar (cubeFn (ccExpr (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e).toCirc) ∧
      IsSpread μ (cubeFn (ccExpr (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e).toCirc) c
        (ccsUp (2 ^ d) (Fintype.card Θ) η CF / ccsLow (2 ^ d) (Fintype.card Θ) η) := by
  -- two-sided pointwise bounds on `r θ = ccPoly … (μ θ)` from Thm A
  have hA : 0 < (H / (2 : ℝ) ^ d) ^ (2 ^ d) := pow_pos (div_pos hH (pow_pos two_pos d)) _
  have hbounds := fun θ => ccs_shift_bounds μ addr hd hη0 hη1 hH hnorm hG hF θ
  have hlo : ∀ θ, (H / (2 : ℝ) ^ d) ^ (2 ^ d) * ccsLow (2 ^ d) (Fintype.card Θ) η ≤
      ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e (μ θ) :=
    fun θ => (hbounds θ).1
  have hup : ∀ θ, ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e (μ θ) ≤
      (H / (2 : ℝ) ^ d) ^ (2 ^ d) * ccsUp (2 ^ d) (Fintype.card Θ) η CF :=
    fun θ => (hbounds θ).2
  -- second-moment bounds: `A ℓ ≤ E r` and `E r² ≤ (U/ℓ) (E r)²`
  obtain ⟨hmom1, hmom2⟩ := moment_of_bounds
    (fun θ => ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e (μ θ)) hA hℓ hlo hup
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hg : 0 < eθ (fun θ => ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e (μ θ)) :=
    lt_of_lt_of_le (mul_pos hA hℓ) hmom1
  -- null variance `= N · E r`
  have hnull : nullVar (cubeFn (ccExpr (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e).toCirc)
      = (Fintype.card Θ : ℝ) *
        eθ (fun θ => ccPoly (Finset.univ : Finset Θ).toList (fun _ => (1 : ℝ)) μ addr d e (μ θ)) := by
    rw [ccs_nullVar, ccVar_univ_eq]
  refine ⟨?_, ?_⟩
  · rw [hnull]
    exact mul_pos hN hg
  · rw [ccs_isSpread_iff, ccVar_univ_eq]
    refine ⟨?_, hmom2⟩
    -- first conjunct: `c √(N E r) ≤ E r`, since `c² N ≤ A ℓ ≤ E r`
    exact ccsA_sqrt_step hc (Nat.cast_nonneg _) hg (le_trans hamp hmom1)

end GwExponent.Algebra
