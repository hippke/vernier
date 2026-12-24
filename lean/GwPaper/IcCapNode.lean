-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcCapM2

/-!
# Ic: soundness of one capped node

Package `IcCapNode`. With `Lc/Q ≤ e^{-tn/td} ≤ Ec/Q` (`Q = 2^128`):
* `ic_capCore_sound`: `min 1 (capUpper nCells (1/100) (2(a/B)) (2(tn/td)) J) ≤ icCapCore Lc Ec tn td J a B / Q`.
* `ic_capNode_sound`: the same at the orientation node `λ = lamOf D (k/M)` (`Rdepth D · 5/32 = Cn/Cd`) for
  `icCapNode … k`.

## Proof plan
* `ic_capCore_sound`. Unfold `icCapCore`; `cases hok : icCapOk tn td J a B`.
  - `false`: the value is `Q`, `Q/Q = 1` (`icn_sQ_pos`), `min_le_left`.
  - `true`: `ic_capOk_spec hok` gives the five inequalities. Put `λ = 2(a/B)`, `t = 2(tn/td)`.
    (i) `capCond λ t J` (unfold `capCond`): `0 ≤ λ`, `0 ≤ t` by `positivity`; `λt/4 < (J+1)(J+2)`,
    `t ≤ J+3`, `λt < (J+2)(J+3)` from the natural inequalities (`exact_mod_cast`, `div_lt_iff₀`, `field_simp`).
    So `capUpper … = (1 - m) + α m + √(α(1-α)) √(MM/N)` (`unfold capUpper; rw [if_pos hcond]`), with
    `m = cdfLo + lrLo · chiSf 1 t`, `MM = sqUp + lrUp² chiSf 1 t`, `α = 1/100`, `N = nCells`.
    (ii) `(1 - m) + α m = 1 - (99/100) m ≤ 1 - (99/100) mL/(S Q²)` by `ic_meanLo_sound`.
    (iii) `√(α(1-α)) √(MM/N) = √(99/10^4 · MM/N)` (`Real.sqrt_mul'`/`Real.sqrt_mul`, `norm_num`)
    `≤ √(U/Q²) = √U/Q` with `U = ⌊99 MU/(10^4 N S)⌋ + 1 ≥ 99 MU/(10^4 N S)` (`GwQ5.le_div_succ`) and
    `MM ≤ MU/(S Q²)` (`ic_m2Up_sound`); `Real.sqrt_le_sqrt`, `Real.sqrt_div'`/`Real.sqrt_sq` for `√(Q²) = Q`;
    then `√U ≤ icSqrtUp U` (`ic_sqrt_le_sqrtUp`).
    (iv) `1 - (99/100) mL/(S Q²) ≤ (Q - ⌊99 mL/(100 S Q)⌋)/Q` with truncated subtraction: if `⌊…⌋ ≤ Q` use
    `Nat.cast_sub` and `GwQ5.div_le_div'`; otherwise the left side is `≤ 0` (as `⌊99 mL/(100SQ)⌋ > Q` gives
    `(99/100) mL/(S Q²) ≥ 1`) and the right side is `0`.
    (v) `min 1 x ≤ min 1 y ≤ …`: `Nat.min` as `min` (`Nat.min_def` / `Nat.cast_min`), `min_le_min_left`,
    `Nat.cast_add`, `add_div`.
* `ic_capNode_sound`: unfold `icCapNode`; `GwQ5.mu_eqG D Cn Cd M k hM hCd hC` gives `lamOf D (k/M) = 2(a/B)`
  (`B = Cd M⁴ > 0`); `cases` on `Nat.blt a (muCut * B)`: `true` → `ic_capCore_sound`; `false` → value `Q`, `min_le_left`.
-/

open Real Finset

namespace GwPaper.Ik

private lemma icn_sQ_pos : 0 < GwQ9.sQ := by
  unfold GwQ9.sQ; rw [Nat.pow_eq]; positivity

/-- Abstract form of steps (ii)-(v): all numerics symbolic. -/
private lemma icn_core (Q S N mL MU r : ℕ) (m MM : ℝ) (hQ : 0 < Q) (hS : 0 < S) (hN : 0 < N)
    (hr : Real.sqrt ((99 * MU / (10 ^ 4 * N * S) + 1 : ℕ) : ℝ) ≤ (r : ℝ))
    (hm : (mL : ℝ) / ((S : ℝ) * ((Q : ℝ) * (Q : ℝ))) ≤ m)
    (hMM : MM ≤ (MU : ℝ) / ((S : ℝ) * ((Q : ℝ) * (Q : ℝ)))) :
    min 1 ((1 - m) + 1 / 100 * m + Real.sqrt (1 / 100 * (1 - 1 / 100)) * Real.sqrt (MM / (N : ℝ))) ≤
      ((Nat.min Q (Q - 99 * mL / (100 * S * Q) + r) : ℕ) : ℝ) / (Q : ℝ) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Nat.cast_min, ← min_div_div_right hQ'.le, div_self hQ'.ne']
  refine min_le_min le_rfl ?_
  rw [Nat.cast_add, add_div]
  have h1 : (1 - m) + 1 / 100 * m ≤ (((Q - 99 * mL / (100 * S * Q) : ℕ) : ℝ)) / (Q : ℝ) := by
    set f : ℕ := 99 * mL / (100 * S * Q) with hf
    have hfle : (f : ℝ) ≤ 99 * (mL : ℝ) / (100 * S * Q) := by
      have := GwQ5.div_le_div' (99 * mL) (100 * S * Q)
      push_cast at this
      exact this
    have hmL : (mL : ℝ) ≤ m * (S * (Q * Q)) := by
      rw [div_le_iff₀ (by positivity)] at hm; exact hm
    have hfm : (f : ℝ) ≤ 99 / 100 * m * Q := by
      calc (f : ℝ) ≤ 99 * (mL : ℝ) / (100 * S * Q) := hfle
        _ ≤ 99 * (m * (S * (Q * Q))) / (100 * S * Q) := by gcongr
        _ = 99 / 100 * m * Q := by field_simp
    by_cases hfQ : f ≤ Q
    · rw [Nat.cast_sub hfQ, le_div_iff₀ hQ']
      nlinarith
    · push Not at hfQ
      rw [Nat.sub_eq_zero_of_le hfQ.le]
      simp only [Nat.cast_zero, zero_div]
      have h3 : (Q : ℝ) < f := by exact_mod_cast hfQ
      have h4 : (Q : ℝ) < 99 / 100 * m * Q := lt_of_lt_of_le h3 hfm
      have h2 : 1 < 99 / 100 * m := by
        by_contra hc; push Not at hc; nlinarith
      linarith
  have h2 : Real.sqrt (1 / 100 * (1 - 1 / 100)) * Real.sqrt (MM / (N : ℝ)) ≤ (r : ℝ) / (Q : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 100 * (1 - 1 / 100))]
    set U : ℕ := 99 * MU / (10 ^ 4 * N * S) + 1 with hU
    have hUle : ((99 * MU : ℕ) : ℝ) / ((10 ^ 4 * N * S : ℕ) : ℝ) ≤ (U : ℝ) :=
      GwQ5.le_div_succ (99 * MU) (10 ^ 4 * N * S) (by positivity)
    push_cast at hUle
    have hle : 1 / 100 * (1 - 1 / 100) * (MM / (N : ℝ)) ≤ (U : ℝ) / ((Q : ℝ) ^ 2) := by
      calc 1 / 100 * (1 - 1 / 100) * (MM / (N : ℝ))
          ≤ 1 / 100 * (1 - 1 / 100) * ((MU : ℝ) / ((S : ℝ) * ((Q : ℝ) * (Q : ℝ))) / N) := by gcongr
        _ = (99 * (MU : ℝ) / (10 ^ 4 * N * S)) / ((Q : ℝ) ^ 2) := by field_simp; norm_num; ring
        _ ≤ (U : ℝ) / ((Q : ℝ) ^ 2) := by
          gcongr
          norm_num at hUle ⊢
          exact hUle
    calc Real.sqrt (1 / 100 * (1 - 1 / 100) * (MM / (N : ℝ))) ≤ Real.sqrt ((U : ℝ) / ((Q : ℝ) ^ 2)) :=
          Real.sqrt_le_sqrt hle
      _ = Real.sqrt U / Q := by
          rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hQ'.le]
      _ ≤ (r : ℝ) / Q := by gcongr
  linarith

theorem ic_capCore_sound (Lc Ec tn td J a B : ℕ) (hB : 0 < B) (htd : 0 < td)
    (hLc : (Lc : ℝ) / (GwQ9.sQ : ℝ) ≤ Real.exp (-((tn : ℝ) / td)))
    (hEc : Real.exp (-((tn : ℝ) / td)) ≤ (Ec : ℝ) / (GwQ9.sQ : ℝ)) :
    min 1 (capUpper nCells (1 / 100) (2 * ((a : ℝ) / B)) (2 * ((tn : ℝ) / td)) J) ≤
      (icCapCore Lc Ec tn td J a B : ℝ) / (GwQ9.sQ : ℝ) := by
  have hQ : 0 < GwQ9.sQ := icn_sQ_pos
  have hQ' : (0 : ℝ) < (GwQ9.sQ : ℝ) := by exact_mod_cast hQ
  unfold icCapCore
  cases hok : icCapOk tn td J a B
  · rw [Bool.cond_false, div_self hQ'.ne']
    exact min_le_left _ _
  · rw [Bool.cond_true]
    obtain ⟨hz, hx, hy, hτ, hJ⟩ := ic_capOk_spec hok
    have hBr : (0 : ℝ) < B := by exact_mod_cast hB
    have htdr : (0 : ℝ) < td := by exact_mod_cast htd
    have hcond : capCond (2 * ((a : ℝ) / B)) (2 * ((tn : ℝ) / td)) J := by
      unfold capCond
      refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
      · have : ((a * tn : ℕ) : ℝ) < (((J + 1) * (J + 2) * B * td : ℕ) : ℝ) := by exact_mod_cast hz
        push_cast at this
        have e : 2 * ((a : ℝ) / B) * (2 * ((tn : ℝ) / td)) / 4 = (a * tn) / (B * td) := by
          field_simp; ring
        rw [e, div_lt_iff₀ (by positivity)]
        linarith
      · have : ((2 * tn : ℕ) : ℝ) ≤ (((J + 3) * td : ℕ) : ℝ) := by exact_mod_cast hx
        push_cast at this
        have e : 2 * ((tn : ℝ) / td) = (2 * tn) / td := by ring
        rw [e, div_le_iff₀ htdr]
        linarith
      · have : ((4 * a * tn : ℕ) : ℝ) < (((J + 2) * (J + 3) * B * td : ℕ) : ℝ) := by exact_mod_cast hy
        push_cast at this
        have e : 2 * ((a : ℝ) / B) * (2 * ((tn : ℝ) / td)) = (4 * a * tn) / (B * td) := by
          field_simp; ring
        rw [e, div_lt_iff₀ (by positivity)]
        linarith
    unfold capUpper
    rw [if_pos hcond]
    have hm := ic_meanLo_sound Lc Ec tn td J a B hB htd rfl rfl hLc hEc
    have hMM := ic_m2Up_sound Ec tn td J a B hB htd hok rfl rfl hEc
    have hN : 0 < nCells := by unfold nCells GwQ2.nCells; norm_num
    exact icn_core GwQ9.sQ GwQ5.sP nCells _ _ _ _ _ hQ GwQ5.sP_pos hN (ic_sqrt_le_sqrtUp _) hm hMM

theorem ic_capNode_sound (D : ℝ) (Lc Ec tn td J muCut Cn Cd M k : ℕ) (hM : 0 < M) (hCd : 0 < Cd)
    (htd : 0 < td) (hC : GwQ1.Rdepth D * 5 / 32 = (Cn : ℝ) / Cd)
    (hLc : (Lc : ℝ) / (GwQ9.sQ : ℝ) ≤ Real.exp (-((tn : ℝ) / td)))
    (hEc : Real.exp (-((tn : ℝ) / td)) ≤ (Ec : ℝ) / (GwQ9.sQ : ℝ)) :
    min 1 (capUpper nCells (1 / 100) (GwQ1.lamOf D ((k : ℝ) / (M : ℝ))) (2 * ((tn : ℝ) / td)) J) ≤
      (icCapNode Lc Ec tn td J muCut Cn Cd M k : ℝ) / (GwQ9.sQ : ℝ) := by
  have hQ' : (0 : ℝ) < (GwQ9.sQ : ℝ) := by exact_mod_cast icn_sQ_pos
  have hmu := GwQ5.mu_eqG D Cn Cd M k hM hCd hC
  have hlam : GwQ1.lamOf D ((k : ℝ) / (M : ℝ)) =
      2 * (((Cn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4) : ℕ) : ℝ) / ((Cd * M ^ 4 : ℕ) : ℝ)) := by
    rw [← hmu]; ring
  rw [hlam]
  simp only [icCapNode]
  cases hb : Nat.blt (Cn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4)) (muCut * (Cd * M ^ 4))
  · rw [Bool.cond_false, div_self hQ'.ne']
    exact min_le_left _ _
  · rw [Bool.cond_true]
    exact ic_capCore_sound Lc Ec tn td J _ _ (by positivity) htd hLc hEc

end GwPaper.Ik
