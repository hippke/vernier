-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CiPopExp
import GwQ5.Node

/-!
# CiPopNode: soundness of one node of the checker at `t = 130.73`, `D = 140` (package of part Ci)

* `ci_node_sound`: `ciNode M J k / (sP · 2^64) ≤ wsum (λ(140, k/M)/2) (xThr/2) J`.
* `ci_Bnd_lower`: `(ciLfix/2^128) (13273/200 + ciNode M J k/(sP·2^64)) ≤ Bnd J xThr (λ(140, k/M))`
  (`13273/200 = 1 + xThr/2`).

## Proof plan
Line-by-line port of `GwQ5.node_soundG` and `GwQ5.Bnd_lowerG` (GwQ5/Node.lean), replacing
`tThr ↦ xThr`, `607963/10000 ↦ 13073/200` (`tn := 13073`, `td := 200`), `617963/10000 ↦ 13273/200`,
`u2 ↦ ciU2`, `Lfix ↦ ciLfix`, `Cn/Cd ↦ 5913/98`, `D ↦ 140`:
* `hμ := GwQ5.mu_eqG 140 5913 98 M k hM (by norm_num) ci_rdepth140`;
* `hτ : xThr / 2 = ((13073 : ℕ) : ℝ) / ((200 : ℕ) : ℝ)` from `ci_xThr_half`;
* `hF1` from `GwQ1.chiSf_le_one` and `GwQ1.chiSf_eq_sum_poisW` (as in GwQ5);
* starting value `hx` from `GwQ5.powUp_sound GwQ5.sP_pos 40 GwQ5.Ed m GwQ5.sP` with `GwQ5.exp_delta`;
* `hu` from `ci_u2_le` (`Nat.factorial 2 = 2`);
* `GwQ5.loop_sound (tn := 13073) (td := 200) (q := 2 ^ 64)` gives `ci_node_sound` (`ciNode` unfolds by `rfl`/`unfold ciNode`
  to the `loop` call with `a`, `B` as in `mu_eqG`).
* `ci_Bnd_lower`: `GwQ5.Bnd_eq_wsum`, `ci_exp_tau`, `ci_node_sound`, `1 + xThr/2 = 13273/200`, `mul_le_mul`.

-/

open Real Finset

noncomputable section

namespace GwPaper.Cr

/-- Generic node soundness (port of the body of `GwQ5.node_soundG`), for any `μ = a/B` with `F1` bounds. -/
lemma ci_node_aux (a B J : ℕ) (hB : 0 < B) (μ τ : ℝ) (hμ : μ = (a : ℝ) / B)
    (hτ : τ = xThr / 2)
    (hF1 : ∀ i : ℕ, ∑ l ∈ range (i + 1), GwQ1.poisW μ l ≤ 1) :
    ((GwQ5.loop GwQ5.sP a B 13073 200 J 0
        (GwQ5.powUp GwQ5.sP 40 GwQ5.Ed (a * 2 ^ 28 / B) GwQ5.sP) 0 ciU2 0 : ℕ) : ℝ) /
      ((GwQ5.sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ)) ≤ GwQ5.wsum μ τ J := by
  have hsP := GwQ5.sP_pos
  have hs' : (0 : ℝ) < GwQ5.sP := by exact_mod_cast hsP
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hτ' : τ = ((13073 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := by
    rw [hτ, ci_xThr_half]; norm_num
  have hx : GwQ1.poisW μ 0 ≤ (GwQ5.powUp GwQ5.sP 40 GwQ5.Ed (a * 2 ^ 28 / B) GwQ5.sP : ℝ) / GwQ5.sP := by
    have hp0 : GwQ1.poisW μ 0 = Real.exp (-μ) := by unfold GwQ1.poisW; simp
    have hdm : (1 / 2 ^ 28 : ℝ) * ((a * 2 ^ 28 / B : ℕ) : ℝ) ≤ μ := by
      have h1 : ((a * 2 ^ 28 / B : ℕ) : ℝ) ≤ ((a * 2 ^ 28 : ℕ) : ℝ) / (B : ℝ) :=
        GwQ5.div_le_div' _ _
      rw [hμ]
      calc (1 / 2 ^ 28 : ℝ) * ((a * 2 ^ 28 / B : ℕ) : ℝ)
          ≤ (1 / 2 ^ 28 : ℝ) * (((a * 2 ^ 28 : ℕ) : ℝ) / (B : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (a : ℝ) / B := by push_cast; field_simp; ring
    have key := GwQ5.powUp_sound hsP 40 GwQ5.Ed (a * 2 ^ 28 / B) GwQ5.sP (σ := 1 / 2 ^ 28) (z := 1)
      (by positivity) (by norm_num) GwQ5.exp_delta (by rw [div_self hs'.ne'])
    rw [hp0]
    calc Real.exp (-μ) ≤ Real.exp (-(1 / 2 ^ 28 * ((a * 2 ^ 28 / B : ℕ) : ℝ))) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 * Real.exp (-(1 / 2 ^ 28 * ((a * 2 ^ 28 / B : ℕ) : ℝ))) := (one_mul _).symm
      _ ≤ _ := key
  have hF0 : ∑ l ∈ range 0, GwQ1.poisW μ l ≤ ((0 : ℕ) : ℝ) / GwQ5.sP := by simp
  have hu : (ciU2 : ℝ) / ((2 ^ 64 : ℕ) : ℝ) ≤ τ ^ (0 + 2) / ((0 + 2).factorial : ℝ) := by
    have e : τ ^ (0 + 2) / ((0 + 2).factorial : ℝ) = (xThr / 2) ^ 2 / 2 := by
      rw [hτ]; norm_num [Nat.factorial]
    rw [e]; exact ci_u2_le
  have hacc : ((0 : ℕ) : ℝ) / ((GwQ5.sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ)) ≤ GwQ5.wsum μ τ 0 := by
    have : GwQ5.wsum μ τ 0 = 0 := by unfold GwQ5.wsum; rw [Finset.sum_range_zero]
    rw [this, Nat.cast_zero, zero_div]
  have key := GwQ5.loop_sound (s := GwQ5.sP) (a := a) (B := B) (tn := 13073) (td := 200) (q := 2 ^ 64)
    hsP hB (by norm_num) (by positivity) hμ hτ' hF1 J 0
    (GwQ5.powUp GwQ5.sP 40 GwQ5.Ed (a * 2 ^ 28 / B) GwQ5.sP) 0 ciU2 0 hx hF0 hu hacc
  rw [zero_add] at key
  exact key

theorem ci_node_sound (M J k : ℕ) (hM : 0 < M) :
    (ciNode M J k : ℝ) / ((GwQ5.sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ)) ≤
      GwQ5.wsum (GwQ1.lamOf 140 ((k : ℝ) / (M : ℝ)) / 2) (xThr / 2) J := by
  have hB0 : 0 < 98 * M ^ 4 := by positivity
  have hμ := GwQ5.mu_eqG 140 5913 98 M k hM (by norm_num) ci_rdepth140
  have hF1 : ∀ i : ℕ, ∑ l ∈ range (i + 1), GwQ1.poisW (GwQ1.lamOf 140 ((k : ℝ) / (M : ℝ)) / 2) l ≤ 1 := by
    intro i
    have hl := GwQ1.lamOf_nonneg 140 ((k : ℝ) / (M : ℝ))
    have := GwQ1.chiSf_le_one i (t := 2 * (GwQ1.lamOf 140 ((k : ℝ) / (M : ℝ)) / 2)) (by linarith)
    rwa [GwQ1.chiSf_eq_sum_poisW,
      show 2 * (GwQ1.lamOf 140 ((k : ℝ) / (M : ℝ)) / 2) / 2 = GwQ1.lamOf 140 ((k : ℝ) / (M : ℝ)) / 2 by ring] at this
  exact ci_node_aux (5913 * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4)) (98 * M ^ 4) J hB0 _ _ hμ rfl hF1

theorem ci_Bnd_lower (M J k : ℕ) (hM : 0 < M) :
    (ciLfix : ℝ) / 2 ^ 128 * (13273 / 200 + (ciNode M J k : ℝ) / ((GwQ5.sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ))) ≤
      GwQ1.Bnd J xThr (GwQ1.lamOf 140 ((k : ℝ) / (M : ℝ))) := by
  rw [GwQ5.Bnd_eq_wsum]
  have h1 := ci_exp_tau
  have h2 := ci_node_sound M J k hM
  have hτ1 : 1 + xThr / 2 = 13273 / 200 := by rw [ci_xThr_half]; norm_num
  rw [hτ1]
  have hn : (0 : ℝ) ≤ (ciNode M J k : ℝ) / ((GwQ5.sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ)) := by positivity
  exact mul_le_mul h1 (by linarith) (by positivity) (Real.exp_pos _).le

end GwPaper.Cr
