-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcFix

/-!
# Ic: GwQ5's lower node of `Bnd` at a general threshold

Package `IcBndNode`. `ic_bndNode_sound`: for `t = 2τ`, `τ = tn/td`, the node
`λ = lamOf D (k/M)` (`Rdepth D · 5/32 = Cn/Cd`) and `L/2^128 ≤ exp(-τ)`:
`(L/2^128) (1 + τ + icBndNode tn td Cn Cd M J k / (2^512 · 2^64)) ≤ Bnd J t λ`.

## Proof plan
Copy `GwQ5.node_soundG` + `GwQ5.Bnd_lowerG` (GwQ5/Node.lean) with `tThr/2` replaced by `τ = tn/td`:
1. `GwQ5.Bnd_eq_wsum J (2τ) λ` and `2τ/2 = τ`: `Bnd J (2τ) λ = e^{-τ} ((1 + τ) + GwQ5.wsum (λ/2) τ J)`.
2. `GwQ5.mu_eqG D Cn Cd M k hM hCd hC`: `λ/2 = a/B`.
3. Starting values: `poisW (a/B) 0 = exp(-(a/B)) ≤ icExpUp a B / sP` (`ic_expUp_sound`);
   `u0 = ⌊2^64 tn²/(2 td²)⌋`, `u0 / 2^64 ≤ τ²/2 = τ^(0+2)/(0+2)!` (`GwQ5.div_le_div'`, `push_cast`, `field_simp`);
   `F = 0`, `acc = 0`, `wsum _ _ 0 = 0`; `hF1` from `GwQ1.chiSf_le_one` and `GwQ1.chiSf_eq_sum_poisW`
   (as in GwQ5.node_soundG).
4. `GwQ5.loop_sound GwQ5.sP_pos hB0 htd (q := 2^64) … hμ rfl hF1 J 0 (icExpUp a B) 0 u0 0 …`.
5. Multiply by `L/2^128 ≤ e^{-τ}` (`mul_le_mul`, nonnegativity by `positivity`), as in `GwQ5.Bnd_lowerG`.
   Note `((2^64 : ℕ) : ℝ) = 2^64` (`push_cast`).
-/

open Real Finset

namespace GwPaper.Ik

theorem ic_bndNode_sound (D : ℝ) (tn td Cn Cd M J k L : ℕ) (hM : 0 < M) (hCd : 0 < Cd) (htd : 0 < td)
    (hC : GwQ1.Rdepth D * 5 / 32 = (Cn : ℝ) / Cd)
    (hL : (L : ℝ) / 2 ^ 128 ≤ Real.exp (-((tn : ℝ) / td))) :
    (L : ℝ) / 2 ^ 128 * (1 + (tn : ℝ) / td + (icBndNode tn td Cn Cd M J k : ℝ) / ((GwQ5.sP : ℝ) * 2 ^ 64)) ≤
      GwQ1.Bnd J (2 * ((tn : ℝ) / td)) (GwQ1.lamOf D ((k : ℝ) / (M : ℝ))) := by
  have hsP := GwQ5.sP_pos
  have hB0 : 0 < Cd * M ^ 4 := by positivity
  have hμ := GwQ5.mu_eqG D Cn Cd M k hM hCd hC
  have hμ0 : 0 ≤ GwQ1.lamOf D ((k : ℝ) / (M : ℝ)) / 2 := by
    have := GwQ1.lamOf_nonneg D ((k : ℝ) / (M : ℝ)); positivity
  have h2τ : 2 * ((tn : ℝ) / td) / 2 = (tn : ℝ) / td := by ring
  set μ := GwQ1.lamOf D ((k : ℝ) / (M : ℝ)) / 2 with hμdef
  set a := Cn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4) with ha
  set B := Cd * M ^ 4 with hB
  have hF1 : ∀ i : ℕ, ∑ l ∈ range (i + 1), GwQ1.poisW μ l ≤ 1 := by
    intro i
    have := GwQ1.chiSf_le_one i (t := 2 * μ) (by linarith)
    rwa [GwQ1.chiSf_eq_sum_poisW, show 2 * μ / 2 = μ by ring] at this
  have hx : GwQ1.poisW μ 0 ≤ (icExpUp a B : ℝ) / (GwQ5.sP : ℝ) := by
    have hp0 : GwQ1.poisW μ 0 = Real.exp (-μ) := by unfold GwQ1.poisW; simp
    rw [hp0, hμ]
    exact ic_expUp_sound a B hB0
  have hF0 : ∑ l ∈ range 0, GwQ1.poisW μ l ≤ ((0 : ℕ) : ℝ) / (GwQ5.sP : ℝ) := by simp
  have hu : ((2 ^ 64 * tn * tn / (2 * td * td) : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ) ≤
      ((tn : ℝ) / td) ^ (0 + 2) / ((0 + 2).factorial : ℝ) := by
    have h1 : ((2 ^ 64 * tn * tn / (2 * td * td) : ℕ) : ℝ) ≤
        ((2 ^ 64 * tn * tn : ℕ) : ℝ) / ((2 * td * td : ℕ) : ℝ) := GwQ5.div_le_div' _ _
    have htd' : (0 : ℝ) < td := by exact_mod_cast htd
    rw [show Nat.factorial (0 + 2) = 2 from rfl]
    calc ((2 ^ 64 * tn * tn / (2 * td * td) : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ)
        ≤ (((2 ^ 64 * tn * tn : ℕ) : ℝ) / ((2 * td * td : ℕ) : ℝ)) / ((2 ^ 64 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = ((tn : ℝ) / td) ^ (0 + 2) / (((2 : ℕ) : ℝ)) := by
          push_cast; field_simp
  have hacc : ((0 : ℕ) : ℝ) / ((GwQ5.sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ)) ≤
      GwQ5.wsum μ ((tn : ℝ) / td) 0 := by
    have : GwQ5.wsum μ ((tn : ℝ) / td) 0 = 0 := by unfold GwQ5.wsum; rw [Finset.sum_range_zero]
    rw [this, Nat.cast_zero, zero_div]
  have key := GwQ5.loop_sound (s := GwQ5.sP) (a := a) (B := B) (tn := tn) (td := td) (q := 2 ^ 64)
    hsP hB0 htd (by positivity) hμ rfl hF1 J 0 (icExpUp a B) 0 (2 ^ 64 * tn * tn / (2 * td * td)) 0
    hx hF0 hu hacc
  rw [zero_add] at key
  have hnode : (icBndNode tn td Cn Cd M J k : ℝ) / ((GwQ5.sP : ℝ) * 2 ^ 64) ≤
      GwQ5.wsum μ ((tn : ℝ) / td) J := by
    have e : icBndNode tn td Cn Cd M J k =
        GwQ5.loop GwQ5.sP a B tn td J 0 (icExpUp a B) 0 (2 ^ 64 * tn * tn / (2 * td * td)) 0 := rfl
    have hq : ((2 ^ 64 : ℕ) : ℝ) = (2 : ℝ) ^ 64 := Nat.cast_pow 2 64
    rw [e, ← hq]
    exact key
  rw [GwQ5.Bnd_eq_wsum, h2τ]
  have hn : (0 : ℝ) ≤ (icBndNode tn td Cn Cd M J k : ℝ) / ((GwQ5.sP : ℝ) * 2 ^ 64) := by positivity
  have htd' : (0 : ℝ) < td := by exact_mod_cast htd
  exact mul_le_mul hL (by linarith) (by positivity) (Real.exp_pos _).le

end GwPaper.Ik
