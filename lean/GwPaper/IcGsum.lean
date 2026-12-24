-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcFix

/-!
# Ic: the generic `Gsum` node (lower bound of `cdfLo`, upper bound of `1 - cdfLo`)

Package `IcGsum`.
* `ic_cdfLo_eq_Gsum`: `cdfLo λ t J = GwQ9.Gsum (λ/2) (t/2) J`; `ic_one_sub_cdfLo`: `1 - cdfLo λ t J = GwQ9.UBnd J t λ`.
* `ic_gsumNode_sound`: `icGsumNode E tn td a B J / (2^512 · 2^128 · 2^128) ≤ Gsum (a/B) (tn/td) J`
  when `exp(-tn/td) ≤ E/2^128`.
* `ic_detHiNode_sound`: for the node `λ = lamOf D (k/M)` (`Rdepth D · 5/32 = Cn/Cd`),
  `1 - cdfLo λ (2 tn/td) J ≤ 1 - icDetHiNode … k / (2^512 · 2^128 · 2^128)`.

## Proof plan
* `ic_cdfLo_eq_Gsum`: unfold `cdfLo`, `GwQ9.Gsum`, `GwQ1.chiSf`, `GwQ1.tailPoly`; termwise
  (`Finset.sum_congr`), `j + 1 + 1 = j + 2`. `ic_one_sub_cdfLo`: `unfold GwQ9.UBnd cdfLo; rfl` (or `ring`).
* `ic_gsumNode_sound`: copy the proof of `GwQ9.node_sound` (GwQ9/Node.lean) with `sx := GwQ5.sP`,
  `q := GwQ9.sQ` (`GwQ9.sQ_pos`, `GwQ5.sP_pos`), `μ := a/B` (no `mu_eqU` step), `τ := tn/td`, `E` general:
  - `hS1`: `exp(-τ) Σ_{l<i+2} τ^l/l! ≤ 1` from `GwQ1.chiSf_le_one (i+1) (t := 2τ)` (as in GwQ9.node_sound);
  - `hx`: `icExpDn a B / sP ≤ poisW (a/B) 0 = exp(-(a/B))` is `ic_expDn_sound` (`poisW μ 0 = exp(-μ)`, `simp [GwQ1.poisW]`);
  - `hu`, `hP`: the starting values `u1 = ⌊sQ tn/td⌋ + 1 ≥ τ sQ` and `sQ + u1 ≥ (1 + τ) sQ`, exactly as in GwQ9.node_sound;
  - `hacc`: `Gsum _ _ 0 = 0`;
  - conclude with `GwQ9.loopU_sound GwQ5.sP_pos GwQ9.sQ_pos hB htd rfl rfl hE hS1 J 0 …` and `zero_add`.
* `ic_detHiNode_sound`: `GwQ5.mu_eqG D Cn Cd M k hM hCd hC` gives `lamOf D (k/M)/2 = a/B`;
  `ic_cdfLo_eq_Gsum` and `2 (tn/td)/2 = tn/td`; then `ic_gsumNode_sound`; `sub_le_sub_left`.
-/

open Real Finset

namespace GwPaper.Ik

private lemma icg_sQ_pos : 0 < GwQ9.sQ := by
  unfold GwQ9.sQ; rw [Nat.pow_eq]; positivity

theorem ic_cdfLo_eq_Gsum (lam t : ℝ) (J : ℕ) : cdfLo lam t J = GwQ9.Gsum (lam / 2) (t / 2) J := by
  unfold cdfLo GwQ9.Gsum
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold GwQ1.chiSf GwQ1.tailPoly
  rw [show j + 1 + 1 = j + 2 from rfl]

theorem ic_one_sub_cdfLo (lam t : ℝ) (J : ℕ) : 1 - cdfLo lam t J = GwQ9.UBnd J t lam := by
  unfold GwQ9.UBnd cdfLo
  rfl

theorem ic_gsumNode_sound (E tn td a B J : ℕ) (hB : 0 < B) (htd : 0 < td)
    (hE : Real.exp (-((tn : ℝ) / td)) ≤ (E : ℝ) / (GwQ9.sQ : ℝ)) :
    (icGsumNode E tn td a B J : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) ≤
      GwQ9.Gsum ((a : ℝ) / B) ((tn : ℝ) / td) J := by
  have hsX := GwQ5.sP_pos
  have hsQ := icg_sQ_pos
  have hs' : (0 : ℝ) < (GwQ5.sP : ℝ) := by exact_mod_cast hsX
  have hq' : (0 : ℝ) < (GwQ9.sQ : ℝ) := by exact_mod_cast hsQ
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have htd' : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  have hτ0 : (0 : ℝ) ≤ (tn : ℝ) / td := by positivity
  have hS1 : ∀ i : ℕ, Real.exp (-((tn : ℝ) / td)) *
      ∑ l ∈ range (i + 2), ((tn : ℝ) / td) ^ l / (l.factorial : ℝ) ≤ 1 := by
    intro i
    have h := GwQ1.chiSf_le_one (i + 1) (t := 2 * ((tn : ℝ) / td)) (by positivity)
    simp only [GwQ1.chiSf, GwQ1.tailPoly] at h
    rw [show 2 * ((tn : ℝ) / td) / 2 = (tn : ℝ) / td by ring] at h
    exact h
  have hx : (icExpDn a B : ℝ) / (GwQ5.sP : ℝ) ≤ GwQ1.poisW ((a : ℝ) / B) 0 := by
    have hp0 : GwQ1.poisW ((a : ℝ) / B) 0 = Real.exp (-((a : ℝ) / B)) := by
      unfold GwQ1.poisW; simp
    rw [hp0]
    exact ic_expDn_sound a B hB
  have hu : ((tn : ℝ) / td) ^ (0 + 1) / ((0 + 1).factorial : ℝ) ≤
      ((GwQ9.sQ * tn / td + 1 : ℕ) : ℝ) / GwQ9.sQ := by
    have h1 := GwQ9.le_div_succ (GwQ9.sQ * tn) td htd
    rw [le_div_iff₀ hq']
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    calc (tn : ℝ) / td * GwQ9.sQ = ((GwQ9.sQ * tn : ℕ) : ℝ) / td := by push_cast; ring
      _ ≤ _ := h1
  have hP : ∑ l ∈ range (0 + 2), ((tn : ℝ) / td) ^ l / (l.factorial : ℝ) ≤
      ((GwQ9.sQ + (GwQ9.sQ * tn / td + 1) : ℕ) : ℝ) / GwQ9.sQ := by
    have hu' := hu
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hu'
    simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
    rw [Nat.cast_add, add_div, div_self hq'.ne']
    linarith
  have hacc : ((0 : ℕ) : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) ≤
      GwQ9.Gsum ((a : ℝ) / B) ((tn : ℝ) / td) 0 := by
    have : GwQ9.Gsum ((a : ℝ) / B) ((tn : ℝ) / td) 0 = 0 := by
      unfold GwQ9.Gsum; rw [Finset.sum_range_zero]
    rw [this, Nat.cast_zero, zero_div]
  have key := GwQ9.loopU_sound (sx := GwQ5.sP) (q := GwQ9.sQ) (a := a) (B := B) (E := E)
    (tn := tn) (td := td) hsX hsQ hB htd rfl rfl hE hS1 J 0 _ _ _ 0 hx hu hP hacc
  rw [zero_add] at key
  unfold icGsumNode
  exact_mod_cast key

theorem ic_detHiNode_sound (D : ℝ) (E tn td Cn Cd M J k : ℕ) (hM : 0 < M) (hCd : 0 < Cd) (htd : 0 < td)
    (hC : GwQ1.Rdepth D * 5 / 32 = (Cn : ℝ) / Cd)
    (hE : Real.exp (-((tn : ℝ) / td)) ≤ (E : ℝ) / (GwQ9.sQ : ℝ)) :
    1 - cdfLo (GwQ1.lamOf D ((k : ℝ) / (M : ℝ))) (2 * ((tn : ℝ) / td)) J ≤
      1 - (icDetHiNode E tn td Cn Cd M J k : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
  have hmu := GwQ5.mu_eqG D Cn Cd M k hM hCd hC
  have hB : 0 < Cd * M ^ 4 := by positivity
  have h := ic_gsumNode_sound E tn td (Cn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4)) (Cd * M ^ 4) J
    hB htd hE
  rw [ic_cdfLo_eq_Gsum, hmu, show 2 * ((tn : ℝ) / td) / 2 = (tn : ℝ) / td by ring]
  unfold icDetHiNode
  linarith

end GwPaper.Ik
