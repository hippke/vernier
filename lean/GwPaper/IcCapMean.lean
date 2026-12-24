-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcGsum
import GwPaper.IcRatio

/-!
# Ic: lower bound of the capped mean `cdfLo + lrLo · chiSf 1 t` by the evaluator

Package `IcCapMean`. Notation: `λ = 2(a/B)`, `t = 2(tn/td)`, `τ = tn/td`, `S = 2^512`, `Q = 2^128`,
`Lc/Q ≤ e^{-τ} ≤ Ec/Q`.
* `ic_S1lo_le`, `ic_S1hi_ge`: `icS1lo/Q ≤ chiSf 1 t ≤ icS1hi/Q`.
* `ic_lrLo_sound`: `icLrLo / S ≤ lrLo λ t J`.
* `ic_meanLo_sound`: `icMeanLo / (S Q²) ≤ cdfLo λ t J + lrLo λ t J · chiSf 1 t`.

## Proof plan
* `ic_S1lo_le`: `GwQ1.chiSf_one t = e^{-t/2}(1 + t/2)`, `t/2 = τ = tn/td`; `⌊Lc (td+tn)/td⌋/Q ≤ (Lc/Q)(1 + tn/td)`
  (`GwQ5.div_le_div'`, `push_cast`, `field_simp`), then `mul_le_mul_of_nonneg_right hLc`.
  `ic_S1hi_ge`: symmetric with `GwQ5.le_div_succ`.
* `ic_lrLo_sound`: `ic_serDn_sum GwQ5.sP_pos (fun _ => a*tn) (fun j => B*td*((j+1)*(j+2)))` with
  `T j = e^{-λ/2} (λt/4)^j/(j!(j+1)!)`. Ratio: `λt/4 = (a tn)/(B td)` (from `hlam`, `ht`; `field_simp`), and
  `T (j+1) = T j · (λt/4)/((j+1)(j+2))` (`pow_succ`, `Nat.factorial_succ`, `push_cast`, `field_simp`, `ring`).
  Start: `icExpDn a B / S ≤ e^{-a/B} = e^{-λ/2} = T 0` (`ic_expDn_sound`). Then `lrLo λ t J = Σ_{j<J} T j`
  (`unfold lrLo; rw [Finset.mul_sum]`).
* `ic_meanLo_sound`: `ic_cdfLo_eq_Gsum`, `λ/2 = a/B`, `t/2 = tn/td`, `ic_gsumNode_sound` for the first summand;
  for the second: `(icLrLo · icS1lo · Q)/(S Q²) = (icLrLo/S)(icS1lo/Q)` and `mul_le_mul` with
  `ic_lrLo_sound`, `ic_S1lo_le` (nonnegativity: `positivity`); `Nat.cast_add`, `add_div`, `add_le_add`.
-/

open Real Finset

namespace GwPaper.Ik

private lemma icc_sQ_pos : 0 < GwQ9.sQ := by
  unfold GwQ9.sQ; rw [Nat.pow_eq]; positivity

private lemma icc_chiSf1 (tn td : ℕ) {t : ℝ} (ht : t = 2 * ((tn : ℝ) / td)) :
    GwQ1.chiSf 1 t = Real.exp (-((tn : ℝ) / td)) * (1 + (tn : ℝ) / td) := by
  rw [GwQ1.chiSf_one, ht]
  congr 2 <;> ring_nf

theorem ic_S1lo_le (Lc tn td : ℕ) (htd : 0 < td) {t : ℝ} (ht : t = 2 * ((tn : ℝ) / td))
    (hLc : (Lc : ℝ) / (GwQ9.sQ : ℝ) ≤ Real.exp (-((tn : ℝ) / td))) :
    (icS1lo Lc tn td : ℝ) / (GwQ9.sQ : ℝ) ≤ GwQ1.chiSf 1 t := by
  have hq' : (0 : ℝ) < (GwQ9.sQ : ℝ) := by exact_mod_cast icc_sQ_pos
  have htd' : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  rw [icc_chiSf1 tn td ht]
  have h1 : (icS1lo Lc tn td : ℝ) ≤ (Lc : ℝ) * ((td : ℝ) + tn) / td := by
    unfold icS1lo
    have := GwQ5.div_le_div' (Lc * (td + tn)) td
    push_cast at this
    exact this
  have h2 : (icS1lo Lc tn td : ℝ) / (GwQ9.sQ : ℝ) ≤
      (Lc : ℝ) / (GwQ9.sQ : ℝ) * (1 + (tn : ℝ) / td) := by
    calc (icS1lo Lc tn td : ℝ) / (GwQ9.sQ : ℝ) ≤ (Lc : ℝ) * ((td : ℝ) + tn) / td / (GwQ9.sQ : ℝ) :=
          div_le_div_of_nonneg_right h1 hq'.le
      _ = _ := by field_simp
  refine h2.trans ?_
  exact mul_le_mul_of_nonneg_right hLc (by positivity)

theorem ic_S1hi_ge (Ec tn td : ℕ) (htd : 0 < td) {t : ℝ} (ht : t = 2 * ((tn : ℝ) / td))
    (hEc : Real.exp (-((tn : ℝ) / td)) ≤ (Ec : ℝ) / (GwQ9.sQ : ℝ)) :
    GwQ1.chiSf 1 t ≤ (icS1hi Ec tn td : ℝ) / (GwQ9.sQ : ℝ) := by
  have hq' : (0 : ℝ) < (GwQ9.sQ : ℝ) := by exact_mod_cast icc_sQ_pos
  have htd' : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  rw [icc_chiSf1 tn td ht]
  have h1 : (Ec : ℝ) * ((td : ℝ) + tn) / td ≤ (icS1hi Ec tn td : ℝ) := by
    unfold icS1hi
    have := GwQ5.le_div_succ (Ec * (td + tn)) td htd
    push_cast at this ⊢
    exact this
  have h2 : (Ec : ℝ) / (GwQ9.sQ : ℝ) * (1 + (tn : ℝ) / td) ≤
      (icS1hi Ec tn td : ℝ) / (GwQ9.sQ : ℝ) := by
    calc (Ec : ℝ) / (GwQ9.sQ : ℝ) * (1 + (tn : ℝ) / td) = (Ec : ℝ) * ((td : ℝ) + tn) / td / (GwQ9.sQ : ℝ) := by
          field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h1 hq'.le
  refine le_trans ?_ h2
  exact mul_le_mul_of_nonneg_right hEc (by positivity)

theorem ic_lrLo_sound (tn td J a B : ℕ) (hB : 0 < B) (htd : 0 < td) {lam t : ℝ}
    (hlam : lam = 2 * ((a : ℝ) / B)) (ht : t = 2 * ((tn : ℝ) / td)) :
    (icLrLo tn td J a B : ℝ) / (GwQ5.sP : ℝ) ≤ lrLo lam t J := by
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have htd' : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  have hz : lam * t / 4 = (a : ℝ) * tn / ((B : ℝ) * td) := by
    rw [hlam, ht]; field_simp; ring
  have hμ : lam / 2 = (a : ℝ) / B := by rw [hlam]; ring
  set T : ℕ → ℝ := fun j => Real.exp (-(lam / 2)) * ((lam * t / 4) ^ j /
    ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) with hT
  have hrec : ∀ i, T (i + 1) = T i * ((a * tn : ℕ) : ℝ) / ((B * td * ((i + 1) * (i + 2)) : ℕ) : ℝ) := by
    intro i
    simp only [hT]
    rw [hz]
    push_cast
    rw [pow_succ]
    simp only [Nat.factorial_succ]
    push_cast
    have hi : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    field_simp
    ring
  have hden : ∀ i, 0 < B * td * ((i + 1) * (i + 2)) := fun i => by positivity
  have hx : (icExpDn a B : ℝ) / (GwQ5.sP : ℝ) ≤ T 0 := by
    have := ic_expDn_sound a B hB
    simp only [hT]
    rw [hμ]
    simpa using this
  have key := (ic_serDn_sum GwQ5.sP_pos (fun _ => a * tn) (fun j => B * td * ((j + 1) * (j + 2))) hden T hrec J _ hx).1
  have e : lrLo lam t J = ∑ j ∈ range J, T j := by
    unfold lrLo
    rw [Finset.mul_sum]
  rw [e]
  exact key

theorem ic_meanLo_sound (Lc Ec tn td J a B : ℕ) (hB : 0 < B) (htd : 0 < td) {lam t : ℝ}
    (hlam : lam = 2 * ((a : ℝ) / B)) (ht : t = 2 * ((tn : ℝ) / td))
    (hLc : (Lc : ℝ) / (GwQ9.sQ : ℝ) ≤ Real.exp (-((tn : ℝ) / td)))
    (hEc : Real.exp (-((tn : ℝ) / td)) ≤ (Ec : ℝ) / (GwQ9.sQ : ℝ)) :
    (icMeanLo Lc Ec tn td J a B : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) ≤
      cdfLo lam t J + lrLo lam t J * GwQ1.chiSf 1 t := by
  have hs' : (0 : ℝ) < (GwQ5.sP : ℝ) := by exact_mod_cast GwQ5.sP_pos
  have hq' : (0 : ℝ) < (GwQ9.sQ : ℝ) := by exact_mod_cast icc_sQ_pos
  have hμ : lam / 2 = (a : ℝ) / B := by rw [hlam]; ring
  have hτ : t / 2 = (tn : ℝ) / td := by rw [ht]; ring
  have h1 := ic_gsumNode_sound Ec tn td a B J hB htd hEc
  have h2 := ic_lrLo_sound tn td J a B hB htd hlam ht
  have h3 := ic_S1lo_le Lc tn td htd ht hLc
  have h4 : (0 : ℝ) ≤ (icLrLo tn td J a B : ℝ) / (GwQ5.sP : ℝ) := by positivity
  have h5 : (0 : ℝ) ≤ (icS1lo Lc tn td : ℝ) / (GwQ9.sQ : ℝ) := by positivity
  have h6 := mul_le_mul h2 h3 h5 (le_trans h4 h2)
  rw [ic_cdfLo_eq_Gsum, hμ, hτ]
  have e : (icMeanLo Lc Ec tn td J a B : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) =
      (icGsumNode Ec tn td a B J : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) +
      (icLrLo tn td J a B : ℝ) / (GwQ5.sP : ℝ) * ((icS1lo Lc tn td : ℝ) / (GwQ9.sQ : ℝ)) := by
    unfold icMeanLo
    push_cast
    field_simp
  rw [e]
  exact add_le_add h1 h6

end GwPaper.Ik
