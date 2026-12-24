-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcSqLoop
import GwPaper.IcSwap
import GwPaper.IcPoisTail
import GwPaper.IcFix

/-!
# Ic: the main part of `sqUp` by the evaluator (`icSqMain`)

Package `IcSqMain`. Notation: `λ = 2(a/B)`, `t = 2(tn/td)`, `τ = tn/td`, `S = 2^512`, `Q = 2^128`,
`T_n = icT λ n`, `e^{-τ} ≤ Ec/Q`, `1 ≤ J`, `τ < J + 2` (i.e. `tn < (J+2) td`).
`ic_sqMain_sound`: `e^{-λ} Σ_{n<J} T_n (1 - chiSf (n+1) t) ≤ icSqMain Ec tn td J a B / (S Q²)`.

## Proof plan
1. `ic_swap (fun n => T_n) t J hJ`, `t/2 = τ`, and multiply by `e^{-λ}`:
   `e^{-λ} Σ = e^{-λ} C_J (1 - chiSf J t) + e^{-τ} icWsq λ τ (J-1)`, `C_J = Σ_{n<J} T_n`
   (unfold `icWsq`, `Finset.mul_sum`, `ring_nf`).
2. Run `ic_sqLoop_sound (s := GwQ5.sP) hB htd (J-1) 0 x0 e2 v0 0` with `e2 = icE2 a B`,
   `x0 = ⌊e2 (2a·3)/(B·3)⌋ + 1`, `v0 = ⌊S tn²/(2td²)⌋ + 1`. Initial invariant:
   - `e^{-λ} T_1 ≤ x0/S`: `T_1 = λ` (`ic_T_succ λ 0`, `ic_T_zero`, `norm_num`), `e^{-λ} ≤ e2/S` (`ic_e2_sound`),
     `(e2/S) · 2a/B = (e2 (2a·3))/(B·3)/S ≤ x0/S` (`GwQ5.le_div_succ`);
   - `e^{-λ} T_0 = e^{-λ} ≤ e2/S` (`range 1`, `ic_T_zero`);
   - `τ²/2! ≤ v0/S` (`GwQ5.le_div_succ`, `push_cast`, `field_simp`);
   - `icWsq _ _ 0 = 0`.
   Output (with `0 + (J-1) = J-1`, `J - 1 + 1 = J`, `J - 1 + 2 = J + 1`, by `omega`):
   `icWsq λ τ (J-1) ≤ acc/S²`, `e^{-λ} C_J ≤ C/S`, `τ^{J+1}/(J+1)! ≤ v/S`.
3. `ic_one_sub_chiSf_le J (τ := tn/td)` (needs `τ < J + 2`): `1 - chiSf J t ≤ e^{-τ} τ^{J+1}/(J+1)! / (1 - τ/(J+2))`,
   and `1/(1 - τ/(J+2)) = G/(G - tn)`, `G = (J+2) td` (`field_simp`; `G - tn > 0` as naturals, `Nat.cast_sub`).
   `0 ≤ 1 - chiSf J t` (`GwQ1.chiSf_le_one`).
4. First summand `≤ (C/S)(Ec/Q)(v/S) G/(G-tn) ≤ t2/(S Q²)`; second `e^{-τ} icWsq ≤ (Ec/Q)(acc/S²) ≤ t1/(S Q²)`
   (`mul_le_mul`, `GwQ5.le_div_succ`, `positivity`). Unfold `icSqMain` (`simp only [icSqMain]` or `show`),
   `Nat.cast_add`, `add_div`, `add_le_add`.
-/

open Real Finset

namespace GwPaper.Ik

private lemma icsm_sQ_pos : 0 < GwQ9.sQ := by
  unfold GwQ9.sQ; rw [Nat.pow_eq]; positivity

theorem ic_sqMain_sound (Ec tn td J a B : ℕ) (hB : 0 < B) (htd : 0 < td) (hJ : 1 ≤ J)
    (hτJ : tn < (J + 2) * td) {lam t : ℝ} (hlam : lam = 2 * ((a : ℝ) / B)) (ht : t = 2 * ((tn : ℝ) / td))
    (hEc : Real.exp (-((tn : ℝ) / td)) ≤ (Ec : ℝ) / (GwQ9.sQ : ℝ)) :
    Real.exp (-lam) * ∑ n ∈ range J, icT lam n * (1 - GwQ1.chiSf (n + 1) t) ≤
      (icSqMain Ec tn td J a B : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
  have hSp : 0 < GwQ5.sP := GwQ5.sP_pos
  have hQp : 0 < GwQ9.sQ := icsm_sQ_pos
  have hS : (0 : ℝ) < (GwQ5.sP : ℝ) := by exact_mod_cast hSp
  have hQ : (0 : ℝ) < (GwQ9.sQ : ℝ) := by exact_mod_cast hQp
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have htd' : (0 : ℝ) < td := by exact_mod_cast htd
  set τ : ℝ := (tn : ℝ) / td with hτ
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have ht2 : t / 2 = τ := by rw [ht]; ring
  have hE0 : 0 < Real.exp (-lam) := Real.exp_pos _
  have ht' : t = 2 * τ := ht
  -- step 1: swap
  have hsw := ic_swap (fun n => icT lam n) t J hJ
  rw [ht2] at hsw
  have hstep1 : Real.exp (-lam) * ∑ n ∈ range J, icT lam n * (1 - GwQ1.chiSf (n + 1) t) =
      (Real.exp (-lam) * ∑ n ∈ range J, icT lam n) * (1 - GwQ1.chiSf J t) +
        Real.exp (-τ) * icWsq lam τ (J - 1) := by
    rw [hsw, mul_add]
    congr 1
    · ring
    · unfold icWsq
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
  rw [hstep1]
  -- step 2: loop
  have hinit1 : Real.exp (-lam) * icT lam (0 + 1) ≤
      ((icE2 a B * (2 * a * 3) / (B * 3) + 1 : ℕ) : ℝ) / (GwQ5.sP : ℝ) := by
    have hT1 : icT lam (0 + 1) = lam := by
      rw [ic_T_succ lam 0, ic_T_zero]; push_cast; ring
    rw [hT1]
    have he2 : Real.exp (-lam) ≤ (icE2 a B : ℝ) / (GwQ5.sP : ℝ) := by
      rw [hlam]; exact ic_e2_sound a B hB
    calc Real.exp (-lam) * lam ≤ (icE2 a B : ℝ) / (GwQ5.sP : ℝ) * lam :=
          mul_le_mul_of_nonneg_right he2 hlam0
      _ = ((icE2 a B * (2 * a * 3) : ℕ) : ℝ) / ((B * 3 : ℕ) : ℝ) / (GwQ5.sP : ℝ) := by
          rw [hlam]; push_cast; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (GwQ5.le_div_succ _ _ (by positivity)) hS.le
  have hinit2 : Real.exp (-lam) * ∑ l ∈ range (0 + 1), icT lam l ≤ (icE2 a B : ℝ) / (GwQ5.sP : ℝ) := by
    have he2 : Real.exp (-lam) ≤ (icE2 a B : ℝ) / (GwQ5.sP : ℝ) := by
      rw [hlam]; exact ic_e2_sound a B hB
    simpa [ic_T_zero] using he2
  have hinit3 : τ ^ (0 + 2) / (((0 + 2).factorial : ℕ) : ℝ) ≤
      ((GwQ5.sP * tn * tn / (2 * td * td) + 1 : ℕ) : ℝ) / (GwQ5.sP : ℝ) := by
    have h := GwQ5.le_div_succ (GwQ5.sP * tn * tn) (2 * td * td) (by positivity)
    have h2 : τ ^ (0 + 2) / (((0 + 2).factorial : ℕ) : ℝ) =
        ((GwQ5.sP * tn * tn : ℕ) : ℝ) / ((2 * td * td : ℕ) : ℝ) / (GwQ5.sP : ℝ) := by
      rw [hτ]; simp [Nat.factorial]; field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right h hS.le
  have hinit4 : icWsq lam τ 0 ≤ ((0 : ℕ) : ℝ) / ((GwQ5.sP : ℝ) * (GwQ5.sP : ℝ)) := by
    simp [icWsq]
  have hlam' : (2 * ((a : ℝ) / B)) = lam := hlam.symm
  have hloop := ic_sqLoop_sound (s := GwQ5.sP) (a := a) (B := B) (tn := tn) (td := td) hSp hB htd (J - 1) 0
    (icE2 a B * (2 * a * 3) / (B * 3) + 1) (icE2 a B) (GwQ5.sP * tn * tn / (2 * td * td) + 1) 0
    (by rw [hlam']; exact hinit1) (by rw [hlam']; exact hinit2) hinit3 (by rw [hlam']; exact hinit4)
  rw [hlam'] at hloop
  obtain ⟨hacc, hC, hv⟩ := hloop
  have e1 : 0 + (J - 1) = J - 1 := by omega
  have e2 : 0 + (J - 1) + 1 = J := by omega
  have e3 : 0 + (J - 1) + 2 = J + 1 := by omega
  rw [e1] at hacc
  rw [e2] at hC
  rw [e3] at hv
  set sq := icSqLoop a B tn td (J - 1) 0 (icE2 a B * (2 * a * 3) / (B * 3) + 1) (icE2 a B)
    (GwQ5.sP * tn * tn / (2 * td * td) + 1) 0 with hsq
  have hmain : icSqMain Ec tn td J a B =
      (Ec * sq.1 * GwQ9.sQ / GwQ5.sP + 1) +
        (sq.2.1 * Ec * sq.2.2 * ((J + 2) * td) * GwQ9.sQ / (GwQ5.sP * ((J + 2) * td - tn)) + 1) := by
    simp only [icSqMain, hsq]
  rw [hmain]
  -- step 3: Poisson tail
  have hτJ' : τ < (J : ℝ) + 2 := by
    rw [hτ, div_lt_iff₀ htd']
    exact_mod_cast hτJ
  have htail := ic_one_sub_chiSf_le J hτ0 hτJ'
  rw [← ht'] at htail
  have hr0 : 0 ≤ τ / ((J : ℝ) + 2) := by positivity
  have hr1 : τ / ((J : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; exact hτJ'
  have hden : 0 < 1 - τ / ((J : ℝ) + 2) := by linarith
  have hchi0 : 0 ≤ 1 - GwQ1.chiSf J t := by linarith [GwQ1.chiSf_le_one J (t := t) (by rw [ht']; positivity)]
  have hCnn : 0 ≤ Real.exp (-lam) * ∑ n ∈ range J, icT lam n :=
    mul_nonneg hE0.le (Finset.sum_nonneg (fun l _ => ic_T_nonneg hlam0 l))
  have hwpos : 0 ≤ τ ^ (J + 1) / ((J + 1).factorial : ℝ) := by positivity
  have hEτ : 0 < Real.exp (-τ) := Real.exp_pos _
  have hvS : τ ^ (J + 1) / ((J + 1).factorial : ℝ) ≤ (sq.2.2 : ℝ) / GwQ5.sP := hv
  -- first term
  have hfirst : (Real.exp (-lam) * ∑ n ∈ range J, icT lam n) * (1 - GwQ1.chiSf J t) ≤
      (sq.2.1 : ℝ) / GwQ5.sP * ((Ec : ℝ) / GwQ9.sQ * ((sq.2.2 : ℝ) / GwQ5.sP) /
        (1 - τ / ((J : ℝ) + 2))) := by
    refine mul_le_mul hC (le_trans htail ?_) hchi0 (le_trans hCnn hC)
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul hEc hvS hwpos (le_trans hEτ.le hEc)
  have hGt : tn ≤ (J + 2) * td := hτJ.le
  have hGsub : (((J + 2) * td - tn : ℕ) : ℝ) = ((J : ℝ) + 2) * td - tn := by
    rw [Nat.cast_sub hGt]; push_cast; ring
  have hGpos : (0 : ℝ) < ((J : ℝ) + 2) * td - tn := by
    rw [← hGsub]; exact_mod_cast Nat.sub_pos_of_lt hτJ
  have hfirst_eq : (sq.2.1 : ℝ) / GwQ5.sP * ((Ec : ℝ) / GwQ9.sQ * ((sq.2.2 : ℝ) / GwQ5.sP) /
        (1 - τ / ((J : ℝ) + 2))) =
      ((sq.2.1 * Ec * sq.2.2 * ((J + 2) * td) * GwQ9.sQ : ℕ) : ℝ) /
        ((GwQ5.sP * ((J + 2) * td - tn) : ℕ) : ℝ) /
          ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
    have h1 : 1 - τ / ((J : ℝ) + 2) = (((J : ℝ) + 2) * td - tn) / (((J : ℝ) + 2) * td) := by
      rw [hτ]; field_simp
    have hc : (((GwQ5.sP * ((J + 2) * td - tn) : ℕ) : ℝ)) =
        (GwQ5.sP : ℝ) * (((J : ℝ) + 2) * td - tn) := by rw [Nat.cast_mul, hGsub]
    rw [h1, hc]
    push_cast
    field_simp
  have hsecond : Real.exp (-τ) * icWsq lam τ (J - 1) ≤
      (Ec : ℝ) / GwQ9.sQ * ((sq.1 : ℝ) / ((GwQ5.sP : ℝ) * GwQ5.sP)) := by
    refine mul_le_mul hEc hacc ?_ (le_trans hEτ.le hEc)
    unfold icWsq
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity)
      (mul_nonneg hE0.le (Finset.sum_nonneg (fun l _ => ic_T_nonneg hlam0 l))))
  have hsecond_eq : (Ec : ℝ) / GwQ9.sQ * ((sq.1 : ℝ) / ((GwQ5.sP : ℝ) * GwQ5.sP)) =
      ((Ec * sq.1 * GwQ9.sQ : ℕ) : ℝ) / (GwQ5.sP : ℝ) /
        ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
    push_cast; field_simp
  have hs1 := GwQ5.le_div_succ (Ec * sq.1 * GwQ9.sQ) GwQ5.sP hSp
  have hs2 := GwQ5.le_div_succ (sq.2.1 * Ec * sq.2.2 * ((J + 2) * td) * GwQ9.sQ)
    (GwQ5.sP * ((J + 2) * td - tn)) (by
      have : 0 < (J + 2) * td - tn := Nat.sub_pos_of_lt hτJ
      positivity)
  have hSQ : (0 : ℝ) < (GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ)) := by positivity
  have key1 := div_le_div_of_nonneg_right hs1 hSQ.le
  have key2 := div_le_div_of_nonneg_right hs2 hSQ.le
  have hsum := add_le_add hfirst hsecond
  rw [hfirst_eq, hsecond_eq] at hsum
  rw [Nat.cast_add, add_div]
  refine le_trans hsum ?_
  rw [add_comm]
  exact add_le_add key1 key2

end GwPaper.Ik
