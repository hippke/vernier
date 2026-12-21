-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ5.Sound

/-!
# Q5: the real-valued meaning of one node of the checker

* `Bnd_eq_wsum`: `Bnd J t λ = e^{-t/2} ((1 + t/2) + wsum (λ/2) (t/2) J)`.
* `mu_eqG`: `λ(D, k/M)/2 = a/B` with the natural numbers `a, B` of `nodeValG` (`Rdepth D·5/32 = Cn/Cd`).
* `exp_delta`, `exp_tau`: the two exponential constants (`Real.exp_bound`, `Real.exp_one_lt_d9`).
* `node_sound`, `Bnd_lower`: `Bnd J t λ_k ≥ (Lfix/2^128) (617963/10000 + nodeVal M J k / 2^576)`.
-/

open Real Finset GwQ1

set_option exponentiation.threshold 2048

namespace GwQ5

/-- The certified depth `D = 145.26`. -/
noncomputable def Dk : ℝ := 7263 / 50

theorem Bnd_eq_wsum (J : ℕ) (t lam : ℝ) :
    Bnd J t lam = exp (-(t / 2)) * ((1 + t / 2) + wsum (lam / 2) (t / 2) J) := by
  have h : ∀ j : ℕ, (chiSf (j + 2) t - chiSf (j + 1) t) * (1 - chiSf j lam) =
      exp (-(t / 2)) * ((t / 2) ^ (j + 2) / ((j + 2).factorial : ℝ) *
        (1 - ∑ l ∈ range (j + 1), poisW (lam / 2) l)) := by
    intro j
    rw [chiSf_eq_sum_poisW j lam]
    simp only [chiSf]
    rw [show j + 2 = (j + 1) + 1 from rfl, tailPoly_succ (j + 1) t]
    ring
  unfold Bnd wsum
  rw [chiSf_one, sum_congr rfl (fun j _ => h j), ← mul_sum]
  ring

lemma sP_eq : (sP : ℝ) = 2 ^ 512 := by
  unfold sP; rw [Nat.pow_eq]; push_cast; ring

lemma sP_pos : 0 < sP := by
  unfold sP; rw [Nat.pow_eq]; positivity

lemma mu_eqG (D : ℝ) (Cn Cd M k : ℕ) (hM : 0 < M) (hCd : 0 < Cd)
    (hC : Rdepth D * 5 / 32 = (Cn : ℝ) / Cd) :
    lamOf D ((k : ℝ) / (M : ℝ)) / 2 =
      ((Cn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4) : ℕ) : ℝ) / ((Cd * M ^ 4 : ℕ) : ℝ) := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hCd' : (Cd : ℝ) ≠ 0 := by exact_mod_cast hCd.ne'
  have e : lamOf D ((k : ℝ) / (M : ℝ)) / 2 = (Rdepth D * 5 / 32) *
      ((1 + ((k : ℝ) / M) ^ 2) ^ 2 + 4 * ((k : ℝ) / M) ^ 2) := by
    unfold lamOf gOrient; ring
  rw [e, hC]
  push_cast
  field_simp
  ring

lemma Rdepth_Dk : Rdepth Dk * 5 / 32 = ((36500000 : ℕ) : ℝ) / ((651249 : ℕ) : ℝ) := by
  unfold Rdepth Dk; norm_num

lemma exp_delta : exp (-(1 / 2 ^ 28 : ℝ)) ≤ (Ed : ℝ) / sP := by
  have key : exp (-(1 / 2 ^ 28 : ℝ)) ≤
      (1 - 1 / 2 ^ 28 + (1 / 2 ^ 28) ^ 2 / 2) + (1 / 2 ^ 28) ^ 3 * (4 / (6 * 3)) := by
    have h := Real.exp_bound (x := -(1 / 2 ^ 28 : ℝ)) (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num)
      (n := 3) (by norm_num)
    have h2 := (abs_le.1 h).2
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 28)] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
    norm_num at h2 ⊢
    linarith
  refine key.trans ?_
  rw [sP_eq]
  unfold Ed
  norm_num

lemma tThr_half : tThr / 2 = 60 + 7963 / 10000 := by unfold tThr; push_cast; ring

lemma exp_tau : (Lfix : ℝ) / 2 ^ 128 ≤ exp (-(tThr / 2)) := by
  have hr : |(7963 / 10000 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := Real.exp_bound hr (n := 14) (by norm_num)
  have h2 := (abs_le.1 h).2
  have hU : exp (tThr / 2) ≤ (2.7182818286 : ℝ) ^ 60 *
      (∑ m ∈ range 14, (7963 / 10000 : ℝ) ^ m / (m.factorial : ℝ) +
        |(7963 / 10000 : ℝ)| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)))) := by
    rw [tThr_half, Real.exp_add, show (60 : ℝ) = (60 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    apply mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 60) (by linarith)
      (Real.exp_pos _).le (by positivity)
  have he := Real.exp_pos (tThr / 2)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ he]
  calc (Lfix : ℝ) / 2 ^ 128 * exp (tThr / 2) ≤ (Lfix : ℝ) / 2 ^ 128 * ((2.7182818286 : ℝ) ^ 60 *
      (∑ m ∈ range 14, (7963 / 10000 : ℝ) ^ m / (m.factorial : ℝ) +
        |(7963 / 10000 : ℝ)| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ))))) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
    _ ≤ 1 := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 7963 / 10000)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
        unfold Lfix
        norm_num

/-- **One node**: the checker's node value is a lower bound of `wsum` at `μ_k = λ_k/2`, `τ = t/2`. -/
theorem node_soundG (D : ℝ) (Cn Cd M J k : ℕ) (hM : 0 < M) (hCd : 0 < Cd)
    (hC : Rdepth D * 5 / 32 = (Cn : ℝ) / Cd) :
    (nodeValG Cn Cd M J k : ℝ) / ((sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ)) ≤
      wsum (lamOf D ((k : ℝ) / (M : ℝ)) / 2) (tThr / 2) J := by
  have hsP := sP_pos
  have hB0 : 0 < Cd * M ^ 4 := by positivity
  have hμ := mu_eqG D Cn Cd M k hM hCd hC
  have hμ0 : 0 ≤ lamOf D ((k : ℝ) / (M : ℝ)) / 2 := by
    have := lamOf_nonneg D ((k : ℝ) / (M : ℝ)); positivity
  have hτ : tThr / 2 = ((607963 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) := by rw [tThr_half]; norm_num
  set μ := lamOf D ((k : ℝ) / (M : ℝ)) / 2 with hμdef
  set a := Cn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4) with ha
  set B := Cd * M ^ 4 with hB
  have hF1 : ∀ i : ℕ, ∑ l ∈ range (i + 1), poisW μ l ≤ 1 := by
    intro i
    have := chiSf_le_one i (t := 2 * μ) (by linarith)
    rwa [chiSf_eq_sum_poisW, show 2 * μ / 2 = μ by ring] at this
  -- the starting value: exp(-μ) ≤ powUp … / sP
  set m := a * 2 ^ 28 / B with hm
  have hx : poisW μ 0 ≤ (powUp sP 40 Ed m sP : ℝ) / sP := by
    have hp0 : poisW μ 0 = exp (-μ) := by unfold poisW; simp
    have hdm : (1 / 2 ^ 28 : ℝ) * m ≤ μ := by
      have h1 : (m : ℝ) ≤ ((a * 2 ^ 28 : ℕ) : ℝ) / (B : ℝ) := div_le_div' _ _
      have hB' : (0 : ℝ) < B := by exact_mod_cast hB0
      rw [hμ]
      calc (1 / 2 ^ 28 : ℝ) * m ≤ (1 / 2 ^ 28 : ℝ) * (((a * 2 ^ 28 : ℕ) : ℝ) / (B : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (a : ℝ) / B := by push_cast; field_simp; ring
    have hs' : (0 : ℝ) < sP := by exact_mod_cast hsP
    have key := powUp_sound hsP 40 Ed m (sP) (σ := 1 / 2 ^ 28) (z := 1) (by positivity) (by norm_num)
      exp_delta (by rw [div_self hs'.ne'])
    rw [hp0]
    calc exp (-μ) ≤ exp (-(1 / 2 ^ 28 * (m : ℝ))) := Real.exp_le_exp.2 (by linarith)
      _ = 1 * exp (-(1 / 2 ^ 28 * (m : ℝ))) := (one_mul _).symm
      _ ≤ _ := key
  have hF0 : ∑ l ∈ range 0, poisW μ l ≤ ((0 : ℕ) : ℝ) / sP := by simp
  have hu : (u2 : ℝ) / ((2 ^ 64 : ℕ) : ℝ) ≤ (tThr / 2) ^ (0 + 2) / ((0 + 2).factorial : ℝ) := by
    rw [tThr_half, show Nat.factorial (0 + 2) = 2 from rfl]; unfold u2; norm_num
  have hacc : ((0 : ℕ) : ℝ) / ((sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ)) ≤ wsum μ (tThr / 2) 0 := by
    have : wsum μ (tThr / 2) 0 = 0 := by unfold wsum; rw [Finset.sum_range_zero]
    rw [this, Nat.cast_zero, zero_div]
  have key := loop_sound (s := sP) (a := a) (B := B) (tn := 607963) (td := 10000) (q := 2 ^ 64)
    hsP hB0 (by norm_num) (by positivity) hμ hτ hF1 J 0 (powUp sP 40 Ed m sP) 0 u2 0 hx hF0 hu hacc
  rw [zero_add] at key
  exact key

theorem node_sound (M J k : ℕ) (hM : 0 < M) :
    (nodeVal M J k : ℝ) / ((sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ)) ≤
      wsum (lamOf Dk ((k : ℝ) / (M : ℝ)) / 2) (tThr / 2) J :=
  node_soundG Dk 36500000 651249 M J k hM (by norm_num) Rdepth_Dk

/-- **Lower bound of `Bnd` at one node** from the checker's node value (general depth). -/
theorem Bnd_lowerG (D : ℝ) (Cn Cd M J k : ℕ) (hM : 0 < M) (hCd : 0 < Cd)
    (hC : Rdepth D * 5 / 32 = (Cn : ℝ) / Cd) :
    (Lfix : ℝ) / 2 ^ 128 * (617963 / 10000 + (nodeValG Cn Cd M J k : ℝ) / ((sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ))) ≤
      Bnd J tThr (lamOf D ((k : ℝ) / (M : ℝ))) := by
  rw [Bnd_eq_wsum]
  have h1 := exp_tau
  have h2 := node_soundG D Cn Cd M J k hM hCd hC
  have hτ1 : 1 + tThr / 2 = 617963 / 10000 := by rw [tThr_half]; norm_num
  rw [hτ1]
  have hn : (0 : ℝ) ≤ (nodeValG Cn Cd M J k : ℝ) / ((sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ)) := by positivity
  exact mul_le_mul h1 (by linarith) (by positivity) (Real.exp_pos _).le

/-- **Lower bound of `Bnd` at one node**, `D = 145.26`. -/
theorem Bnd_lower (M J k : ℕ) (hM : 0 < M) :
    (Lfix : ℝ) / 2 ^ 128 * (617963 / 10000 + (nodeVal M J k : ℝ) / ((sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ))) ≤
      Bnd J tThr (lamOf Dk ((k : ℝ) / (M : ℝ))) :=
  Bnd_lowerG Dk 36500000 651249 M J k hM (by norm_num) Rdepth_Dk

end GwQ5
