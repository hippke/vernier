-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q9: the real-valued meaning of one node of the checker, and the certified threshold.

* `tCert = 2·6.638352 = 13.276704` (below the exact level-0.01 chi2_4 threshold 13.2767041360);
 `size_tCert : 1/100 ≤ chiSf 1 tCert` (so every level-0.01 test has size `≤ P(chi2_4 > tCert)`).
* `exp_El`, `exp_Ehi`: the two exponential constants of the checker.
* `UBnd_eq_Gsum`, `mu_eqU`, `node_sound`, `UBnd_node`:
 `UBnd J tCert λ(D, k/M, C) ≤ 1 - nodeU Kn Kd M J k / 2^448` whenever
 `0.24 · min(T_obs, C/2960)/D² · 5/32 = Kn/Kd`.
-/
import GwQ9.Check
import GwQ9.Model

open Real Finset GwQ1

set_option exponentiation.threshold 2048

namespace GwQ9

/-- The certified threshold `t = 2·6.638352`. -/
noncomputable def tCert : ℝ := 2 * ((tN : ℝ) / tD)

lemma tCert_half : tCert / 2 = (tN : ℝ) / tD := by unfold tCert; ring

lemma tCert_nonneg : 0 ≤ tCert := by unfold tCert tN tD; norm_num

lemma tau_val : (tN : ℝ) / tD = ((6 : ℕ) : ℝ) + 638352 / 1000000 := by unfold tN tD; norm_num

/-- `P(chi2_4 > tCert) ≥ 1/100`: `exp(τ) ≤ e_hi^6 (Σ_{i<14} r^i/i! + rem) ≤ 100 (1 + τ)`. -/
theorem size_tCert : (1 / 100 : ℝ) ≤ chiSf 1 tCert := by
  rw [chiSf_one, tCert_half, tau_val]
  have hr : |(638352 / 1000000 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := Real.exp_bound hr (n := 14) (by norm_num)
  have h2 := (abs_le.1 h).2
  have hU : exp (((6 : ℕ) : ℝ) + 638352 / 1000000) ≤ (2.7182818286 : ℝ) ^ 6 *
      (∑ m ∈ range 14, (638352 / 1000000 : ℝ) ^ m / (m.factorial : ℝ) +
        |(638352 / 1000000 : ℝ)| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)))) := by
    rw [Real.exp_add, show ((6 : ℕ) : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    apply mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 6) (by linarith)
      (Real.exp_pos _).le (by positivity)
  have he := Real.exp_pos (((6 : ℕ) : ℝ) + 638352 / 1000000)
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ he]
  refine (mul_le_mul_of_nonneg_left hU (by norm_num)).trans ?_
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 638352 / 1000000)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  norm_num

lemma sX_eq : (sX : ℝ) = 2 ^ 192 := by unfold sX; rw [Nat.pow_eq]; push_cast; ring
lemma sQ_eq : (sQ : ℝ) = 2 ^ 128 := by unfold sQ; rw [Nat.pow_eq]; push_cast; ring
lemma sX_pos : 0 < sX := by unfold sX; rw [Nat.pow_eq]; positivity
lemma sQ_pos : 0 < sQ := by unfold sQ; rw [Nat.pow_eq]; positivity
lemma sH_eq : sH = sQ * sQ := by unfold sH sQ; simp only [Nat.pow_eq]

/-- `El/2^192 = 1 - 2^{-40} ≤ exp(-2^{-40})`. -/
lemma exp_El : (El : ℝ) / sX ≤ exp (-(1 / 2 ^ 40 : ℝ)) := by
  have h := Real.add_one_le_exp (-(1 / 2 ^ 40 : ℝ))
  refine le_trans (le_of_eq ?_) h
  rw [sX_eq]; unfold El; norm_num

/-- `exp(-τ) ≤ Ehi/2^128`, from `exp(τ) ≥ e_lo^6 Σ_{i<20} r^i/i!`. -/
lemma exp_Ehi : exp (-((tN : ℝ) / tD)) ≤ (Ehi : ℝ) / sQ := by
  have hlo := exp_lower 6 (r := 638352 / 1000000) (by norm_num) 20
  rw [tau_val, Real.exp_neg]
  have hpos : (0 : ℝ) < (2.7182818283 : ℝ) ^ 6 *
      ∑ i ∈ Finset.range 20, (638352 / 1000000 : ℝ) ^ i / (i.factorial : ℝ) := by positivity
  refine (inv_anti₀ hpos hlo).trans ?_
  rw [sQ_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  unfold Ehi
  norm_num

lemma UBnd_eq_Gsum (J : ℕ) (t lam : ℝ) : UBnd J t lam = 1 - Gsum (lam / 2) (t / 2) J := by
  unfold UBnd Gsum
  congr 1

lemma mu_eqU (Cs D : ℝ) (Kn Kd M k : ℕ) (hM : 0 < M) (hKd : 0 < Kd)
    (hC : (16 / 100) * 2 * (75 / 100) * min Tobs (Cs / 2960) / D ^ 2 * 5 / 32 = (Kn : ℝ) / Kd) :
    lamU3 Cs D ((k : ℝ) / (M : ℝ)) / 2 =
      ((Kn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4) : ℕ) : ℝ) / ((Kd * M ^ 4 : ℕ) : ℝ) := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hKd' : (Kd : ℝ) ≠ 0 := by exact_mod_cast hKd.ne'
  have e : lamU3 Cs D ((k : ℝ) / (M : ℝ)) / 2 =
      ((16 / 100) * 2 * (75 / 100) * min Tobs (Cs / 2960) / D ^ 2 * 5 / 32) *
        ((1 + ((k : ℝ) / M) ^ 2) ^ 2 + 4 * ((k : ℝ) / M) ^ 2) := by
    unfold lamU3 gOrient; ring
  rw [e, hC]
  push_cast
  field_simp
  ring

/-- **One node**: the checker's value is a lower bound of `Gsum` at `μ_k = λ_k/2`, `τ = tCert/2`. -/
theorem node_sound (Cs D : ℝ) (Kn Kd M J k : ℕ) (hM : 0 < M) (hKd : 0 < Kd)
    (hC : (16 / 100) * 2 * (75 / 100) * min Tobs (Cs / 2960) / D ^ 2 * 5 / 32 = (Kn : ℝ) / Kd) :
    (nodeU Kn Kd M J k : ℝ) / ((sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ))) ≤
      Gsum (lamU3 Cs D ((k : ℝ) / (M : ℝ)) / 2) ((tN : ℝ) / tD) J := by
  have hsX := sX_pos
  have hsQ := sQ_pos
  have hB0 : 0 < Kd * M ^ 4 := by positivity
  have hμ := mu_eqU Cs D Kn Kd M k hM hKd hC
  set μ := lamU3 Cs D ((k : ℝ) / (M : ℝ)) / 2 with hμdef
  set a := Kn * (M ^ 4 + 6 * M ^ 2 * k ^ 2 + k ^ 4) with ha
  set B := Kd * M ^ 4 with hB
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hτ0 : (0 : ℝ) ≤ (tN : ℝ) / tD := by positivity
  have hS1 : ∀ i : ℕ, exp (-((tN : ℝ) / tD)) *
      ∑ l ∈ range (i + 2), ((tN : ℝ) / tD) ^ l / (l.factorial : ℝ) ≤ 1 := by
    intro i
    have h := chiSf_le_one (i + 1) (t := 2 * ((tN : ℝ) / tD)) (by positivity)
    simp only [chiSf, tailPoly] at h
    rw [show 2 * ((tN : ℝ) / tD) / 2 = (tN : ℝ) / tD by ring] at h
    exact h
  -- the starting value: exp(-μ) ≥ powDown … / sX
  set m := a * 2 ^ 40 / B + 1 with hm
  have hx : (powDown sX 50 El m sX : ℝ) / sX ≤ poisW μ 0 := by
    have hp0 : poisW μ 0 = exp (-μ) := by unfold poisW; simp
    have hdm : μ ≤ (1 / 2 ^ 40 : ℝ) * m := by
      have h1 : ((a * 2 ^ 40 : ℕ) : ℝ) / (B : ℝ) ≤ (m : ℝ) := le_div_succ _ _ hB0
      have hB' : (0 : ℝ) < B := by exact_mod_cast hB0
      rw [hμ]
      calc (a : ℝ) / B = (1 / 2 ^ 40 : ℝ) * (((a * 2 ^ 40 : ℕ) : ℝ) / (B : ℝ)) := by
            push_cast; ring
        _ ≤ (1 / 2 ^ 40 : ℝ) * m := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hs' : (0 : ℝ) < sX := by exact_mod_cast hsX
    have key := powDown_sound hsX 50 El m sX (σ := 1 / 2 ^ 40) (z := 1) (by positivity)
      (by norm_num) exp_El (by rw [div_self hs'.ne'])
    rw [hp0]
    calc (powDown sX 50 El m sX : ℝ) / sX ≤ 1 * exp (-(1 / 2 ^ 40 * (m : ℝ))) := key
      _ = exp (-(1 / 2 ^ 40 * (m : ℝ))) := one_mul _
      _ ≤ exp (-μ) := Real.exp_le_exp.2 (by linarith)
  have hu : ((tN : ℝ) / tD) ^ (0 + 1) / ((0 + 1).factorial : ℝ) ≤
      ((sQ * tN / tD + 1 : ℕ) : ℝ) / sQ := by
    have hq' : (0 : ℝ) < sQ := by exact_mod_cast hsQ
    have h1 := le_div_succ (sQ * tN) tD (by unfold tD; norm_num)
    rw [le_div_iff₀ hq']
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    calc (tN : ℝ) / tD * sQ = ((sQ * tN : ℕ) : ℝ) / tD := by push_cast; ring
      _ ≤ _ := h1
  have hP : ∑ l ∈ range (0 + 2), ((tN : ℝ) / tD) ^ l / (l.factorial : ℝ) ≤
      ((sQ + (sQ * tN / tD + 1) : ℕ) : ℝ) / sQ := by
    have hq' : (0 : ℝ) < sQ := by exact_mod_cast hsQ
    have hu' := hu
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hu'
    simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
    rw [Nat.cast_add, add_div, div_self hq'.ne']
    linarith
  have hacc : ((0 : ℕ) : ℝ) / ((sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ))) ≤ Gsum μ ((tN : ℝ) / tD) 0 := by
    have : Gsum μ ((tN : ℝ) / tD) 0 = 0 := by unfold Gsum; rw [Finset.sum_range_zero]
    rw [this, Nat.cast_zero, zero_div]
  have key := loopU_sound (sx := sX) (q := sQ) (a := a) (B := B) (E := Ehi) (tn := tN) (td := tD)
    hsX hsQ hB0 (by unfold tD; norm_num) hμ rfl exp_Ehi hS1 J 0 _ _ _ 0 hx hu hP hacc
  rw [zero_add] at key
  unfold nodeU
  rw [sH_eq]
  exact_mod_cast key

/-- **Upper bound of `UBnd` at one node** (right Riemann endpoint `k/M`). -/
theorem UBnd_node (Cs D : ℝ) (Kn Kd M J k : ℕ) (hM : 0 < M) (hKd : 0 < Kd)
    (hC : (16 / 100) * 2 * (75 / 100) * min Tobs (Cs / 2960) / D ^ 2 * 5 / 32 = (Kn : ℝ) / Kd) :
    UBnd J tCert (lamU3 Cs D ((k : ℝ) / (M : ℝ))) ≤
      1 - (nodeU Kn Kd M J k : ℝ) / ((sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ))) := by
  rw [UBnd_eq_Gsum, tCert_half]
  have := node_sound Cs D Kn Kd M J k hM hKd hC
  linarith

end GwQ9
