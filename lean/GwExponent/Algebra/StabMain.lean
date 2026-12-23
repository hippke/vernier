-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabChirp
import GwExponent.Algebra.StabParams
import GwExponent.Algebra.StabEulerPol

/-!
# Stable circuits: headline theorems (package `StabMain`, STABLE Cor 3.2 asymptotic form)

* `stab_lower_asymp`: for `a > 1/2`, `B ≥ 0`, `c, ε > 0` there are `δ > 0`, `N0` such that for `m ≥ N0`, `h = (log m³)^a`, window
  `[J_crit - 1, j_hi]`, `j_hi ≤ δ log n`: every circuit with H1, `σ_0 > 0`, `(c, K)`-spread, (L), (U), the corrected (TF) on the window
  (`TFC C (k0 j)`, `k0 j · 3^{d_j} ≤ j`) and `‖P_j(v Q_v)‖ ≤ n^B √(j!) σ_0` for all gates of formal degree `> k0 j` satisfies
  `n^{2-ε} < K s`.
* `stab_lower_asymp_stabC`: the same with the hypothesis `Stab_j ≤ n^B` (STABLE's (B)-stability, homogenised constant).

Proof plan. `δ, N0` from `stab_params` with `B + 3` (resp. `B + 4`). Case `s ≥ n²`: spread gives `K ≥ 1` (`gap² ≤ eθ(shift²)` by
Cauchy-Schwarz / `eθ` Jensen, `gap ≥ cσ_0 > 0`), so `n^{2-ε} < n² ≤ s ≤ K s` (`n ≥ 2`). Case `s < n²`: `stab_tf_chirp` with `T = n^B`;
`2 (s+1) √(j_hi!) n^B ≤ n^{B+3} j_hi^{j_hi}` (`s + 1 ≤ n²`, `2 ≤ n`, `√(j_hi!) ≤ j_hi^{j_hi}`: `Nat.factorial_le_pow`), so
`tauJ` with our constant `≥ tauJ` with `n^{B+3} j_hi^{j_hi}` (`nu_tauJ_anti`), and `|shapes_j| ≤ (j+1)^{d_j}` (`nu_card_shapes_le`); combine with
`stab_params` and rearrange as in `spine_lower_asymp` (`Real.rpow_sub`, `div_lt_iff₀`). `_stabC`: `‖P_j(vQ_v)‖ ≤ (j+1) Stab_j √(j!) σ_0`
(`stab_plainE_le`, `stab_bound_stabC`) and `j + 1 ≤ j_hi + 1 ≤ n` for large `m` (`j_hi ≤ δ log n`), so `≤ n^{B+1} √(j!) σ_0`; apply the
first theorem with `B + 1` (take the `δ, N0` of that instance, enlarge `N0` for `log n + 1 ≤ n`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Cauchy-Schwarz for the uniform label mean: `(eθ φ)² ≤ eθ (φ²)` (Jensen for the uniform average). -/
private theorem stabMain_eθ_sq_le {Θ : Type*} [Fintype Θ] (φ : Θ → ℝ) :
    (eθ φ) ^ 2 ≤ eθ (fun θ => φ θ ^ 2) := by
  unfold eθ
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · simp [h0]
  · have hk : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast hpos
    have hS : (∑ θ, φ θ) ^ 2 ≤ (Fintype.card Θ : ℝ) * ∑ θ, φ θ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Θ)) (f := φ)
      simpa [Finset.card_univ] using this
    rw [div_pow, div_le_div_iff₀ (by positivity) hk]
    have := mul_le_mul_of_nonneg_right hS hk.le
    nlinarith [this]

/-- The level `τ_j` is positive for positive parameters. -/
private theorem stabMain_tauJ_pos {c W N h : ℝ} (hc : 0 < c) (hW : 0 < W) (hN : 0 < N) (hh : 0 < h) (j d : ℕ) :
    0 < tauJ c W N h j d := by
  unfold tauJ
  refine lt_min one_pos (Real.rpow_pos_of_pos ?_ _)
  have hf : (0 : ℝ) < Real.sqrt (j.factorial : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos j))
  have hd : (0 : ℝ) < 8 * W * N * h ^ j := by positivity
  exact div_pos (mul_pos hc hf) hd

/-- A larger norm constant `N2 ≥ N1` gives smaller levels (`nu_tauJ_anti`), hence larger ratios; the shape
count is at most `(j+1)^d` (`nu_card_shapes_le`). So the sum at `N1` is at most the sum at `N2`. -/
private theorem stabMain_sum_compare {c W N1 N2 h : ℝ} (hc : 0 < c) (hW : 0 < W) (hN1 : 0 < N1) (hN : N1 ≤ N2)
    (hh : 0 < h) (S : Finset ℕ) :
    ∑ j ∈ S, ((shapes j (dSp j)).card : ℝ) * dSp j / tauJ c W N1 h j (dSp j) ≤
      ∑ j ∈ S, ((j : ℝ) + 1) ^ dSp j * dSp j / tauJ c W N2 h j (dSp j) := by
  apply Finset.sum_le_sum
  intro j _
  have h1 : 0 < tauJ c W N1 h j (dSp j) := stabMain_tauJ_pos hc hW hN1 hh j (dSp j)
  have h2 : 0 < tauJ c W N2 h j (dSp j) := stabMain_tauJ_pos hc hW (lt_of_lt_of_le hN1 hN) hh j (dSp j)
  have h12 : tauJ c W N2 h j (dSp j) ≤ tauJ c W N1 h j (dSp j) := nu_tauJ_anti hc hW hN1 hN hh j (dSp j)
  have hcard : ((shapes j (dSp j)).card : ℝ) ≤ ((j : ℝ) + 1) ^ dSp j := by
    have h' : ((shapes j (dSp j)).card : ℝ) ≤ (((j + 1) ^ dSp j : ℕ) : ℝ) :=
      Nat.cast_le.mpr (nu_card_shapes_le j (dSp j))
    push_cast at h'
    exact h'
  have hd : (0 : ℝ) ≤ dSp j := Nat.cast_nonneg _
  calc ((shapes j (dSp j)).card : ℝ) * dSp j / tauJ c W N1 h j (dSp j)
      ≤ ((j : ℝ) + 1) ^ dSp j * dSp j / tauJ c W N1 h j (dSp j) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hd) h1.le
    _ ≤ ((j : ℝ) + 1) ^ dSp j * dSp j / tauJ c W N2 h j (dSp j) :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (by positivity) _) hd) h2 h12

/-- `stabNum = Stab_j · √(j!) · σ_0` (the identity behind `stab_bound_stabC`; copied since it is private there). -/
private theorem stabMain_stabC_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Circuit ι) (j : ℕ)
    (hσ : 0 < nullVar (cubeFn C)) :
    stabC C j * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) = stabNum C j := by
  have hf : (0 : ℝ) < Real.sqrt (j.factorial : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos j))
  have hs : (0 : ℝ) < Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_pos.2 hσ
  have hf' := hf.ne'
  have hs' := hs.ne'
  unfold stabC
  field_simp

theorem stab_lower_asymp {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (K : ℝ) (jhi : ℕ) (k0 : ℕ → ℕ),
      Jcrit m (hPow a m) - 1 ≤ jhi → (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) → 0 < K →
      IsML (toPoly C) → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K →
      eθ (fun θ => ∑ j ∈ Ico 1 (Jcrit m (hPow a m) - 1),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, TFC C (k0 j) ∧ k0 j * 3 ^ dSp j ≤ j) →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ∀ v ∈ Vset C (k0 j),
        tNorm (plainE C j v) ≤ ((m : ℝ) ^ 3) ^ B * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * C.size := by
  obtain ⟨δ, hδ, N0, hN0⟩ := stab_params (a := a) (B := B + 3) (c := c) (ε := ε) ha (by linarith) hc hε
  refine ⟨δ, hδ, max N0 2, fun m hm C K jhi k0 hjhi hjδ hK hML hσ hsp hL hU hTF hStab => ?_⟩
  have hm1 : N0 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨-, hh, h24, hsum⟩ := hN0 m hm1 jhi hjhi hjδ
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hn2 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hmR 3
    norm_num at this
    linarith
  have hn1 : (1 : ℝ) < (m : ℝ) ^ 3 := by linarith
  have hεpos : (0 : ℝ) < ((m : ℝ) ^ 3) ^ ε := Real.rpow_pos_of_pos hn ε
  have hσ0 : (0 : ℝ) < Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_pos.2 hσ
  have hgap : 0 < gap (chirpMean m (hPow a m)) (cubeFn C) := lt_of_lt_of_le (mul_pos hc hσ0) hsp.1
  by_cases hs : m ^ 6 ≤ C.size
  · -- large circuit: the spread forces `K ≥ 1`, so `K s ≥ n² > n^(2-ε)`
    have hgsq : gap (chirpMean m (hPow a m)) (cubeFn C) ^ 2 ≤
        eθ (fun θ => shift (chirpMean m (hPow a m)) (cubeFn C) θ ^ 2) :=
      stabMain_eθ_sq_le (shift (chirpMean m (hPow a m)) (cubeFn C))
    have hK1 : 1 ≤ K := by
      have h2 : 1 * gap (chirpMean m (hPow a m)) (cubeFn C) ^ 2 ≤
          K * gap (chirpMean m (hPow a m)) (cubeFn C) ^ 2 := by
        linarith [hgsq, hsp.2]
      exact le_of_mul_le_mul_right h2 (pow_pos hgap 2)
    have hsR : (m : ℝ) ^ 6 ≤ (C.size : ℝ) := by exact_mod_cast hs
    calc ((m : ℝ) ^ 3) ^ (2 - ε) < ((m : ℝ) ^ 3) ^ (2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
      _ = ((m : ℝ) ^ 3) ^ 2 := Real.rpow_two _
      _ = (m : ℝ) ^ 6 := by ring
      _ ≤ (C.size : ℝ) := hsR
      _ ≤ K * C.size := le_mul_of_one_le_left (Nat.cast_nonneg _) hK1
  · -- small circuit: the chirp size bound with `T = n^B`, then the parameter bound with `B + 3`
    have hs' : (C.size : ℝ) + 1 ≤ (m : ℝ) ^ 6 := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hs)
    have hTpos : (0 : ℝ) < ((m : ℝ) ^ 3) ^ B := Real.rpow_pos_of_pos hn B
    have hT0 : (0 : ℝ) ≤ ((m : ℝ) ^ 3) ^ B := hTpos.le
    have key := stab_tf_chirp m (by omega) hh hc hK hTpos C hML hσ hsp (jlo := Jcrit m (hPow a m) - 1)
      (jhi := jhi) h24 hjhi hL hU k0 hTF hStab
    have hW : (0 : ℝ) < (jhi : ℝ) - ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) + 1 := by
      have : ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) ≤ (jhi : ℝ) := by exact_mod_cast hjhi
      linarith
    have hN1 : (0 : ℝ) < 2 * (((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * (((m : ℝ) ^ 3) ^ B)) := by
      have hf : (0 : ℝ) < Real.sqrt (jhi.factorial : ℝ) :=
        Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos jhi))
      have hs0 : (0 : ℝ) < (C.size : ℝ) + 1 := by positivity
      exact mul_pos two_pos (mul_pos (mul_pos hs0 hf) hTpos)
    have hNle : 2 * (((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * (((m : ℝ) ^ 3) ^ B)) ≤
        ((m : ℝ) ^ 3) ^ (B + 3) * (jhi : ℝ) ^ jhi := by
      have hF1 : (1 : ℝ) ≤ (jhi.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos jhi)
      have hF2 : (jhi.factorial : ℝ) ≤ (jhi : ℝ) ^ jhi := by exact_mod_cast Nat.factorial_le_pow jhi
      have hsq1 : Real.sqrt (jhi.factorial : ℝ) ≤ (jhi.factorial : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hsq : Real.sqrt (jhi.factorial : ℝ) ≤ (jhi : ℝ) ^ jhi := le_trans hsq1 hF2
      have hJ0 : (0 : ℝ) ≤ (jhi : ℝ) ^ jhi := by positivity
      have hA : ((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) ≤ (m : ℝ) ^ 6 * (jhi : ℝ) ^ jhi :=
        mul_le_mul hs' hsq (Real.sqrt_nonneg _) (by positivity)
      have hpowB : ((m : ℝ) ^ 3) ^ ((B : ℝ) + 3) = ((m : ℝ) ^ 3) ^ B * ((m : ℝ) ^ 3) ^ 3 := by
        rw [Real.rpow_add hn, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hC3 : 2 * (m : ℝ) ^ 6 ≤ ((m : ℝ) ^ 3) ^ 3 := by
        have e : ((m : ℝ) ^ 3) ^ 3 = (m : ℝ) ^ 6 * (m : ℝ) ^ 3 := by ring
        rw [e]
        nlinarith [pow_pos hmpos 6]
      calc 2 * (((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * (((m : ℝ) ^ 3) ^ B))
          = 2 * ((((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ)) * ((m : ℝ) ^ 3) ^ B) := by ring
        _ ≤ 2 * (((m : ℝ) ^ 6 * (jhi : ℝ) ^ jhi) * ((m : ℝ) ^ 3) ^ B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hT0) (by norm_num)
        _ = (2 * (m : ℝ) ^ 6) * (jhi : ℝ) ^ jhi * ((m : ℝ) ^ 3) ^ B := by ring
        _ ≤ ((m : ℝ) ^ 3) ^ 3 * (jhi : ℝ) ^ jhi * ((m : ℝ) ^ 3) ^ B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 hJ0) hT0
        _ = ((m : ℝ) ^ 3) ^ ((B : ℝ) + 3) * (jhi : ℝ) ^ jhi := by rw [hpowB]; ring
    have hcmp := stabMain_sum_compare hc hW hN1 hNle hh (Finset.Icc (Jcrit m (hPow a m) - 1) jhi)
    have hA4 : (0 : ℝ) ≤ 4 * 729 * (Cbox8 : ℝ) * K * C.size :=
      mul_nonneg (mul_nonneg (by positivity) hK.le) (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hcmp hA4
    have hKs : (0 : ℝ) ≤ K * C.size := mul_nonneg hK.le (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left hsum hKs
    have chain : (m : ℝ) ^ 6 < K * C.size * ((m : ℝ) ^ 3) ^ ε := by
      linarith [key, h1, h2]
    rw [Real.rpow_sub hn, div_lt_iff₀ hεpos, Real.rpow_two]
    calc ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
      _ < K * C.size * ((m : ℝ) ^ 3) ^ ε := chain

theorem stab_lower_asymp_stabC {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (K : ℝ) (jhi : ℕ) (k0 : ℕ → ℕ),
      Jcrit m (hPow a m) - 1 ≤ jhi → (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) → 0 < K →
      IsML (toPoly C) → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K →
      eθ (fun θ => ∑ j ∈ Ico 1 (Jcrit m (hPow a m) - 1),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, TFC C (k0 j) ∧ k0 j * 3 ^ dSp j ≤ j) →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, stabC C j ≤ ((m : ℝ) ^ 3) ^ B) →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * C.size := by
  obtain ⟨δ, hδ, N0, hN0⟩ := stab_lower_asymp (a := a) (B := B + 1) (c := c) (ε := ε) ha (by linarith) hc hε
  refine ⟨min δ 1, lt_min hδ one_pos, max N0 1,
    fun m hm C K jhi k0 hjhi hjδ hK hML hσ hsp hL hU hTF hSC => ?_⟩
  have hm1 : N0 ≤ m := le_trans (le_max_left _ _) hm
  have hm1' : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1'
  have hn1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hmR
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by linarith
  have hlog : 0 ≤ Real.log ((m : ℝ) ^ 3) := Real.log_nonneg hn1
  have hδ' : (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) :=
    le_trans hjδ (mul_le_mul_of_nonneg_right (min_le_left δ 1) hlog)
  apply hN0 m hm1 C K jhi k0 hjhi hδ' hK hML hσ hsp hL hU hTF
  intro j hj v hv
  have hjhi' : j ≤ jhi := (Finset.mem_Icc.mp hj).2
  have hv' : v < C.size := by
    unfold Vset at hv
    exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
  -- `j + 1 ≤ n`: `jhi ≤ min δ 1 · log n ≤ log n ≤ n - 1`
  have hjn : (j : ℝ) + 1 ≤ (m : ℝ) ^ 3 := by
    have h1 : (j : ℝ) ≤ jhi := by exact_mod_cast hjhi'
    have h2 : (jhi : ℝ) ≤ Real.log ((m : ℝ) ^ 3) :=
      le_trans hjδ (mul_le_of_le_one_left hlog (min_le_right δ 1))
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) ^ 3 by linarith)
    linarith
  have hσ0' : (0 : ℝ) ≤ Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_nonneg _
  have hid := stabMain_stabC_mul C j hσ
  have hY : stabC C j * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) ≤
      ((m : ℝ) ^ 3) ^ B * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hSC j hj) (Real.sqrt_nonneg _)) hσ0'
  have hYY : stabNum C j ≤ ((m : ℝ) ^ 3) ^ B * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
    rw [← hid]
    exact hY
  have hpos1 : (0 : ℝ) ≤ ((m : ℝ) ^ 3) ^ B * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
    have : (0 : ℝ) ≤ ((m : ℝ) ^ 3) ^ B := Real.rpow_nonneg (by positivity) B
    positivity
  calc tNorm (plainE C j v) ≤ ((j : ℝ) + 1) * stabNum C j := stab_plainE_le C j hv'
    _ ≤ ((j : ℝ) + 1) * (((m : ℝ) ^ 3) ^ B * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) :=
        mul_le_mul_of_nonneg_left hYY (by positivity)
    _ ≤ (m : ℝ) ^ 3 * (((m : ℝ) ^ 3) ^ B * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) :=
        mul_le_mul_of_nonneg_right hjn hpos1
    _ = ((m : ℝ) ^ 3) ^ (B + 1) * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
        rw [Real.rpow_add hn, Real.rpow_one]
        ring

end GwExponent.Algebra
