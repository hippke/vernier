-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYChirp
import GwExponent.Algebra.SpYTyAsymp
import GwExponent.Algebra.SpYNoWin
import GwExponent.Algebra.SpXParams

/-!
# Part SpY headline: the spine theorem at `a = 1/2` without degree window and without multilinearity

Source: SPINE2.md Cor 3.2 (b) "the same holds without multilinearity, under (N_X) and formal degree ≤ D_max as in
Cor 2.7", Cor 2.7, Thm 5.1 (asymptotic form). Chirp labels, `n = m³`, `L = ln n`, signal `h = Cs √L`
(`hHalf Cs m`), window `[jLoHalf Cs m, jHi h m]` (SPINE2's `j_lo = min{j ≥ 8 : λ_j ≥ L^{-3}}`, `j_hi = ⌊e² h²⌋ + ⌊L⌋`).
For all `Cs, B, c, ε > 0` there is `N0` such that for `m ≥ N0`, every circuit `C` over the chirp letters with formal
degree `≤ dmaxHalf m = ⌊L^{3/2}/(ln L)^4⌋`, `σ > 0`, `(c, K)`-spread, and (N_X) with `N'' = n^B` on the window:
`n^{2-ε} < K · s`. No multilinearity (H1), no degree window (W), no tail hypotheses, no hypothesis on the chirp.
If the window is empty (`jLoHalf = jHi + 1`, e.g. `Cs² < 2`) the hypotheses are inconsistent for large `m`
(Cor 3.2 (a): no spread detector exists at all), so the statement is not vacuous only for windows that occur.

Proof plan. `spx_params_half` with `ε/4` (SpXParams) gives `N1`; `tyB_half` with `ε/4` (SpYTyAsymp) gives `N2`; take
`N0 ≥ N1, N2` and so large that `4·729·Cbox8 ≤ n^{ε/2}`. Case split on the definition of `jLoHalf`:
* window nonempty: `jlo := min'`, `8 ≤ jlo ≤ jhi`, `λ_jlo ≥ L^{-3}`, `λ_j < L^{-3}` on `[8, jlo)` (minimality,
  `Finset.min'_le`); (i) gives `winErr m h jlo ≤ c/8`, (ii) the high tail, (iii) `24 ≤ jlo` and
  `∑ d_j/τ_j ≤ n^{ε/4}`; `tyB ≤ n^{ε/4}` for `d_j ≤ dSp jhi` (`Nat.log_mono_right`, `Nat.div_le_div_right`);
  `spy_size_bound_chirp` with `S = cutS (dmaxHalf m)` (`one_le_cutS`), `N = n^B` (`Real.rpow_pos_of_pos`);
  `m⁶ = n²`, so `n² < K s n^{ε}` and `n^{2-ε} < K s` (`Real.rpow_sub`, `Real.rpow_natCast`).
* window empty: `spx_low_tail` with `j0 = jhi + 1` and (i), `spx_high_tail` with `j1 = jhi` and (ii), then
  `spy_no_window` (SpYNoWin) gives `False`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `tauJ` is positive when `c, W, N, h > 0` (rpow of a positive base, then `min` with `1`). -/
private lemma spy_tauJ_pos {c W N h : ℝ} (hc : 0 < c) (hW : 0 < W) (hN : 0 < N) (hh : 0 < h) (j d : ℕ) :
    0 < tauJ c W N h j d := by
  unfold tauJ
  refine lt_min one_pos (Real.rpow_pos_of_pos ?_ _)
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hden : 0 < 8 * W * N * h ^ j := mul_pos (mul_pos (mul_pos (by norm_num) hW) hN) (pow_pos hh j)
  exact div_pos (mul_pos hc (Real.sqrt_pos.2 hf)) hden

/-- `dSp` is monotone in `j`. -/
private lemma spy_dSp_mono {j k : ℕ} (hjk : j ≤ k) : dSp j ≤ dSp k := by
  unfold dSp
  exact Nat.log_mono_right (Nat.div_le_div_right hjk)

/-- `((m : ℝ)^3)^e → ∞` as `m → ∞` for `e > 0`. -/
private lemma spy_cube_rpow_tendsto {e : ℝ} (he : 0 < e) :
    Filter.Tendsto (fun m : ℕ => ((m : ℝ) ^ 3) ^ e) Filter.atTop Filter.atTop := by
  have hcube : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 3) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_atTop he).comp hcube

/-- Case split on the window: either it is empty (`jLoHalf = jHi + 1`, every `j ∈ [8, jHi]` has `λ_j < L^{-3}`),
or `jLoHalf = jlo` is the least `j ∈ [8, jHi]` with `L^{-3} ≤ λ_j`, and `λ_j < L^{-3}` on `[8, jlo)`. -/
private lemma spy_jLo_cases (Cs : ℝ) (m : ℕ) :
    (jLoHalf Cs m = jHi (hHalf Cs m) m + 1 ∧
      ∀ j ∈ Icc 8 (jHi (hHalf Cs m) m),
        lamJ m (hHalf Cs m) j < Real.log ((m : ℝ) ^ 3) ^ (-3 : ℝ)) ∨
    ∃ jlo : ℕ, jLoHalf Cs m = jlo ∧ 8 ≤ jlo ∧ jlo ≤ jHi (hHalf Cs m) m ∧
      Real.log ((m : ℝ) ^ 3) ^ (-3 : ℝ) ≤ lamJ m (hHalf Cs m) jlo ∧
      ∀ j ∈ Ico 8 jlo, lamJ m (hHalf Cs m) j < Real.log ((m : ℝ) ^ 3) ^ (-3 : ℝ) := by
  unfold jLoHalf
  split_ifs with hne
  · obtain ⟨hI, hlam⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    obtain ⟨h8, hjh⟩ := Finset.mem_Icc.1 hI
    refine Or.inr ⟨_, rfl, h8, hjh, hlam, ?_⟩
    intro j hj
    by_contra hcon
    push Not at hcon
    have hjle : j ≤ jHi (hHalf Cs m) m := by
      have := (Finset.mem_Ico.1 hj).2
      omega
    have hjF : j ∈ (Icc 8 (jHi (hHalf Cs m) m)).filter
        (fun j => Real.log ((m : ℝ) ^ 3) ^ (-3 : ℝ) ≤ lamJ m (hHalf Cs m) j) :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 hj).1, hjle⟩, hcon⟩
    exact absurd (Finset.min'_le _ _ hjF) (not_le.2 (Finset.mem_Ico.1 hj).2)
  · refine Or.inl ⟨rfl, ?_⟩
    intro j hj
    by_contra hcon
    push Not at hcon
    exact hne ⟨j, Finset.mem_filter.2 ⟨hj, hcon⟩⟩

theorem spy_lower_half {Cs B c ε : ℝ} (hCs : 0 < Cs) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (K : ℝ) (i0 : CIdx m),
      (toPoly C).totalDegree ≤ dmaxHalf m → 0 < K → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hHalf Cs m)) (cubeFn C) c K →
      (∀ j ∈ Icc (jLoHalf Cs m) (jHi (hHalf Cs m) m),
        nXSum i0 C (dmaxHalf m) j ≤
          ((m : ℝ) ^ 3) ^ B * Real.sqrt (nullVar (cubeFn C)) / Real.sqrt (j.factorial : ℝ)) →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * C.size := by
  have hε4 : (0 : ℝ) < ε / 4 := by linarith
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨N1, hN1⟩ := spx_params_half (ε := ε / 4) hCs hB hc hε4
  obtain ⟨N2, hN2⟩ := tyB_half (ε := ε / 4) hCs hε4
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.1
    ((spy_cube_rpow_tendsto hε2).eventually_ge_atTop (4 * 729 * (Cbox8 : ℝ)))
  refine ⟨N1 + N2 + N3 + 2, fun m hm C K i0 hdeg hK hσ hsp hNX => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hi, hii, hiii⟩ := hN1 m (by omega)
  have hT := hN2 m (by omega)
  have hbox := hN3 m (by omega)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hn1 : (1 : ℝ) < (m : ℝ) ^ 3 := by
    have h8 : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hm2R 3
    norm_num at h8
    linarith
  have hn0 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
  have hL : 0 < Real.log ((m : ℝ) ^ 3) := Real.log_pos hn1
  have hhpos : 0 < hHalf Cs m := by
    unfold hHalf
    exact mul_pos hCs (Real.sqrt_pos.2 hL)
  have hNpos : 0 < ((m : ℝ) ^ 3) ^ B := Real.rpow_pos_of_pos hn0 _
  have hσ0 : 0 ≤ Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_nonneg _
  rcases spy_jLo_cases Cs m with ⟨_, hbelow⟩ | ⟨jlo, hjlo, h8, hjlh, hLam, hmin⟩
  · -- empty window: the low tail `[1, jhi+1)` and the high tail `(jhi, |ι|]` cover every degree
    exfalso
    have hLn : winErr m (hHalf Cs m) (jHi (hHalf Cs m) m + 1) ≤ c / 8 :=
      hi _ (fun j hj => hbelow j (Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 hj).1, by
        have := (Finset.mem_Ico.1 hj).2
        omega⟩)) le_rfl
    have hL : eθ (fun θ => ∑ j ∈ Ico 1 (jHi (hHalf Cs m) m + 1),
        |degPart (cubeFn C) j (chirpMean m (hHalf Cs m) θ)|) ≤
        c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
      refine (spx_low_tail m hm1 (hHalf Cs m) (cubeFn C) _).trans ?_
      have := mul_le_mul_of_nonneg_left hLn hσ0
      linarith
    have hU : eθ (fun θ => ∑ j ∈ Ioc (jHi (hHalf Cs m) m) (Fintype.card (CIdx m)),
        |degPart (cubeFn C) j (chirpMean m (hHalf Cs m) θ)|) ≤
        c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
      refine (spx_high_tail m hm1 (hHalf Cs m) (cubeFn C) _).trans ?_
      have := mul_le_mul_of_nonneg_left (hii (Fintype.card (CIdx m))) hσ0
      linarith
    exact spy_no_window (chirpMean m (hHalf Cs m)) (cubeFn C) hc hK hσ hsp (Nat.lt_succ_self _) hL hU
  · -- nonempty window: `jlo` is the least good index; the chirp size bound and the window numerics apply
    rw [hjlo] at hNX
    obtain ⟨h24, hsum⟩ := hiii jlo h8 hjlh hLam
    have hLn : winErr m (hHalf Cs m) jlo ≤ c / 8 := hi jlo hmin (by omega)
    have hUn := hii (Fintype.card (CIdx m))
    have hkey := spy_size_bound_chirp m hm1 hhpos hc hK hNpos i0 C hdeg (cutS (dmaxHalf m)) (one_le_cutS _)
      hσ hsp h24 hjlh hLn hUn hNX
    set h := hHalf Cs m with hh_def
    set jhi := jHi h m with hjhi_def
    set N := ((m : ℝ) ^ 3) ^ B with hN_def
    set S := cutS (dmaxHalf m) with hS_def
    -- every window term is positive
    have hτ : ∀ j ∈ Icc jlo jhi, 0 < tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) := by
      intro j _
      refine spy_tauJ_pos hc ?_ hNpos hhpos j (dSp j)
      have : (jlo : ℝ) ≤ (jhi : ℝ) := by exact_mod_cast hjlh
      linarith
    -- term-by-term bound: `tyB ≤ n^{ε/4}` and `d_j ≤ d_{jhi}`
    have hterm : ∀ j ∈ Icc jlo jhi,
        (tyB (dmaxHalf m) (dSp j) S : ℝ) * dSp j / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) ≤
          ((m : ℝ) ^ 3) ^ (ε / 4) * ((dSp j : ℝ) / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j)) := by
      intro j hj
      have hdj : dSp j ≤ dSp jhi := spy_dSp_mono (Finset.mem_Icc.1 hj).2
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hT (dSp j) hdj)
        (div_nonneg (Nat.cast_nonneg _) (hτ j hj).le)
    have hsumle : ∑ j ∈ Icc jlo jhi, (tyB (dmaxHalf m) (dSp j) S : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) ≤ ((m : ℝ) ^ 3) ^ (ε / 4) * ((m : ℝ) ^ 3) ^ (ε / 4) := by
      calc _ ≤ ∑ j ∈ Icc jlo jhi, ((m : ℝ) ^ 3) ^ (ε / 4) *
              ((dSp j : ℝ) / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j)) := Finset.sum_le_sum hterm
        _ = ((m : ℝ) ^ 3) ^ (ε / 4) *
              ∑ j ∈ Icc jlo jhi, ((dSp j : ℝ) / tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((m : ℝ) ^ 3) ^ (ε / 4) * ((m : ℝ) ^ 3) ^ (ε / 4) :=
            mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hn0.le _)
    have hS0 : 0 ≤ ∑ j ∈ Icc jlo jhi, (tyB (dmaxHalf m) (dSp j) S : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j) :=
      Finset.sum_nonneg fun j hj => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (hτ j hj).le
    -- the two `n^{ε/4}` factors make `n^{ε/2}`, and `n^{ε/2} · n^{ε/2} = n^ε`
    have hsplit : ((m : ℝ) ^ 3) ^ (ε / 4) * ((m : ℝ) ^ 3) ^ (ε / 4) = ((m : ℝ) ^ 3) ^ (ε / 2) := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    have hsplit2 : ((m : ℝ) ^ 3) ^ (ε / 2) * ((m : ℝ) ^ 3) ^ (ε / 2) = ((m : ℝ) ^ 3) ^ ε := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    have hT0 : 0 ≤ ((m : ℝ) ^ 3) ^ (ε / 2) := Real.rpow_nonneg hn0.le _
    have hS_le := hsumle.trans_eq hsplit
    have hX : 0 ≤ K * C.size := mul_nonneg hK.le (Nat.cast_nonneg _)
    generalize hSdef : (∑ j ∈ Icc jlo jhi, (tyB (dmaxHalf m) (dSp j) S : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) N h j (dSp j)) = Sm at hkey hS0 hS_le
    -- `4·729·Cbox8 ≤ T` and `Sm ≤ T` with `T = n^{ε/2}`, so `m⁶ < K s T² = K s n^ε`
    have h1 : 4 * 729 * (Cbox8 : ℝ) * (K * C.size * Sm) ≤
        ((m : ℝ) ^ 3) ^ (ε / 2) * (K * C.size * ((m : ℝ) ^ 3) ^ (ε / 2)) :=
      mul_le_mul hbox (mul_le_mul_of_nonneg_left hS_le hX) (mul_nonneg hX hS0) hT0
    have hfin : (m : ℝ) ^ 6 < K * C.size * ((m : ℝ) ^ 3) ^ ε := by
      calc (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * C.size * Sm := hkey
        _ = 4 * 729 * (Cbox8 : ℝ) * (K * C.size * Sm) := by ring
        _ ≤ ((m : ℝ) ^ 3) ^ (ε / 2) * (K * C.size * ((m : ℝ) ^ 3) ^ (ε / 2)) := h1
        _ = K * C.size * (((m : ℝ) ^ 3) ^ (ε / 2) * ((m : ℝ) ^ 3) ^ (ε / 2)) := by ring
        _ = K * C.size * ((m : ℝ) ^ 3) ^ ε := by rw [hsplit2]
    -- `n^{2-ε} = n² / n^ε` and `n² = m⁶`
    rw [Real.rpow_sub hn0, Real.rpow_two, div_lt_iff₀ (Real.rpow_pos_of_pos hn0 ε)]
    have e6 : ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
    rw [e6]
    exact hfin

end GwExponent.Algebra
