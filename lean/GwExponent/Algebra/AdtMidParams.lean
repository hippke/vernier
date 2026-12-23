-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtChirp
import GwExponent.Algebra.SpineTau

/-!
# Mid-degree constant of Cor 3.4 is `n^{o(1)}` (package `AdtMidParams`)

Source: `ADT.md` Cor 3.4 proof, "Mid: …". The window is `[j0, jhi]` with `j0 = adtJ0 m = max 24 ⌈ln L⌉`
(growing, so `d_j ≥ d_{j0} → ∞`) and `jhi ≤ δ L` (the finite form of the notes' `jhi = L/ψ`, `ψ → ∞`).

Statement (`mid_params`). For `a > 0`, `B ≥ 0`, `τ > 0`, `ε > 0` there are `δ > 0` and `N0` such that for `m ≥ N0` and
every `jhi` with `adtJ0 m ≤ jhi ≤ δ L`: `κ_mid(729 Cbox8, τ, N = (m³)^B, h = L^a, j0, jhi) ≤ (m³)^ε / 4`.

Proof plan (`n = m³`, `L = ln n`, `W = jhi - j0 + 1 ≤ δ L`, `d = dSp j = ⌊log₃(j/8)⌋`).
* `1/τ_j = max(1, (2 W N h^j / (τ √(j!)))^{2/d})` (`tauJ`, `min_def`, `Real.rpow_neg`/`inv_rpow`); drop `√(j!) ≥ 1`.
* `ln(2 W N h^j/τ) ≤ ln(2δL/τ) + B L + a j ln L`.
* `d ≥ d_{j0} → ∞`: `j0 ≥ ln L`, so `d_{j0} ≥ log₃(ln L/8) - 1` (`Nat.lt_pow_succ_log_self`, `Nat.log` monotone
  `Nat.log_mono_right`). Hence `(2/d)(ln(2δL/τ) + B L) ≤ (ε/4) L` for large `m`.
* `(2/d) a j ln L ≤ (ε/4) L` for `j ≤ δ L`: `d ≥ log₃(j/24)` (`Nat.lt_pow_succ_log_self`); for `j ≥ 72`,
  `j / log₃(j/24)` is increasing, so `≤ δ L ln 3 / ln(δL/24)` at `j = δL`, and `ln L / ln(δL/24) ≤ 2` for large `L`;
  choose `δ = ε / (32 a ln 3 + 1)`. For `24 ≤ j < 72` the term is `≤ 144 a ln L ≤ (ε/4) L` for large `m`.
  (Model the real analysis on `SpineParams`.)
* Prefactor: `(j+1)^d d ≤ (L+1)^{log₃ L + 1}·log₃ L = exp(O((ln L)²)) ≤ n^{ε/8}`; number of terms `≤ δL + 1`;
  `729 Cbox8` constant. Total `≤ n^{ε/2} · n^{o(1)} ≤ n^ε/4` for large `m`.
-/

open Finset Filter Topology

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Crude bound for the reciprocal level: `1 / τ_j ≤ 2 exp(2U/d)` when `8 W N h^j / c ≤ exp U`, `U ≥ 0`, `d ≥ 1`.
(Copy of the `SpineParams` helper; uses `√(j!) ≥ 1`.) -/
private lemma inv_tauJ_le' {c W N h U : ℝ} (hc : 0 < c) (hW : 0 < W) (hN : 0 < N) (hh : 0 < h)
    (j d : ℕ) (hd : 1 ≤ d) (hU : 0 ≤ U) (hY : 8 * W * N * h ^ j / c ≤ Real.exp U) :
    1 / tauJ c W N h j d ≤ 2 * Real.exp (2 * U / d) := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hs1 : (1 : ℝ) ≤ Real.sqrt (j.factorial : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))
  have hG : 0 < 8 * W * N * h ^ j := by positivity
  have hXpos : 0 < c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j) :=
    div_pos (mul_pos hc (by linarith)) hG
  have hXinv : (c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j))⁻¹ ≤ 8 * W * N * h ^ j / c := by
    rw [inv_div]
    exact div_le_div_of_nonneg_left hG.le hc (le_mul_of_one_le_right hc.le hs1)
  unfold tauJ
  rcases le_total 1 ((c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j)) ^ ((2 : ℝ) / d)) with h1 | h1
  · rw [min_eq_left h1, div_one]
    have := Real.one_le_exp (show (0 : ℝ) ≤ 2 * U / d by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      positivity)
    linarith
  · rw [min_eq_right h1]
    have hd0 : (0 : ℝ) ≤ (2 : ℝ) / d := by positivity
    have e1 : 1 / (c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j)) ^ ((2 : ℝ) / d)
        = (c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j))⁻¹ ^ ((2 : ℝ) / d) := by
      rw [Real.inv_rpow hXpos.le, one_div]
    have e2 := Real.rpow_le_rpow (inv_nonneg.2 hXpos.le) hXinv hd0
    have e3 := Real.rpow_le_rpow (div_pos hG hc).le hY hd0
    have e4 : Real.exp U ^ ((2 : ℝ) / d) = Real.exp (2 * U / d) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [e1]
    linarith [Real.exp_pos (2 * U / d)]

/-- For `j ≥ 24` and `d = dSp j`: `8 · 3^d ≤ j < 24 · 3^d`. -/
private lemma dSp_window {j : ℕ} (hj : 24 ≤ j) : 8 * 3 ^ dSp j ≤ j ∧ j < 24 * 3 ^ dSp j := by
  refine ⟨(dSp_spec hj).2, ?_⟩
  have h := Nat.lt_pow_succ_log_self (b := 3) (by norm_num) (j / 8)
  unfold dSp
  simp only [Nat.succ_eq_add_one, pow_succ] at h ⊢
  generalize 3 ^ Nat.log 3 (j / 8) = P at h ⊢
  omega

/-- One term of the mid window: `(j+1)^d d / τ_j ≤ exp (ε L / 2)` once the budget `2U/d` is at most `ε L / 4`
and `Q(L) := log(2L) + (log L / log 3) log(2L) ≤ ε L / 4`. -/
private lemma mid_term_le {a B c ε L W : ℝ} {j d : ℕ}
    (ha : 0 < a) (hB : 0 ≤ B) (hc : 0 < c) (hcL : c ≤ 8 * L) (hL0 : 0 < L) (hL1 : 1 ≤ L)
    (hjL : (j : ℝ) ≤ L) (hd1 : 1 ≤ d) (hd2 : (8 : ℝ) * 3 ^ d ≤ j)
    (hW0 : 0 < W) (hWL : W ≤ L)
    (hQ : Real.log (2 * L) + (Real.log L / Real.log 3) * Real.log (2 * L) ≤ ε * L / 4)
    (hU : 2 * (Real.log (8 * L / c) + L * B + j * (Real.log L * a)) / d ≤ ε * L / 4) :
    ((j : ℝ) + 1) ^ d * (d : ℝ) / tauJ c W (Real.exp (L * B)) (L ^ a) j d ≤ Real.exp (ε * L / 2) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h3d : (3 : ℝ) ^ d ≤ L := by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) d]
  have hdL : (d : ℝ) ≤ L := by
    have : (d : ℝ) ≤ 3 ^ d := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    linarith
  have hdlog : (d : ℝ) * Real.log 3 ≤ Real.log L := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h3d
  have hd' : (d : ℝ) ≤ Real.log L / Real.log 3 := (le_div_iff₀ hlog3).2 (by linarith)
  set U : ℝ := Real.log (8 * L / c) + L * B + j * (Real.log L * a) with hUdef
  have hU0 : 0 ≤ U := by
    have h8 : 0 ≤ Real.log (8 * L / c) := Real.log_nonneg ((one_le_div hc).2 hcL)
    have h1 : 0 ≤ L * B := mul_nonneg hL0.le hB
    have h2 : 0 ≤ (j : ℝ) * (Real.log L * a) := mul_nonneg hj0 (mul_nonneg hlogL ha.le)
    linarith
  have hLa : L ^ a = Real.exp (Real.log L * a) := Real.rpow_def_of_pos hL0 a
  have hHpos : 0 < L ^ a := Real.rpow_pos_of_pos hL0 a
  have hexpU : Real.exp U = (8 * L / c) * Real.exp (L * B) * (L ^ a) ^ j := by
    rw [hUdef, Real.exp_add, Real.exp_add, Real.exp_log (by positivity), hLa, ← Real.exp_natCast_mul]
  have hY : 8 * W * Real.exp (L * B) * (L ^ a) ^ j / c ≤ Real.exp U := by
    rw [hexpU]
    have hHj : 0 ≤ (L ^ a) ^ j := (pow_pos hHpos j).le
    have hWN : 8 * W * Real.exp (L * B) * (L ^ a) ^ j ≤ 8 * L * Real.exp (L * B) * (L ^ a) ^ j := by
      apply mul_le_mul_of_nonneg_right _ hHj
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith
    calc 8 * W * Real.exp (L * B) * (L ^ a) ^ j / c
        ≤ 8 * L * Real.exp (L * B) * (L ^ a) ^ j / c := div_le_div_of_nonneg_right hWN hc.le
      _ = 8 * L / c * Real.exp (L * B) * (L ^ a) ^ j := by ring
  have hτ := inv_tauJ_le' hc hW0 (Real.exp_pos _) hHpos j d hd1 hU0 hY
  have hL2 : (0 : ℝ) < 2 * L := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hPbound : ((j : ℝ) + 1) ^ d ≤ Real.exp ((Real.log L / Real.log 3) * Real.log (2 * L)) := by
    rw [show ((j : ℝ) + 1) ^ d = Real.exp ((d : ℝ) * Real.log ((j : ℝ) + 1)) by
      rw [Real.exp_natCast_mul, Real.exp_log hj1]]
    apply Real.exp_le_exp.2
    have hl1 : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hl2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * L) := Real.log_le_log hj1 (by linarith)
    exact mul_le_mul hd' hl2 hl1 (div_nonneg hlogL hlog3.le)
  have hfin : Real.log (2 * L) + (Real.log L / Real.log 3) * Real.log (2 * L) + 2 * U / d
      ≤ ε * L / 2 := by
    linarith [hQ, hU]
  have h1 : ((j : ℝ) + 1) ^ d * (d : ℝ)
      ≤ Real.exp ((Real.log L / Real.log 3) * Real.log (2 * L)) * L :=
    mul_le_mul hPbound hdL (Nat.cast_nonneg d) (Real.exp_pos _).le
  have hτpos : 0 < tauJ c W (Real.exp (L * B)) (L ^ a) j d :=
    tauJ_pos hc hW0 (Real.exp_pos _) hHpos j d
  have h2 : 0 ≤ 1 / tauJ c W (Real.exp (L * B)) (L ^ a) j d := (one_div_pos.2 hτpos).le
  have hexp2L : Real.exp (Real.log (2 * L)) = 2 * L := Real.exp_log hL2
  calc ((j : ℝ) + 1) ^ d * (d : ℝ) / tauJ c W (Real.exp (L * B)) (L ^ a) j d
      = ((j : ℝ) + 1) ^ d * (d : ℝ) * (1 / tauJ c W (Real.exp (L * B)) (L ^ a) j d) := by ring
    _ ≤ (Real.exp ((Real.log L / Real.log 3) * Real.log (2 * L)) * L) * (2 * Real.exp (2 * U / d)) :=
        mul_le_mul h1 hτ h2 (mul_nonneg (Real.exp_pos _).le hL0.le)
    _ = Real.exp (Real.log (2 * L) + (Real.log L / Real.log 3) * Real.log (2 * L) + 2 * U / d) := by
        rw [Real.exp_add, Real.exp_add, hexp2L]
        ring
    _ ≤ Real.exp (ε * L / 2) := Real.exp_le_exp.2 hfin

/-- The per-degree budget: `2 (log(8L/c) + L B + j a log L) / d ≤ ε L / 4` for `j ≤ δ L`, `d = dSp j`, provided
`d` is large (`24 B ≤ ε d`), `2 log(8L/c) ≤ ε L/12`, and `log L ≤ (ε/(12a)) √L`. Case `j ≤ √L/2` uses `d ≥ 1`;
case `j > √L/2` gives `d log 3 ≥ log L / 4` from `3^d ≥ √L/48`. -/
private lemma U_budget {a B c ε L δ : ℝ} {j d : ℕ} (ha : 0 < a) (hε : 0 < ε)
    (hL0 : 0 < L) (hX0 : 0 ≤ Real.log (8 * L / c)) (hX : 2 * Real.log (8 * L / c) ≤ ε * L / 12)
    (hjδ : (j : ℝ) ≤ δ * L) (hδ3 : 8 * a * Real.log 3 * δ ≤ ε / 12)
    (hd1 : 1 ≤ d) (hdB : 24 * B ≤ ε * (d : ℝ)) (hd3 : (j : ℝ) < 24 * 3 ^ d)
    (hlog4 : 4 * Real.log 48 ≤ Real.log L)
    (hsq : Real.log L ≤ ε / (12 * a) * Real.sqrt L) :
    2 * (Real.log (8 * L / c) + L * B + j * (Real.log L * a)) / d ≤ ε * L / 4 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog48 : 0 < Real.log 48 := Real.log_pos (by norm_num)
  have hlogL : 0 ≤ Real.log L := by linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsqsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have ha' : a ≠ 0 := ha.ne'
  -- (a) the logarithm of 8L/c
  have hA : 2 * Real.log (8 * L / c) / d ≤ ε * L / 12 := by
    have h1 : 2 * Real.log (8 * L / c) / d ≤ 2 * Real.log (8 * L / c) :=
      div_le_self (by linarith) hd1r
    linarith
  -- (b) the B-term, using d ≥ 24 B / ε
  have hB' : 2 * (L * B) / d ≤ ε * L / 12 := by
    rw [div_le_iff₀ hdpos]
    nlinarith [mul_le_mul_of_nonneg_left hdB hL0.le]
  -- (c) the j-term
  have hC : 2 * ((j : ℝ) * (Real.log L * a)) / d ≤ ε * L / 12 := by
    rcases le_total (j : ℝ) (Real.sqrt L / 2) with hcase | hcase
    · have h1 : 2 * ((j : ℝ) * (Real.log L * a)) ≤ Real.sqrt L * (Real.log L * a) := by
        have := mul_le_mul_of_nonneg_right (show 2 * (j : ℝ) ≤ Real.sqrt L by linarith)
          (mul_nonneg hlogL ha.le)
        linarith
      have h2 := mul_le_mul_of_nonneg_left hsq (mul_nonneg ha.le hsqL.le)
      have h3 : a * Real.sqrt L * (ε / (12 * a) * Real.sqrt L) = ε / 12 * (Real.sqrt L * Real.sqrt L) := by
        field_simp
      rw [hsqsq] at h3
      have h4 : 2 * ((j : ℝ) * (Real.log L * a)) / d ≤ 2 * ((j : ℝ) * (Real.log L * a)) :=
        div_le_self (by positivity) hd1r
      nlinarith [h1, h2, h3, h4]
    · have hpos : 0 < Real.sqrt L / 48 := div_pos hsqL (by norm_num)
      have hlt : Real.sqrt L / 48 ≤ (3 : ℝ) ^ d := by linarith [hd3, hcase]
      have hlog := Real.log_le_log hpos hlt
      rw [Real.log_pow, Real.log_div hsqL.ne' (by norm_num), Real.log_sqrt hL0.le] at hlog
      have h4 : Real.log L ≤ 4 * ((d : ℝ) * Real.log 3) := by linarith
      have h8 : 8 * a * Real.log 3 * (j : ℝ) ≤ ε * L / 12 := by
        have h81 : 8 * a * Real.log 3 * (j : ℝ) ≤ 8 * a * Real.log 3 * (δ * L) :=
          mul_le_mul_of_nonneg_left hjδ (by have := mul_pos ha hlog3; linarith)
        nlinarith [mul_le_mul_of_nonneg_right hδ3 hL0.le]
      have h5 : 2 * ((j : ℝ) * a) * Real.log L ≤ 2 * ((j : ℝ) * a) * (4 * ((d : ℝ) * Real.log 3)) :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hj0 ha.le))
      have h6 : 2 * ((j : ℝ) * a) * (4 * ((d : ℝ) * Real.log 3)) = (8 * a * Real.log 3 * (j : ℝ)) * d := by
        ring
      have h7 : (8 * a * Real.log 3 * (j : ℝ)) * d ≤ (ε * L / 12) * d :=
        mul_le_mul_of_nonneg_right h8 hdpos.le
      rw [div_le_iff₀ hdpos]
      nlinarith [h5, h6, h7]
  have hsplit : 2 * (Real.log (8 * L / c) + L * B + j * (Real.log L * a)) / d
      = 2 * Real.log (8 * L / c) / d + 2 * (L * B) / d + 2 * ((j : ℝ) * (Real.log L * a)) / d := by
    ring
  rw [hsplit]
  linarith [hA, hB', hC]

/-- `log(2L) + (log L/log 3) log(2L) ≤ ε L / 4` eventually. -/
private lemma eventually_psi1 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, Real.log (2 * L) + (Real.log L / Real.log 3) * Real.log (2 * L) ≤ ε * L / 4 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3' : Real.log 3 ≠ 0 := hlog3.ne'
  have hC : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hA : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hBq : Tendsto (fun L : ℝ => Real.log L ^ 2 / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hT : Tendsto (fun L : ℝ => Real.log 2 * (1 / L) + Real.log L / L
      + Real.log 2 / Real.log 3 * (Real.log L / L) + 1 / Real.log 3 * (Real.log L ^ 2 / L)) atTop (𝓝 0) := by
    have := ((((hC.const_mul (Real.log 2)).add hA).add (hA.const_mul (Real.log 2 / Real.log 3))).add
      (hBq.const_mul (1 / Real.log 3)))
    simpa using this
  filter_upwards [hT.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by linarith)), eventually_gt_atTop (0 : ℝ)]
    with L hΨL hL0
  have hL0' : L ≠ 0 := hL0.ne'
  have h2L : Real.log (2 * L) = Real.log 2 + Real.log L := Real.log_mul (by norm_num) hL0'
  have key : Real.log (2 * L) + (Real.log L / Real.log 3) * Real.log (2 * L)
      = L * (Real.log 2 * (1 / L) + Real.log L / L
        + Real.log 2 / Real.log 3 * (Real.log L / L) + 1 / Real.log 3 * (Real.log L ^ 2 / L)) := by
    rw [h2L]
    field_simp
    ring
  rw [key]
  have := mul_lt_mul_of_pos_left (show _ < ε / 4 from hΨL) hL0
  linarith

/-- `2 log(8L/c) ≤ ε L / 12` eventually. -/
private lemma eventually_logc {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L in atTop, 2 * Real.log (8 * L / c) ≤ ε * L / 12 := by
  have hC : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hA : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hT : Tendsto (fun L : ℝ => 2 * (Real.log 8 - Real.log c) * (1 / L) + 2 * (Real.log L / L))
      atTop (𝓝 0) := by
    have := (hC.const_mul (2 * (Real.log 8 - Real.log c))).add (hA.const_mul 2)
    simpa using this
  filter_upwards [hT.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 12 by linarith)),
    eventually_gt_atTop (0 : ℝ)] with L hΨL hL0
  have hL0' : L ≠ 0 := hL0.ne'
  have key : 2 * Real.log (8 * L / c)
      = L * (2 * (Real.log 8 - Real.log c) * (1 / L) + 2 * (Real.log L / L)) := by
    rw [Real.log_div (mul_pos (by norm_num) hL0).ne' hc.ne', Real.log_mul (by norm_num) hL0']
    field_simp
    ring
  rw [key]
  have := mul_lt_mul_of_pos_left (show _ < ε / 12 from hΨL) hL0
  linarith

/-- `log L ≤ κ √L` eventually, for every `κ > 0`. -/
private lemma eventually_log_le_sqrt {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ L in atTop, Real.log L ≤ κ * Real.sqrt L := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hκ
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  rw [Real.sqrt_eq_rpow]
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have h0 : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  simp only [Real.norm_eq_abs] at hL
  rw [abs_of_nonneg hlog0, abs_of_nonneg h0] at hL
  exact hL

/-- `K (L + 1) ≤ exp (ε L / 2)` eventually. -/
private lemma eventually_K {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ L in atTop, K * (L + 1) ≤ Real.exp (ε * L / 2) := by
  filter_upwards [eventually_ge_atTop (max 1 (16 * K / ε ^ 2))] with L hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 16 * K / ε ^ 2 ≤ L := le_trans (le_max_right _ _) hL
  have hL3 : 16 * K ≤ ε ^ 2 * L := by
    rw [div_le_iff₀ (by positivity)] at hL2
    linarith
  have hx : 0 ≤ ε * L / 2 := by
    have : 0 ≤ L := by linarith
    positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have h1 : 2 * K * L ≤ (ε * L / 2) ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hL3 (by linarith : (0 : ℝ) ≤ L)]
  have h2 : K * (L + 1) ≤ 2 * K * L := by
    nlinarith [mul_nonneg hK (sub_nonneg.2 hL1)]
  linarith [hq, h1, h2, hx]

theorem mid_params {a B τ ε : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ jhi : ℕ, adtJ0 m ≤ jhi →
      (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) →
      kappaMid (729 * (Cbox8 : ℝ)) τ (((m : ℝ) ^ 3) ^ B) (hPow a m) (adtJ0 m) jhi ≤ ((m : ℝ) ^ 3) ^ ε / 4 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) := by positivity
  have hc : (0 : ℝ) < 4 * τ := by linarith
  have hden : 0 < 96 * a * Real.log 3 + 1 := by
    have := mul_pos ha hlog3
    linarith
  set δ : ℝ := min (1 / 2) (ε / (96 * a * Real.log 3 + 1)) with hδdef
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ * (96 * a * Real.log 3 + 1) ≤ ε := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (ε / (96 * a * Real.log 3 + 1)))
      hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at h
    exact h
  have hδ3 : 8 * a * Real.log 3 * δ ≤ ε / 12 := by
    nlinarith [hδ2, hδpos, mul_pos ha hlog3]
  have hK0 : (0 : ℝ) ≤ 4 * (729 * (Cbox8 : ℝ)) := by positivity
  set D0 : ℕ := ⌈24 * B / ε⌉₊ with hD0def
  have hLt : Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hall := (eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop (4 * τ)).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop (8 * (3 : ℝ) ^ D0 + 4 * Real.log 48)).and
        ((eventually_psi1 hε).and
          ((eventually_logc hc hε).and
            ((eventually_log_le_sqrt (div_pos hε (by linarith : (0 : ℝ) < 12 * a))).and
              (eventually_K hK0 hε))))))
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hLt.eventually hall)
  refine ⟨δ, hδpos, max N1 1, fun m hm jhi hj hjδ => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hN1m : N1 ≤ m := le_trans (le_max_left _ _) hm
  obtain ⟨hL1, hcL, hlogbig, hQ, hX, hsq, hK⟩ := hN1 m hN1m
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
  set L : ℝ := Real.log ((m : ℝ) ^ 3) with hLdef
  have hL0 : 0 < L := by linarith
  have hNB : ((m : ℝ) ^ 3) ^ B = Real.exp (L * B) := by
    rw [Real.rpow_def_of_pos hm3, hLdef]
  have hPowε : ((m : ℝ) ^ 3) ^ ε = Real.exp (ε * L) := by
    rw [Real.rpow_def_of_pos hm3, hLdef, mul_comm]
  have hPowL : hPow a m = L ^ a := rfl
  rw [hNB, hPowε, hPowL]
  set j0 : ℕ := adtJ0 m with hj0def
  have hj024 : 24 ≤ j0 := by rw [hj0def]; exact le_max_left _ _
  have hlogj0 : Real.log L ≤ (j0 : ℝ) := by
    have h1 : Real.log L ≤ (⌈Real.log L⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈Real.log L⌉₊ ≤ j0 := by rw [hj0def]; exact le_max_right _ _
    exact h1.trans (by exact_mod_cast h2)
  have hj0r : (24 : ℝ) ≤ j0 := by exact_mod_cast hj024
  have hjhi0 : (j0 : ℝ) ≤ jhi := by exact_mod_cast hj
  have hδL : δ * L ≤ L / 2 := by nlinarith
  have hWpos : (0 : ℝ) < (jhi : ℝ) - j0 + 1 := by linarith
  have hWL : (jhi : ℝ) - j0 + 1 ≤ L := by linarith
  have hl48 : 0 ≤ Real.log 48 := Real.log_nonneg (by norm_num)
  have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ D0 := by positivity
  have hlog4 : 4 * Real.log 48 ≤ Real.log L := by linarith
  have hterm : ∀ j ∈ Icc j0 jhi, spineMass j (dSp j) 1 (729 * (Cbox8 : ℝ))
      (tauJ (4 * τ) ((jhi : ℝ) - j0 + 1) (Real.exp (L * B)) (L ^ a) j (dSp j)) ≤
      729 * (Cbox8 : ℝ) * Real.exp (ε * L / 2) := by
    intro j hj
    rw [mem_Icc] at hj
    have hj24 : 24 ≤ j := le_trans hj024 hj.1
    have hjr : (j : ℝ) ≤ jhi := by exact_mod_cast hj.2
    have hj0r' : (j0 : ℝ) ≤ j := by exact_mod_cast hj.1
    have hjδ' : (j : ℝ) ≤ δ * L := le_trans hjr hjδ
    have hjL : (j : ℝ) ≤ L := by linarith
    have hlogj : Real.log L ≤ (j : ℝ) := le_trans hlogj0 hj0r'
    obtain ⟨hd2n, hd3n⟩ := dSp_window hj24
    have hd1 : 1 ≤ dSp j := (dSp_spec hj24).1
    have hd2 : (8 : ℝ) * 3 ^ dSp j ≤ j := by exact_mod_cast hd2n
    have hd3 : (j : ℝ) < 24 * 3 ^ dSp j := by exact_mod_cast hd3n
    -- the chain depth is at least D0 (so that 24 B ≤ ε d)
    have hDj : D0 ≤ dSp j := by
      have h8 : (8 : ℝ) * 3 ^ D0 ≤ j := by linarith
      have h8n : 8 * 3 ^ D0 ≤ j := by exact_mod_cast h8
      have h3n : 3 ^ D0 ≤ j / 8 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        rw [mul_comm]
        exact h8n
      exact Nat.le_log_of_pow_le (by norm_num) h3n
    have hdB : 24 * B ≤ ε * (dSp j : ℝ) := by
      have h1 : 24 * B / ε ≤ (D0 : ℝ) := Nat.le_ceil _
      have h2 : (D0 : ℝ) ≤ dSp j := by exact_mod_cast hDj
      have h3 : 24 * B / ε ≤ (dSp j : ℝ) := h1.trans h2
      rw [div_le_iff₀ hε] at h3
      linarith
    have hX0 : 0 ≤ Real.log (8 * L / (4 * τ)) :=
      Real.log_nonneg ((one_le_div hc).2 (by linarith))
    have hU := U_budget ha hε hL0 hX0 hX hjδ' hδ3 hd1 hdB hd3 hlog4 hsq
    have hkey := mid_term_le ha hB hc (by linarith) hL0 hL1 hjL hd1 hd2 hWpos hWL hQ hU
    have key : spineMass j (dSp j) 1 (729 * (Cbox8 : ℝ))
        (tauJ (4 * τ) ((jhi : ℝ) - j0 + 1) (Real.exp (L * B)) (L ^ a) j (dSp j))
        = 729 * (Cbox8 : ℝ) * (((j : ℝ) + 1) ^ dSp j * (dSp j : ℝ)
          / tauJ (4 * τ) ((jhi : ℝ) - j0 + 1) (Real.exp (L * B)) (L ^ a) j (dSp j)) := by
      unfold spineMass
      push_cast
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hkey hC0
  unfold kappaMid
  have hS := Finset.sum_le_card_nsmul (Icc j0 jhi) _ (729 * (Cbox8 : ℝ) * Real.exp (ε * L / 2)) hterm
  rw [nsmul_eq_mul] at hS
  have hcard : ((Icc j0 jhi).card : ℝ) ≤ L + 1 := by
    rw [Nat.card_Icc]
    have h1 : ((jhi + 1 - j0 : ℕ) : ℝ) ≤ (jhi : ℝ) + 1 := by
      have : jhi + 1 - j0 ≤ jhi + 1 := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  have hfinal : ((Icc j0 jhi).card : ℝ) * (729 * (Cbox8 : ℝ) * Real.exp (ε * L / 2))
      ≤ Real.exp (ε * L) / 4 := by
    have h1 : ((Icc j0 jhi).card : ℝ) * (729 * (Cbox8 : ℝ) * Real.exp (ε * L / 2))
        ≤ (L + 1) * (729 * (Cbox8 : ℝ) * Real.exp (ε * L / 2)) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hC0 (Real.exp_pos _).le)
    have h2 : (4 * (729 * (Cbox8 : ℝ))) * (L + 1) * Real.exp (ε * L / 2)
        ≤ Real.exp (ε * L / 2) * Real.exp (ε * L / 2) :=
      mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    have h3 : Real.exp (ε * L / 2) * Real.exp (ε * L / 2) = Real.exp (ε * L) := by
      rw [← Real.exp_add]
      ring_nf
    nlinarith [h1, h2, h3]
  linarith [hS, hfinal]

end GwExponent.Algebra
