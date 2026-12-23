-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineParams
import GwExponent.Algebra.SpineJLow
import GwExponent.Algebra.NuTauMono

/-!
# Asymptotic parameters with a factorial-size norm constant (package `StabParams`)

Source: STABLE.md Cor 3.2, asymptotic form ("N'' ≤ n^{2+B} j^{j/2} = exp(O(L) + O((L/ψ) ln L)) = exp(o(L log L)), which MLS Cor 4.4
tolerates"). Same statement as `spine_params` (SpineParams) with the norm constant `n^B` replaced by `n^B · j_hi^{j_hi}`.

Proof plan. Copy the proof of `spine_params` with `δ := min (1/2) (ε / (64 (a + 1) log 3))`.
The only new factor is `N' = n^B · j_hi^{j_hi} = exp(L B + E)` with `E := j_hi log j_hi ≥ 0`. The window lemma
(`stab_window_term_le`) is the one of `SpineParams` with `exp(L B)` replaced by `exp(L B + E)`; the extra term enters
`2U/d` as `16 log 3 · E / log L`, and `E / log L ≤ δ L` (since `j_hi ≤ δ L ≤ L`), so it adds at most `16 log 3 · δ L`
to the exponent. Together with the `j`-term `16 a log 3 · δ L` this is `16 (a + 1) log 3 · δ L ≤ ε L / 4`.
The private helpers are copied from `SpineParams` (renamed `stab_…`) because they are private there.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

open Filter Topology

/-- Crude bound for the reciprocal level: `1 / τ_j ≤ 2 exp(2U/d)` when `8 W N h^j / c ≤ exp U`,
`U ≥ 0` and `d ≥ 1`. (Uses `√(j!) ≥ 1`; `τ_j = min 1 (X^{2/d})` with `X⁻¹ ≤ 8WNh^j/c`.) -/
private lemma stab_inv_tauJ_le {c W N h U : ℝ} (hc : 0 < c) (hW : 0 < W) (hN : 0 < N) (hh : 0 < h)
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
private lemma stab_dSp_window {j : ℕ} (hj : 24 ≤ j) : 8 * 3 ^ dSp j ≤ j ∧ j < 24 * 3 ^ dSp j := by
  refine ⟨(dSp_spec hj).2, ?_⟩
  have h := Nat.lt_pow_succ_log_self (b := 3) (by norm_num) (j / 8)
  unfold dSp
  simp only [Nat.succ_eq_add_one, pow_succ] at h ⊢
  generalize 3 ^ Nat.log 3 (j / 8) = P at h ⊢
  omega

/-- One term of the window sum is at most `exp (ε L / 2)`; the norm constant is `exp (L B + E)`
with `E ≥ 0` the extra exponent of `j_hi^{j_hi}`. -/
private lemma stab_window_term_le {a B c ε L W E : ℝ} {j d : ℕ}
    (ha : 0 < a) (hB : 0 ≤ B) (hc : 0 < c) (hE : 0 ≤ E) (hL0 : 0 < L) (hL1 : 1 ≤ L)
    (hlogL : 200 ≤ Real.log L) (hLc : c ≤ 8 * L) (hjL : (j : ℝ) ≤ L) (hjsq : Real.sqrt L / 2 ≤ j)
    (hd1 : 1 ≤ d) (hd2 : (8 : ℝ) * 3 ^ d ≤ j) (hd3 : (j : ℝ) < 24 * 3 ^ d)
    (hW0 : 0 < W) (hWL : W ≤ L)
    (hQ : Real.log (2 * L) + (Real.log L / Real.log 3) * Real.log (2 * L)
      + 16 * Real.log 3 * (Real.log (8 * L / c) + L * B) / Real.log L ≤ ε * L / 4)
    (hjε : 16 * a * Real.log 3 * (j : ℝ) + 16 * Real.log 3 * E / Real.log L ≤ ε * L / 4) :
    ((j : ℝ) + 1) ^ d * (d : ℝ) / tauJ c W (Real.exp (L * B + E)) (L ^ a) j d
      ≤ Real.exp (ε * L / 2) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogpos : 0 < Real.log L := by linarith
  have hlogne : Real.log L ≠ 0 := hlogpos.ne'
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h3d : (3 : ℝ) ^ d ≤ L := by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) d]
  have hdL : (d : ℝ) ≤ L := by
    have : (d : ℝ) ≤ 3 ^ d := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    linarith
  have hdlog : (d : ℝ) * Real.log 3 ≤ Real.log L := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h3d
  have hdlog2 : Real.log L / 8 ≤ (d : ℝ) * Real.log 3 := by
    have hpos : 0 < Real.sqrt L / 48 := by
      have := Real.sqrt_pos.2 hL0
      linarith
    have hlt : Real.sqrt L / 48 < (3 : ℝ) ^ d := by linarith
    have := Real.log_lt_log hpos hlt
    rw [Real.log_pow, Real.log_div (Real.sqrt_pos.2 hL0).ne' (by norm_num), Real.log_sqrt hL0.le] at this
    have h48 : Real.log 48 ≤ 47 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 48)]
    linarith
  set U : ℝ := Real.log (8 * L / c) + (L * B + E) + j * (Real.log L * a) with hUdef
  have hU0 : 0 ≤ U := by
    have h8 : 0 ≤ Real.log (8 * L / c) := Real.log_nonneg ((one_le_div hc).2 (by linarith))
    have h1 : 0 ≤ L * B := mul_nonneg hL0.le hB
    have h2 : 0 ≤ (j : ℝ) * (Real.log L * a) := mul_nonneg hj0 (mul_nonneg hlogpos.le ha.le)
    linarith
  have hinv : 2 * U / d ≤ 16 * Real.log 3 * U / Real.log L := by
    rw [div_le_div_iff₀ hdpos hlogpos]
    have h8 : Real.log L ≤ 8 * ((d : ℝ) * Real.log 3) := by linarith
    nlinarith [mul_nonneg hU0 (sub_nonneg.2 h8)]
  have hsplit : 16 * Real.log 3 * U / Real.log L
      = 16 * Real.log 3 * (Real.log (8 * L / c) + L * B) / Real.log L
        + (16 * a * Real.log 3 * (j : ℝ) + 16 * Real.log 3 * E / Real.log L) := by
    have hc' : Real.log L * (Real.log L)⁻¹ = 1 := mul_inv_cancel₀ hlogne
    rw [hUdef]
    linear_combination (16 * a * Real.log 3 * (j : ℝ)) * hc'
  have hLa : L ^ a = Real.exp (Real.log L * a) := Real.rpow_def_of_pos hL0 a
  have hHpos : 0 < L ^ a := Real.rpow_pos_of_pos hL0 a
  have hexpU : Real.exp U = (8 * L / c) * Real.exp (L * B + E) * (L ^ a) ^ j := by
    rw [hUdef, Real.exp_add (Real.log (8 * L / c) + (L * B + E)), Real.exp_add (Real.log (8 * L / c)),
      Real.exp_log (by positivity), hLa, ← Real.exp_natCast_mul]
  have hY : 8 * W * Real.exp (L * B + E) * (L ^ a) ^ j / c ≤ Real.exp U := by
    rw [hexpU]
    have hHj : 0 ≤ (L ^ a) ^ j := (pow_pos hHpos j).le
    have hWN : 8 * W * Real.exp (L * B + E) * (L ^ a) ^ j
        ≤ 8 * L * Real.exp (L * B + E) * (L ^ a) ^ j := by
      apply mul_le_mul_of_nonneg_right _ hHj
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith
    calc 8 * W * Real.exp (L * B + E) * (L ^ a) ^ j / c
        ≤ 8 * L * Real.exp (L * B + E) * (L ^ a) ^ j / c := div_le_div_of_nonneg_right hWN hc.le
      _ = 8 * L / c * Real.exp (L * B + E) * (L ^ a) ^ j := by ring
  have hτ := stab_inv_tauJ_le hc hW0 (Real.exp_pos _) hHpos j d hd1 hU0 hY
  have hL2 : (0 : ℝ) < 2 * L := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hPbound : ((j : ℝ) + 1) ^ d ≤ Real.exp ((Real.log L / Real.log 3) * Real.log (2 * L)) := by
    rw [show ((j : ℝ) + 1) ^ d = Real.exp ((d : ℝ) * Real.log ((j : ℝ) + 1)) by
      rw [Real.exp_natCast_mul, Real.exp_log hj1]]
    apply Real.exp_le_exp.2
    have hl1 : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hl2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * L) := Real.log_le_log hj1 (by linarith)
    have hd' : (d : ℝ) ≤ Real.log L / Real.log 3 := (le_div_iff₀ hlog3).2 (by linarith)
    exact mul_le_mul hd' hl2 hl1 (div_nonneg hlogpos.le hlog3.le)
  have hfin : Real.log (2 * L) + (Real.log L / Real.log 3) * Real.log (2 * L) + 2 * U / d
      ≤ ε * L / 2 := by
    rw [hsplit] at hinv
    linarith [hQ, hjε, hinv]
  have h1 : ((j : ℝ) + 1) ^ d * (d : ℝ)
      ≤ Real.exp ((Real.log L / Real.log 3) * Real.log (2 * L)) * L :=
    mul_le_mul hPbound hdL (Nat.cast_nonneg d) (Real.exp_pos _).le
  have hτpos : 0 < tauJ c W (Real.exp (L * B + E)) (L ^ a) j d :=
    tauJ_pos hc hW0 (Real.exp_pos _) hHpos j d
  have h2 : 0 ≤ 1 / tauJ c W (Real.exp (L * B + E)) (L ^ a) j d := (one_div_pos.2 hτpos).le
  have hexp2L : Real.exp (Real.log (2 * L)) = 2 * L := Real.exp_log hL2
  calc ((j : ℝ) + 1) ^ d * (d : ℝ) / tauJ c W (Real.exp (L * B + E)) (L ^ a) j d
      = ((j : ℝ) + 1) ^ d * (d : ℝ) * (1 / tauJ c W (Real.exp (L * B + E)) (L ^ a) j d) := by ring
    _ ≤ (Real.exp ((Real.log L / Real.log 3) * Real.log (2 * L)) * L) * (2 * Real.exp (2 * U / d)) :=
        mul_le_mul h1 hτ h2 (by positivity)
    _ = Real.exp (Real.log (2 * L) + (Real.log L / Real.log 3) * Real.log (2 * L) + 2 * U / d) := by
        rw [Real.exp_add, Real.exp_add, hexp2L]
        ring
    _ ≤ Real.exp (ε * L / 2) := Real.exp_le_exp.2 hfin

/-- The auxiliary function `Q(L)/L` written through `1/L`, `(log L)⁻¹`, `log(8/c)`. -/
private noncomputable def stab_psiQ (B c L : ℝ) : ℝ :=
  Real.log 2 * (1 / L) + Real.log L / L + Real.log 2 / Real.log 3 * (Real.log L / L)
    + 1 / Real.log 3 * (Real.log L ^ 2 / L)
    + 16 * Real.log 3 * (Real.log (8 / c) * ((1 / L) * (Real.log L)⁻¹) + 1 / L + B * (Real.log L)⁻¹)

/-- `stab_psiQ B c L → 0` as `L → ∞`. -/
private lemma stab_tendsto_psiQ (B c : ℝ) : Tendsto (fun L : ℝ => stab_psiQ B c L) atTop (𝓝 0) := by
  have hA : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hBq : Tendsto (fun L : ℝ => Real.log L ^ 2 / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hC : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hD : Tendsto (fun L : ℝ => (Real.log L)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hCD := hC.mul hD
  have := ((((hC.const_mul (Real.log 2)).add hA).add (hA.const_mul (Real.log 2 / Real.log 3))).add
    (hBq.const_mul (1 / Real.log 3))).add
    ((((hCD.const_mul (Real.log (8 / c))).add hC).add (hD.const_mul B)).const_mul (16 * Real.log 3))
  simpa [stab_psiQ] using this

/-- `Q(L) = log(2L) + (log L/log 3) log(2L) + 16 log 3 (log(8L/c) + LB)/log L` is `≤ ε L / 4` eventually. -/
private lemma stab_eventually_Q {B c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L in atTop, Real.log (2 * L) + (Real.log L / Real.log 3) * Real.log (2 * L)
      + 16 * Real.log 3 * (Real.log (8 * L / c) + L * B) / Real.log L ≤ ε * L / 4 := by
  have hΨ := (stab_tendsto_psiQ B c).eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  filter_upwards [hΨ, eventually_gt_atTop 1] with L hΨL hL1
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2L : Real.log (2 * L) = Real.log 2 + Real.log L := Real.log_mul (by norm_num) hL0.ne'
  have h8L : Real.log (8 * L / c) = Real.log (8 / c) + Real.log L := by
    rw [Real.log_div (by positivity) hc.ne', Real.log_div (by norm_num) hc.ne',
      Real.log_mul (by norm_num) hL0.ne']
    ring
  have key : Real.log (2 * L) + (Real.log L / Real.log 3) * Real.log (2 * L)
      + 16 * Real.log 3 * (Real.log (8 * L / c) + L * B) / Real.log L = L * stab_psiQ B c L := by
    rw [h2L, h8L]
    unfold stab_psiQ
    field_simp
    ring
  have hΨL' : stab_psiQ B c L < ε / 4 := hΨL
  rw [key]
  have := mul_lt_mul_of_pos_left hΨL' hL0
  linarith

/-- `K (L + 1) ≤ exp (ε L / 2)` eventually. -/
private lemma stab_eventually_K {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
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

theorem stab_params {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ jhi : ℕ, Jcrit m (hPow a m) - 1 ≤ jhi →
      (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) →
      1 ≤ m ∧ 0 < hPow a m ∧ 24 ≤ Jcrit m (hPow a m) - 1 ∧
      4 * 729 * (Cbox8 : ℝ) *
          ∑ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ((j : ℝ) + 1) ^ dSp j * dSp j /
            tauJ c ((jhi : ℝ) - ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) + 1)
              (((m : ℝ) ^ 3) ^ B * (jhi : ℝ) ^ jhi) (hPow a m) j (dSp j)
        ≤ ((m : ℝ) ^ 3) ^ ε := by
  have ha0 : 0 < a := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK0 : (0 : ℝ) ≤ 4 * 729 * (Cbox8 : ℝ) := by positivity
  have hden : 0 < 64 * (a + 1) * Real.log 3 := mul_pos (mul_pos (by norm_num) (by linarith)) hlog3
  set δ : ℝ := min (1 / 2) (ε / (64 * (a + 1) * Real.log 3)) with hδdef
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ * (64 * (a + 1) * Real.log 3) ≤ ε := by
    have h := mul_le_mul_of_nonneg_right
      (min_le_right (1 / 2 : ℝ) (ε / (64 * (a + 1) * Real.log 3))) hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at h
    exact h
  have hLt : Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hall := (eventually_ge_atTop (625 : ℝ)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop 200).and
      ((eventually_ge_atTop c).and
        ((stab_eventually_Q (B := B) hc hε).and (stab_eventually_K hK0 hε))))
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hLt.eventually hall)
  obtain ⟨N2, hN2⟩ := Jcrit_ge_sqrt ha
  refine ⟨δ, hδpos, max (max N1 N2) 1, fun m hm jhi hjc hjδ => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ 1) hm
  have hmN1 : N1 ≤ m := le_trans (le_trans (le_max_left N1 N2) (le_max_left _ 1)) hm
  have hmN2 : N2 ≤ m := le_trans (le_trans (le_max_right N1 N2) (le_max_left _ 1)) hm
  obtain ⟨h625, hlogL, hcL, hQ, hK⟩ := hN1 m hmN1
  have hJ := hN2 m hmN2
  set L : ℝ := Real.log ((m : ℝ) ^ 3) with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hsq : (25 : ℝ) ≤ Real.sqrt L :=
    (Real.le_sqrt (by norm_num) hL0.le).2 (by nlinarith)
  have hJ25 : (25 : ℝ) ≤ (Jcrit m (hPow a m) : ℝ) := le_trans hsq hJ
  have hJ25' : 25 ≤ Jcrit m (hPow a m) := by exact_mod_cast hJ25
  have hPowpos : 0 < hPow a m := Real.rpow_pos_of_pos hL0 a
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hNB : ((m : ℝ) ^ 3) ^ B = Real.exp (L * B) := by
    rw [Real.rpow_def_of_pos hm3, hLdef]
  have hPowε : ((m : ℝ) ^ 3) ^ ε = Real.exp (ε * L) := by
    rw [Real.rpow_def_of_pos hm3, hLdef, mul_comm]
  refine ⟨hm1, hPowpos, by omega, ?_⟩
  set J : ℕ := Jcrit m (hPow a m) with hJdef
  have hJ1 : 1 ≤ J := by omega
  have hcastJ : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub hJ1]
    norm_num
  set W : ℝ := (jhi : ℝ) - ((J - 1 : ℕ) : ℝ) + 1 with hWdef
  have hWpos : 0 < W := by
    have : (J : ℝ) - 1 ≤ jhi := by
      rw [← hcastJ]
      exact_mod_cast hjc
    rw [hWdef, hcastJ]
    linarith
  have hδL : δ * L ≤ L / 2 := by
    have := mul_le_mul_of_nonneg_right hδ1 hL0.le
    linarith
  have hWL : W ≤ L := by
    have hJ1r : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have hjr : (jhi : ℝ) ≤ δ * L := hjδ
    rw [hWdef, hcastJ]
    linarith
  -- the norm constant `n^B · jhi^jhi` is `exp (L B + E)` with `E = jhi log jhi`
  have hjhi24 : 24 ≤ jhi := by omega
  have hjhipos : (0 : ℝ) < jhi := by exact_mod_cast (by omega : 0 < jhi)
  have hjhi1 : (1 : ℝ) ≤ jhi := by exact_mod_cast (by omega : 1 ≤ jhi)
  set E : ℝ := (jhi : ℝ) * Real.log (jhi : ℝ) with hEdef
  have hE0 : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hjhi1)
  have hpowE : Real.exp E = (jhi : ℝ) ^ jhi := by
    rw [hEdef, ← Real.log_pow, Real.exp_log (pow_pos hjhipos _)]
  have hNE : ((m : ℝ) ^ 3) ^ B * (jhi : ℝ) ^ jhi = Real.exp (L * B + E) := by
    rw [← hpowE, Real.exp_add, hNB]
  rw [hNE, hPowε]
  -- bounds on `E / log L` and on the `j`-term
  have hjhiL : (jhi : ℝ) ≤ L := by linarith
  have hlogjhi : Real.log (jhi : ℝ) ≤ Real.log L := Real.log_le_log hjhipos hjhiL
  have hlogpos : 0 < Real.log L := by linarith
  have hE_le : E ≤ δ * L * Real.log L := by
    rw [hEdef]
    exact mul_le_mul hjδ hlogjhi (Real.log_nonneg hjhi1) (mul_nonneg hδpos.le hL0.le)
  have hEL : E / Real.log L ≤ δ * L := by
    rw [div_le_iff₀ hlogpos]
    exact hE_le
  have hk : 16 * (a + 1) * Real.log 3 * δ ≤ ε / 4 := by nlinarith [hδ2]
  have h16log3 : (0 : ℝ) ≤ 16 * Real.log 3 := by linarith
  have h16a : (0 : ℝ) ≤ 16 * a * Real.log 3 := by
    have := mul_pos ha0 hlog3
    linarith
  have hEpart : 16 * Real.log 3 * E / Real.log L ≤ 16 * Real.log 3 * (δ * L) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hEL h16log3
  have hterm : ∀ j ∈ Icc (J - 1) jhi,
      ((j : ℝ) + 1) ^ dSp j * (dSp j : ℝ) / tauJ c W (Real.exp (L * B + E)) (L ^ a) j (dSp j)
        ≤ Real.exp (ε * L / 2) := by
    intro j hj
    rw [mem_Icc] at hj
    have hjJ : J - 1 ≤ j := hj.1
    have hjr : (j : ℝ) ≤ jhi := by exact_mod_cast hj.2
    have hj24 : 24 ≤ j := by omega
    obtain ⟨hd2n, hd3n⟩ := stab_dSp_window hj24
    have hd1 : 1 ≤ dSp j := (dSp_spec hj24).1
    have hd2 : (8 : ℝ) * 3 ^ dSp j ≤ j := by exact_mod_cast hd2n
    have hd3 : (j : ℝ) < 24 * 3 ^ dSp j := by exact_mod_cast hd3n
    have hjJr : (J : ℝ) - 1 ≤ j := by
      rw [← hcastJ]
      exact_mod_cast hjJ
    have hJr : Real.sqrt L ≤ (J : ℝ) := hJ
    have hjsq : Real.sqrt L / 2 ≤ j := by linarith
    have hjδ' : (j : ℝ) ≤ δ * L := le_trans hjr hjδ
    have hjL : (j : ℝ) ≤ L := by linarith
    have hjε : 16 * a * Real.log 3 * (j : ℝ) + 16 * Real.log 3 * E / Real.log L ≤ ε * L / 4 := by
      calc 16 * a * Real.log 3 * (j : ℝ) + 16 * Real.log 3 * E / Real.log L
          ≤ 16 * a * Real.log 3 * (δ * L) + 16 * Real.log 3 * (δ * L) :=
            add_le_add (mul_le_mul_of_nonneg_left hjδ' h16a) hEpart
        _ = (16 * (a + 1) * Real.log 3 * δ) * L := by ring
        _ ≤ (ε / 4) * L := mul_le_mul_of_nonneg_right hk hL0.le
        _ = ε * L / 4 := by ring
    exact stab_window_term_le ha0 hB hc hE0 hL0 hL1 hlogL (by linarith) hjL hjsq hd1 hd2 hd3
      hWpos hWL hQ hjε
  have hcard : ((Icc (J - 1) jhi).card : ℝ) ≤ L + 1 := by
    rw [Nat.card_Icc]
    have h1 : ((jhi + 1 - (J - 1) : ℕ) : ℝ) ≤ (jhi : ℝ) + 1 := by
      have : jhi + 1 - (J - 1) ≤ jhi + 1 := Nat.sub_le _ _
      exact_mod_cast this
    have hjr : (jhi : ℝ) ≤ δ * L := hjδ
    linarith
  have hS := Finset.sum_le_card_nsmul (Icc (J - 1) jhi) _ (Real.exp (ε * L / 2)) hterm
  rw [nsmul_eq_mul] at hS
  calc _ ≤ (4 * 729 * (Cbox8 : ℝ)) * ((L + 1) * Real.exp (ε * L / 2)) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        exact le_trans hS (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
    _ = (4 * 729 * (Cbox8 : ℝ) * (L + 1)) * Real.exp (ε * L / 2) := by ring
    _ ≤ Real.exp (ε * L / 2) * Real.exp (ε * L / 2) :=
        mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ = Real.exp (ε * L) := by rw [← Real.exp_add]; ring_nf

end GwExponent.Algebra
