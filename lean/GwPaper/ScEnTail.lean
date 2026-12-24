-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScVander
import GwPaper.ScChiTail

/-!
# Sc package `ScEnTail`: summability and geometric tail of the energy series

Major terms `m_k = scCE k μ^{k+2} x^{k+3}/(k+3)!` (`μ, x ≥ 0`); `m_{k+1} = m_k · scEnRatio k μ x`
(`sc_cE_succ`), and `scEnRatio k μ x = 2(2k+5) μ x/((k+1)(k+4)(k+5))` is antitone in `k`. Hence if
`scEnRatio K μ x ≤ 1/2` then `m_{K+j} ≤ m_K 2^{-j}` and `Σ_{k ≥ K} m_k ≤ 2 m_K`. With
`0 ≤ 1 - chiSf (k+2) t ≤ x^{k+3}/(k+3)!` (`x = t/2`, ScChiTail) and monotonicity in `λ`
(`e^{-λ} ≤ e^{-λlo}`, `(λ/2)^{k+2} ≤ (λhi/2)^{k+2}`) this bounds `scCapE0 λ t` for `λ ∈ [λlo, λhi]`.

Source: the S2 certificate verifier step 4 (`term/(1-r)` tail with `r < 1/2`).

## Proof plan
* `sc_enRatio_anti`: unfold, `div_le_div` with polynomial comparisons (`nlinarith`/`positivity`), or show
  `scEnRatio k μ x = μ x · 2(2k+5)/((k+1)(k+4)(k+5))` and compare `(2k+7)(k+1)(k+4)(k+5) ≤ (2k+5)(k+2)(k+5)(k+6)`.
* `sc_enMajor_succ`: `sc_cE_succ`, `pow_succ`, `Nat.factorial_succ`, `field_simp`, `ring`.
* `sc_summable_enMajor`: `summable_of_ratio_test_tendsto_lt_one` (ratio `= scEnRatio k μ x → 0`), or
  directly: by `sc_enRatio_anti` and `scEnRatio k μ x → 0` pick `K` with ratio `≤ 1/2`, then compare with
  a geometric series (`summable_geometric_two`) after the shift (`summable_nat_add_iff`). Handle
  `μ x = 0` separately (terms eventually `0`) or note the ratio argument needs `m_k > 0`; the comparison
  route `m_{K+j} ≤ m_K (1/2)^j` (induction on `j`) avoids division.
* `sc_enTail_le`: the comparison above, `tsum_le_tsum` with `tsum_geometric_two`.
* `sc_summable_capE0`: `Summable.of_nonneg_of_le` with `sc_one_sub_chiSf_nonneg`, `sc_one_sub_chiSf_le`
  (index `k+2`, so `(k+2)+1 = k+3`), `sc_cE_pos`.
* `sc_capE0_le`: unfold `scCapE0`; `exp(-λ) ≤ exp(-λlo)`; split the tsum at `K`
  (`sum_add_tsum_nat_add`), termwise `(λ/2)^{k+2} ≤ (λhi/2)^{k+2}` (`pow_le_pow_left`) on the head;
  on the tail bound `1 - chiSf` by the major term at `μ = λhi/2` and use `sc_enTail_le`; all factors
  nonneg (`mul_le_mul`).
-/

open Real Finset GwQ1

namespace GwPaper.Sg

private theorem scen_ratio_eq (k : ℕ) (mu x : ℝ) :
    scEnRatio k mu x = mu * x * (((2 * (k:ℝ) + 6) * (2 * k + 5)) / ((k + 3) * (k + 1) * (k + 5) * (k + 4))) := by
  unfold scEnRatio
  have h1 : (0:ℝ) < k + 3 := by positivity
  have h2 : (0:ℝ) < k + 1 := by positivity
  have h3 : (0:ℝ) < k + 5 := by positivity
  have h4 : (0:ℝ) < k + 4 := by positivity
  field_simp

private theorem scen_g_succ (k : ℕ) :
    (((2 * ((k+1:ℕ):ℝ) + 6) * (2 * ((k+1:ℕ):ℝ) + 5)) /
      ((((k+1:ℕ):ℝ) + 3) * (((k+1:ℕ):ℝ) + 1) * (((k+1:ℕ):ℝ) + 5) * (((k+1:ℕ):ℝ) + 4))) ≤
    (((2 * (k:ℝ) + 6) * (2 * k + 5)) / ((k + 3) * (k + 1) * (k + 5) * (k + 4))) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk, mul_nonneg (mul_nonneg hk hk) (mul_nonneg hk hk),
    mul_nonneg (mul_nonneg (mul_nonneg hk hk) hk) (mul_nonneg hk hk)]

theorem sc_enRatio_anti {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) {k k' : ℕ} (hk : k ≤ k') :
    scEnRatio k' mu x ≤ scEnRatio k mu x := by
  have hmx : 0 ≤ mu * x := mul_nonneg hmu hx
  induction k', hk using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    rw [scen_ratio_eq, scen_ratio_eq]
    exact mul_le_mul_of_nonneg_left (scen_g_succ n) hmx

theorem sc_enMajor_succ (mu x : ℝ) (k : ℕ) :
    scCE (k + 1) * mu ^ (k + 1 + 2) * (x ^ (k + 1 + 3) / ((k + 1 + 3).factorial : ℝ)) =
      scCE k * mu ^ (k + 2) * (x ^ (k + 3) / ((k + 3).factorial : ℝ)) * scEnRatio k mu x := by
  rw [sc_cE_succ]
  have e : k + 1 + 3 = (k + 3) + 1 := by ring
  rw [e, Nat.factorial_succ (k + 3)]
  unfold scEnRatio
  have hf : ((k + 3).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  have h1 : (0:ℝ) < k + 3 := by positivity
  have h2 : (0:ℝ) < k + 1 := by positivity
  have h3 : (0:ℝ) < k + 5 := by positivity
  have h4 : (0:ℝ) < k + 4 := by positivity
  field_simp
  ring

private theorem scen_nonneg {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ scCE k * mu ^ (k + 2) * (x ^ (k + 3) / ((k + 3).factorial : ℝ)) := by
  have := sc_cE_pos k
  positivity

private theorem scen_ratio_nonneg {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ scEnRatio k mu x := by
  unfold scEnRatio; positivity

private theorem scen_decay {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) (K : ℕ)
    (hr : scEnRatio K mu x ≤ 1 / 2) (j : ℕ) :
    scCE (j + K) * mu ^ (j + K + 2) * (x ^ (j + K + 3) / ((j + K + 3).factorial : ℝ)) ≤
      (scCE K * mu ^ (K + 2) * (x ^ (K + 3) / ((K + 3).factorial : ℝ))) * (1 / 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : j + 1 + K = (j + K) + 1 := by ring
    rw [e, sc_enMajor_succ, pow_succ]
    have hr' : scEnRatio (j + K) mu x ≤ 1 / 2 :=
      le_trans (sc_enRatio_anti hmu hx (Nat.le_add_left K j)) hr
    have hm := scen_nonneg hmu hx (j + K)
    calc _ ≤ (scCE K * mu ^ (K + 2) * (x ^ (K + 3) / ((K + 3).factorial : ℝ)) * (1 / 2) ^ j) * (1 / 2) :=
          mul_le_mul ih hr' (scen_ratio_nonneg hmu hx _) (by
            have := scen_nonneg hmu hx K; positivity)
      _ = _ := by ring

private theorem scen_exists_K {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) :
    ∃ K : ℕ, scEnRatio K mu x ≤ 1 / 2 := by
  refine ⟨⌈8 * (mu * x)⌉₊, ?_⟩
  set K := ⌈8 * (mu * x)⌉₊ with hK
  have hc : 8 * (mu * x) ≤ (K:ℝ) := Nat.le_ceil _
  have hk0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hmx : 0 ≤ mu * x := mul_nonneg hmu hx
  unfold scEnRatio
  have h1 : (0:ℝ) < K + 3 := by positivity
  have h2 : (0:ℝ) < K + 1 := by positivity
  have h3 : (0:ℝ) < K + 5 := by positivity
  have h4 : (0:ℝ) < K + 4 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg hk0 hk0, mul_nonneg (mul_nonneg hk0 hk0) hk0, mul_nonneg hmx hk0,
    mul_nonneg (mul_nonneg hmx hk0) hk0, mul_nonneg (mul_nonneg hmx hk0) (mul_nonneg hk0 hk0)]

private theorem scen_shift_summable {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) (K : ℕ)
    (hr : scEnRatio K mu x ≤ 1 / 2) :
    Summable (fun j : ℕ => scCE (j + K) * mu ^ (j + K + 2) * (x ^ (j + K + 3) / ((j + K + 3).factorial : ℝ))) := by
  have hg : Summable (fun j : ℕ => (scCE K * mu ^ (K + 2) * (x ^ (K + 3) / ((K + 3).factorial : ℝ))) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_two).mul_left _
  exact Summable.of_nonneg_of_le (fun j => scen_nonneg hmu hx (j + K)) (scen_decay hmu hx K hr) hg

theorem sc_summable_enMajor {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => scCE k * mu ^ (k + 2) * (x ^ (k + 3) / ((k + 3).factorial : ℝ))) := by
  obtain ⟨K, hK⟩ := scen_exists_K hmu hx
  exact (summable_nat_add_iff K).mp (scen_shift_summable hmu hx K hK)

theorem sc_enTail_le {mu x : ℝ} (hmu : 0 ≤ mu) (hx : 0 ≤ x) (K : ℕ) (hr : scEnRatio K mu x ≤ 1 / 2) :
    ∑' j : ℕ, scCE (j + K) * mu ^ (j + K + 2) * (x ^ (j + K + 3) / ((j + K + 3).factorial : ℝ)) ≤
      2 * (scCE K * mu ^ (K + 2) * (x ^ (K + 3) / ((K + 3).factorial : ℝ))) := by
  have hg : Summable (fun j : ℕ => (scCE K * mu ^ (K + 2) * (x ^ (K + 3) / ((K + 3).factorial : ℝ))) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_two).mul_left _
  calc _ ≤ ∑' j : ℕ, (scCE K * mu ^ (K + 2) * (x ^ (K + 3) / ((K + 3).factorial : ℝ))) * (1 / 2 : ℝ) ^ j :=
        (scen_shift_summable hmu hx K hr).tsum_le_tsum (scen_decay hmu hx K hr) hg
    _ = _ := by rw [tsum_mul_left, tsum_geometric_two]; ring

theorem sc_summable_capE0 {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    Summable (fun k : ℕ => scCE k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 2) t)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (sc_summable_enMajor (mu := lam / 2) (x := t / 2) (by positivity) (by positivity))
  · have := sc_cE_pos k
    have := sc_one_sub_chiSf_nonneg (k + 2) ht
    positivity
  · have h := sc_one_sub_chiSf_le (k + 2) ht
    have hc := sc_cE_pos k
    have hl : 0 ≤ (lam / 2) ^ (k + 2) := by positivity
    exact mul_le_mul_of_nonneg_left h (by positivity)

theorem sc_capE0_le {lam lamLo lamHi t : ℝ} (hlo : 0 ≤ lamLo) (hlam : lam ∈ Set.Icc lamLo lamHi)
    (ht : 0 ≤ t) (K : ℕ) (hr : scEnRatio K (lamHi / 2) (t / 2) ≤ 1 / 2) :
    scCapE0 lam t ≤ Real.exp (-lamLo) *
      (∑ k ∈ range K, scCE k * (lamHi / 2) ^ (k + 2) * (1 - chiSf (k + 2) t)
        + 2 * (scCE K * (lamHi / 2) ^ (K + 2) * ((t / 2) ^ (K + 3) / ((K + 3).factorial : ℝ)))) := by
  obtain ⟨hl1, hl2⟩ := hlam
  have hl0 : 0 ≤ lam := le_trans hlo hl1
  have hh0 : 0 ≤ lamHi := le_trans hl0 hl2
  have hmuh : 0 ≤ lamHi / 2 := by positivity
  have htx : 0 ≤ t / 2 := by positivity
  unfold scCapE0
  have hS := sc_summable_capE0 hl0 ht
  have hSh := sc_summable_capE0 hh0 ht
  have hterm : ∀ k : ℕ, scCE k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 2) t) ≤
      scCE k * (lamHi / 2) ^ (k + 2) * (1 - chiSf (k + 2) t) := by
    intro k
    have hc := sc_cE_pos k
    have hn := sc_one_sub_chiSf_nonneg (k + 2) ht
    have hp : (lam / 2) ^ (k + 2) ≤ (lamHi / 2) ^ (k + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le) hn
  have hsplit := hS.sum_add_tsum_nat_add K
  have htail : ∑' j : ℕ, scCE (j + K) * (lam / 2) ^ (j + K + 2) * (1 - chiSf (j + K + 2) t) ≤
      2 * (scCE K * (lamHi / 2) ^ (K + 2) * ((t / 2) ^ (K + 3) / ((K + 3).factorial : ℝ))) := by
    refine le_trans ?_ (sc_enTail_le hmuh htx K hr)
    refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff K).mpr hS)
      (scen_shift_summable hmuh htx K hr)
    refine le_trans (hterm (j + K)) ?_
    have h := sc_one_sub_chiSf_le (j + K + 2) ht
    have hc := sc_cE_pos (j + K)
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hhead : ∑ k ∈ range K, scCE k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 2) t) ≤
      ∑ k ∈ range K, scCE k * (lamHi / 2) ^ (k + 2) * (1 - chiSf (k + 2) t) :=
    Finset.sum_le_sum (fun k _ => hterm k)
  have hfin : ∑' k : ℕ, scCE k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 2) t) ≤
      ∑ k ∈ range K, scCE k * (lamHi / 2) ^ (k + 2) * (1 - chiSf (k + 2) t)
        + 2 * (scCE K * (lamHi / 2) ^ (K + 2) * ((t / 2) ^ (K + 3) / ((K + 3).factorial : ℝ))) := by
    rw [← hsplit]; linarith
  have hnn : 0 ≤ ∑' k : ℕ, scCE k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 2) t) :=
    tsum_nonneg (fun k => by
      have := sc_cE_pos k
      have := sc_one_sub_chiSf_nonneg (k + 2) ht
      positivity)
  have hexp : Real.exp (-lam) ≤ Real.exp (-lamLo) := Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ Real.exp (-lamLo) * ∑' k : ℕ, scCE k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 2) t) :=
        mul_le_mul_of_nonneg_right hexp hnn
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin (Real.exp_pos _).le

end GwPaper.Sg
