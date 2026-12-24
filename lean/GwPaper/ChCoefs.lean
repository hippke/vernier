-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChParseval
import GwPaper.ChKapTable

/-!
# Ch: the model coefficients in closed form

`ψ_k = m_k + Σ_a Mw_{ka} l_a` (degree `≤ 3`; `m = (0, πT²/12, 0)`), hence
`⟨ψ_k p_0⟩ = m_k`, `⟨ψ_k p_{a+1}⟩ = Mw_{ka}`, `⟨ψ_k p_j⟩ = 0` (`j ≥ 4`),
`⟨ψ_k ψ_l p_0⟩ = g_{kl} + m_k m_l`, `⟨ψ_k ψ_l p_{j+1}⟩ = (Mw κ_j Mwᵀ)_{kl} + m_k Mw_{l j} + m_l Mw_{k j}`
(the last two terms only for `j < 3`).

## Proof plan
* `ch_C1_zero`, `ch_C1_succ`, `ch_C1_high`: `chPsi k s = c_k s^{k+1}` with `c_k = 2π (T/2)^{k+1}/(k+1)!`; expand
  `chLegN j`, `ch_avg_poly`, `norm_num [chMw]` (square roots: `Real.sqrt_eq_iff`, `Real.mul_self_sqrt`;
  `chMw` was checked numerically against the integrals). For `j ≥ 7`: `chLegP j = 0` (match falls through).
* `ch_psi_expand`: from the three previous lemmas and `ch_reproduce` (degree of `ψ_k` is `≤ 3`), with `p_{a+1} = chLegN (a+1)`.
* `ch_C2_zero`, `ch_C2_succ`: insert `ch_psi_expand` for both factors, expand the product, linearity of `chAvg`,
  `ch_legN_orth` (for `⟨l_a p_{j+1}⟩ = δ`, `⟨p_0 p_j⟩ = δ`) and `ch_kap_eq` (for `⟨l_a l_b p_{j+1}⟩`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- Moments `⟨s^m P_j⟩` for `1 ≤ m ≤ 3` (rational). -/
def chcoM (m j : ℕ) : ℚ :=
  if m = 1 ∧ j = 1 then 1/3 else if m = 2 ∧ j = 0 then 1/3 else if m = 2 ∧ j = 2 then 2/15
  else if m = 3 ∧ j = 1 then 1/5 else if m = 3 ∧ j = 3 then 2/35 else 0

private theorem chco_legP_high (j : ℕ) (hj : 7 ≤ j) : chLegP j = fun _ => 0 := by
  funext s
  unfold chLegP
  split <;> first | rfl | (exfalso; omega)

private theorem chco_mom (m j : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 3) :
    chAvg (fun s => s ^ m * chLegP j s) = (chcoM m j : ℝ) := by
  by_cases hj : j ≤ 6
  · interval_cases m <;> interval_cases j <;>
    (unfold chAvg; norm_num [chLegP, chcoM] <;> ring_nf <;>
     simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
       [intervalIntegral.integral_add, integral_pow, intervalIntegral.integral_mul_const] <;>
     norm_num)
  · rw [chco_legP_high j (by omega)]
    unfold chAvg chcoM
    interval_cases m <;> simp [show ¬ (j = 0) by omega, show ¬ (j = 1) by omega, show ¬ (j = 2) by omega,
      show ¬ (j = 3) by omega]

private theorem chco_const_mul (c : ℝ) (f : ℝ → ℝ) : chAvg (fun s => c * f s) = c * chAvg f := by
  unfold chAvg
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem chco_C1_eq (k : Fin 3) (j : ℕ) :
    chC1 k j = (2 * π * (Tspan / 2) ^ (k.val + 1) / ((k.val + 1).factorial : ℝ)) *
      (Real.sqrt (2 * (j : ℝ) + 1) * (chcoM (k.val + 1) j : ℝ)) := by
  have h : (fun s => chPsi k s * chLegN j s) = fun s =>
      (2 * π * (Tspan / 2) ^ (k.val + 1) / ((k.val + 1).factorial : ℝ)) *
        (Real.sqrt (2 * (j : ℝ) + 1) * (s ^ (k.val + 1) * chLegP j s)) := by
    funext s
    unfold chPsi chLegN
    rw [mul_pow]
    ring
  unfold chC1
  rw [h, chco_const_mul, chco_const_mul, chco_mom _ _ (by omega) (by have := k.isLt; omega)]

theorem ch_C1_zero (k : Fin 3) : chC1 k 0 = if k = 1 then π * Tspan ^ 2 / 12 else 0 := by
  rw [chco_C1_eq]
  fin_cases k <;> simp [chcoM]; ring

theorem ch_C1_succ (k a : Fin 3) : chC1 k (a.val + 1) = chMw k a := by
  rw [chco_C1_eq]
  fin_cases k <;> fin_cases a <;> simp [chcoM, chMw, Nat.factorial] <;> norm_num <;> field_simp <;>
    (try simp only [Real.sq_sqrt, Nat.ofNat_nonneg]) <;> ring

theorem ch_C1_high (k : Fin 3) (j : ℕ) (hj : 4 ≤ j) : chC1 k j = 0 := by
  rw [chco_C1_eq]
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  have h2 : j ≠ 2 := by omega
  have h3 : j ≠ 3 := by omega
  fin_cases k <;> simp [chcoM, h0, h1, h2, h3]

theorem ch_psi_expand (k : Fin 3) (s : ℝ) :
    chPsi k s = chC1 k 0 + ∑ a, chMw k a * chLegN (a.val + 1) s := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have p3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have p5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have p7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  rw [ch_C1_zero]
  fin_cases k <;> simp [Fin.sum_univ_three, chMw, chPsi, chLegN, chLegP, Nat.factorial] <;> norm_num <;>
    field_simp <;> (try simp only [h3, h5, h7]) <;> ring

private theorem chco_legP_cont (k : ℕ) : Continuous (chLegP k) := by
  by_cases hk : k ≤ 6
  · interval_cases k <;> (eta_expand; simp only [chLegP]; fun_prop)
  · rw [chco_legP_high k (by omega)]; fun_prop

private theorem chco_legN_cont (k : ℕ) : Continuous (chLegN k) := by
  unfold chLegN
  exact continuous_const.mul (chco_legP_cont k)

private theorem chco_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    chAvg (fun s => f s + g s) = chAvg f + chAvg g := by
  unfold chAvg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

private theorem chco_sum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) :
    chAvg (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, chAvg (F i) := by
  unfold chAvg
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hF i).intervalIntegrable _ _), Finset.mul_sum]

private theorem chco_add4 (f g h d : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hd : Continuous d) :
    chAvg (fun s => f s + g s + h s + d s) = chAvg f + chAvg g + chAvg h + chAvg d := by
  have e1 := chco_add (fun s => f s + g s + h s) d ((hf.add hg).add hh) hd
  have e2 := chco_add (fun s => f s + g s) h (hf.add hg) hh
  have e3 := chco_add f g hf hg
  rw [e1, e2, e3]

private theorem chco_C2_gen (k l : Fin 3) (j : ℕ) :
    chC2 k l j = chC1 k 0 * chC1 l 0 * chAvg (fun s => chLegN j s) +
      ∑ b, (chC1 k 0 * chMw l b) * chAvg (fun s => chLegN (b.val + 1) s * chLegN j s) +
      ∑ a, (chC1 l 0 * chMw k a) * chAvg (fun s => chLegN (a.val + 1) s * chLegN j s) +
      ∑ a, ∑ b, (chMw k a * chMw l b) *
        chAvg (fun s => chLegN (a.val + 1) s * chLegN (b.val + 1) s * chLegN j s) := by
  have hL : ∀ a : Fin 3, Continuous (chLegN (a.val + 1)) := fun a => chco_legN_cont _
  have hp := chco_legN_cont j
  have hfun : (fun s => chPsi k s * chPsi l s * chLegN j s) = fun s =>
      (chC1 k 0 * chC1 l 0 * chLegN j s +
      ∑ b, (chC1 k 0 * chMw l b) * (chLegN (b.val + 1) s * chLegN j s)) +
      ∑ a, (chC1 l 0 * chMw k a) * (chLegN (a.val + 1) s * chLegN j s) +
      ∑ a, ∑ b, (chMw k a * chMw l b) * (chLegN (a.val + 1) s * chLegN (b.val + 1) s * chLegN j s) := by
    funext s
    rw [ch_psi_expand k s, ch_psi_expand l s]
    simp only [Fin.sum_univ_three]
    ring
  have c1 : Continuous fun s => chC1 k 0 * chC1 l 0 * chLegN j s := continuous_const.mul hp
  have c2 : Continuous fun s => ∑ b, (chC1 k 0 * chMw l b) * (chLegN (b.val + 1) s * chLegN j s) :=
    continuous_finsetSum _ fun b _ => continuous_const.mul ((hL b).mul hp)
  have c3 : Continuous fun s => ∑ a, (chC1 l 0 * chMw k a) * (chLegN (a.val + 1) s * chLegN j s) :=
    continuous_finsetSum _ fun a _ => continuous_const.mul ((hL a).mul hp)
  have c4 : ∀ a : Fin 3, Continuous fun s =>
      ∑ b, (chMw k a * chMw l b) * (chLegN (a.val + 1) s * chLegN (b.val + 1) s * chLegN j s) :=
    fun a => continuous_finsetSum _ fun b _ => continuous_const.mul (((hL a).mul (hL b)).mul hp)
  unfold chC2
  rw [hfun]
  have c4' : Continuous fun s => ∑ a, ∑ b, (chMw k a * chMw l b) *
      (chLegN (a.val + 1) s * chLegN (b.val + 1) s * chLegN j s) :=
    continuous_finsetSum _ fun a _ => c4 a
  have e2 : chAvg (fun s => ∑ b, (chC1 k 0 * chMw l b) * (chLegN (b.val + 1) s * chLegN j s)) =
      ∑ b, chAvg (fun s => (chC1 k 0 * chMw l b) * (chLegN (b.val + 1) s * chLegN j s)) :=
    chco_sum _ _ (fun b => continuous_const.mul ((hL b).mul hp))
  have e3 : chAvg (fun s => ∑ a, (chC1 l 0 * chMw k a) * (chLegN (a.val + 1) s * chLegN j s)) =
      ∑ a, chAvg (fun s => (chC1 l 0 * chMw k a) * (chLegN (a.val + 1) s * chLegN j s)) :=
    chco_sum _ _ (fun a => continuous_const.mul ((hL a).mul hp))
  have e4 : chAvg (fun s => ∑ a, ∑ b, (chMw k a * chMw l b) *
      (chLegN (a.val + 1) s * chLegN (b.val + 1) s * chLegN j s)) =
      ∑ a, ∑ b, chAvg (fun s => (chMw k a * chMw l b) *
        (chLegN (a.val + 1) s * chLegN (b.val + 1) s * chLegN j s)) := by
    rw [chco_sum _ _ c4]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact chco_sum _ _ (fun b => continuous_const.mul (((hL a).mul (hL b)).mul hp))
  rw [chco_add4 _ _ _ _ c1 c2 c3 c4', chco_const_mul, e2, e3, e4]
  simp only [chco_const_mul]

private theorem chco_legN_zero (s : ℝ) : chLegN 0 s = 1 := by
  simp [chLegN, chLegP]

private theorem chco_avg_one : chAvg (fun _ => (1 : ℝ)) = 1 := by
  unfold chAvg; simp; norm_num

private theorem chco_orth0 (i : ℕ) (hi : i ≤ 6) :
    chAvg (fun s => chLegN i s) = if i = 0 then 1 else 0 := by
  have := ch_legN_orth i 0 hi (by norm_num)
  simpa [chco_legN_zero] using this

theorem ch_C2_zero (k l : Fin 3) : chC2 k l 0 = ∑ a, chMw k a * chMw l a + chC1 k 0 * chC1 l 0 := by
  rw [chco_C2_gen]
  have h0 : chAvg (fun s => chLegN 0 s) = 1 := by simp [chco_legN_zero, chco_avg_one]
  have h1 : ∀ b : Fin 3, chAvg (fun s => chLegN (b.val + 1) s * chLegN 0 s) = 0 := by
    intro b
    rw [ch_legN_orth _ _ (by have := b.isLt; omega) (by norm_num)]
    simp
  have h2 : ∀ a b : Fin 3, chAvg (fun s => chLegN (a.val + 1) s * chLegN (b.val + 1) s * chLegN 0 s) =
      if a = b then 1 else 0 := by
    intro a b
    have : (fun s => chLegN (a.val + 1) s * chLegN (b.val + 1) s * chLegN 0 s) =
        fun s => chLegN (a.val + 1) s * chLegN (b.val + 1) s := by
      funext s; rw [chco_legN_zero, mul_one]
    rw [this, ch_legN_orth _ _ (by have := a.isLt; omega) (by have := b.isLt; omega)]
    simp [Fin.ext_iff]
  simp only [h0, h1, h2, mul_zero, Finset.sum_const_zero, mul_ite, mul_one, add_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem ch_C2_succ (k l : Fin 3) (j : Fin 6) :
    chC2 k l (j.val + 1) = ∑ a, ∑ b, chMw k a * chMw l b * chKap a b j +
      chC1 k 0 * (∑ b, if chI3 b = j then chMw l b else 0) +
      chC1 l 0 * (∑ a, if chI3 a = j then chMw k a else 0) := by
  rw [chco_C2_gen]
  have hj : (j : ℕ) + 1 ≤ 6 := by have := j.isLt; omega
  have h0 : chAvg (fun s => chLegN (j.val + 1) s) = 0 := by
    rw [chco_orth0 _ hj]; simp
  have h1 : ∀ b : Fin 3, chAvg (fun s => chLegN (b.val + 1) s * chLegN (j.val + 1) s) =
      if chI3 b = j then 1 else 0 := by
    intro b
    rw [ch_legN_orth _ _ (by have := b.isLt; omega) hj]
    have : (b.val + 1 = j.val + 1) ↔ chI3 b = j := by
      simp [chI3, Fin.ext_iff]
    simp only [this]
  simp only [h0, h1, ch_kap_eq, mul_zero, zero_add]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [mul_ite, mul_zero]
  ring

end GwPaper.Cr
