-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChLegOrth

/-!
# Ch: Parseval for polynomials of degree ≤ 6 in the basis `p_0, …, p_6`

`⟨f g⟩ = Σ_{j ≤ 6} ⟨f p_j⟩⟨g p_j⟩` for `f, g` of degree `≤ 6` (used for the model covariance: every product of at most
two phase derivatives has degree `≤ 6`).

## Proof plan
* Reproducing identity for monomials: `s^n = Σ_{j ≤ 6} ⟨s^n p_j⟩ p_j(s)` for `n ≤ 6` (7 polynomial identities; compute
  the 49 coefficients `⟨s^n p_j⟩` with `ch_avg_poly`, then `ring_nf`/`field_simp` with `Real.sq_sqrt`).
* By linearity `f = Σ_j ⟨f p_j⟩ p_j` pointwise for `f = Σ_n a_n s^n`; insert into `⟨f g⟩`, use linearity of `chAvg`
  (`intervalIntegral.integral_finset_sum`) and `ch_legN_orth`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private theorem chpv_legP_cont (k : ℕ) : Continuous (chLegP k) := by
  by_cases hk : k ≤ 6
  · interval_cases k <;> (eta_expand; simp only [chLegP]; fun_prop)
  · have : chLegP k = fun _ => 0 := by
      funext s
      unfold chLegP
      split <;> first | rfl | (exfalso; omega)
    rw [this]; fun_prop

private theorem chpv_legN_cont (k : ℕ) : Continuous (chLegN k) := by
  unfold chLegN
  exact continuous_const.mul (chpv_legP_cont k)

private theorem chpv_const_mul (c : ℝ) (f : ℝ → ℝ) : chAvg (fun s => c * f s) = c * chAvg f := by
  unfold chAvg
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem chpv_avg_sum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) :
    chAvg (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, chAvg (F i) := by
  unfold chAvg
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hF i).intervalIntegrable _ _), Finset.mul_sum]

private theorem chpv_mono : ∀ n : Fin 7, ∃ d : Fin 7 → ℝ, ∀ s : ℝ,
    s ^ (n : ℕ) = ∑ k : Fin 7, d k * chLegP (k : ℕ) s := by
  intro n
  fin_cases n
  · exact ⟨![1, 0, 0, 0, 0, 0, 0], fun s => by
      simp [Fin.sum_univ_succ, chLegP]⟩
  · exact ⟨![0, 1, 0, 0, 0, 0, 0], fun s => by
      simp [Fin.sum_univ_succ, chLegP]⟩
  · exact ⟨![1/3, 0, 2/3, 0, 0, 0, 0], fun s => by
      simp [Fin.sum_univ_succ, chLegP]; ring⟩
  · exact ⟨![0, 3/5, 0, 2/5, 0, 0, 0], fun s => by
      simp [Fin.sum_univ_succ, chLegP]; ring⟩
  · exact ⟨![1/5, 0, 4/7, 0, 8/35, 0, 0], fun s => by
      simp [Fin.sum_univ_succ, chLegP]; ring⟩
  · exact ⟨![0, 3/7, 0, 4/9, 0, 8/63, 0], fun s => by
      simp [Fin.sum_univ_succ, chLegP]; ring⟩
  · exact ⟨![1/7, 0, 10/21, 0, 24/77, 0, 16/231], fun s => by
      simp [Fin.sum_univ_succ, chLegP]; ring⟩

private theorem chpv_expand (a : Fin 7 → ℝ) : ∃ C : Fin 7 → ℝ, ∀ s : ℝ,
    ∑ n : Fin 7, a n * s ^ (n : ℕ) = ∑ k : Fin 7, C k * chLegN (k : ℕ) s := by
  choose d hd using chpv_mono
  refine ⟨fun k => (∑ n : Fin 7, a n * d n k) / Real.sqrt (2 * ((k : ℕ) : ℝ) + 1), fun s => ?_⟩
  have h1 : ∀ n : Fin 7, a n * s ^ (n : ℕ) = ∑ k : Fin 7, a n * d n k * chLegP (k : ℕ) s := by
    intro n
    rw [hd n s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpos : 0 < Real.sqrt (2 * ((k : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  unfold chLegN
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  field_simp

private theorem chpv_coef (f : ℝ → ℝ) (C : Fin 7 → ℝ)
    (hf : ∀ s, f s = ∑ k : Fin 7, C k * chLegN (k : ℕ) s) (j : Fin 7) :
    chAvg (fun s => f s * chLegN (j : ℕ) s) = C j := by
  have h1 : (fun s => f s * chLegN (j : ℕ) s) = fun s =>
      ∑ k : Fin 7, C k * (chLegN (k : ℕ) s * chLegN (j : ℕ) s) := by
    funext s
    rw [hf s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  refine (chpv_avg_sum _ _ (fun k => continuous_const.mul ((chpv_legN_cont _).mul (chpv_legN_cont _)))).trans ?_
  have h2 : ∀ k : Fin 7, chAvg (fun s => C k * (chLegN (k : ℕ) s * chLegN (j : ℕ) s)) =
      if k = j then C j else 0 := by
    intro k
    rw [chpv_const_mul, ch_legN_orth _ _ (by omega) (by omega)]
    by_cases hk : k = j
    · subst hk; simp
    · have : (k : ℕ) ≠ (j : ℕ) := fun h => hk (Fin.ext h)
      simp [hk, this]
  refine (Finset.sum_congr rfl (fun k _ => h2 k)).trans ?_
  simp

theorem ch_reproduce (a : Fin 7 → ℝ) (s : ℝ) :
    ∑ n : Fin 7, a n * s ^ (n : ℕ) =
      ∑ j : Fin 7, chAvg (fun s => (∑ n : Fin 7, a n * s ^ (n : ℕ)) * chLegN j s) * chLegN j s := by
  obtain ⟨C, hC⟩ := chpv_expand a
  rw [hC s]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chpv_coef _ C hC j]

theorem ch_parseval (a b : Fin 7 → ℝ) :
    chAvg (fun s => (∑ n : Fin 7, a n * s ^ (n : ℕ)) * (∑ n : Fin 7, b n * s ^ (n : ℕ))) =
      ∑ j : Fin 7, chAvg (fun s => (∑ n : Fin 7, a n * s ^ (n : ℕ)) * chLegN j s) *
        chAvg (fun s => (∑ n : Fin 7, b n * s ^ (n : ℕ)) * chLegN j s) := by
  obtain ⟨C, hC⟩ := chpv_expand a
  obtain ⟨E, hE⟩ := chpv_expand b
  have h1 : (fun s => (∑ n : Fin 7, a n * s ^ (n : ℕ)) * (∑ n : Fin 7, b n * s ^ (n : ℕ))) =
      fun s => ∑ i : Fin 7, ∑ j : Fin 7, C i * E j * (chLegN (i : ℕ) s * chLegN (j : ℕ) s) := by
    funext s
    rw [hC s, hE s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hc : ∀ i : Fin 7, Continuous fun s => ∑ j : Fin 7, C i * E j * (chLegN (i : ℕ) s * chLegN (j : ℕ) s) :=
    fun i => continuous_finsetSum _ fun j _ => continuous_const.mul ((chpv_legN_cont _).mul (chpv_legN_cont _))
  rw [h1]
  refine (chpv_avg_sum _ _ hc).trans ?_
  have h3 : ∀ j : Fin 7, chAvg (fun s => (∑ n : Fin 7, a n * s ^ (n : ℕ)) * chLegN (j : ℕ) s) = C j :=
    fun j => chpv_coef _ C hC j
  have h4 : ∀ j : Fin 7, chAvg (fun s => (∑ n : Fin 7, b n * s ^ (n : ℕ)) * chLegN (j : ℕ) s) = E j :=
    fun j => chpv_coef _ E hE j
  simp_rw [h3, h4]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (chpv_avg_sum _ _ (fun j => continuous_const.mul ((chpv_legN_cont _).mul (chpv_legN_cont _)))).trans ?_
  have h2 : ∀ j : Fin 7, chAvg (fun s => C i * E j * (chLegN (i : ℕ) s * chLegN (j : ℕ) s)) =
      if i = j then C i * E j else 0 := by
    intro j
    rw [chpv_const_mul, ch_legN_orth _ _ (by omega) (by omega)]
    by_cases hk : i = j
    · simp [hk]
    · have : (i : ℕ) ≠ (j : ℕ) := fun h => hk (Fin.ext h)
      simp [hk, this]
  refine (Finset.sum_congr rfl (fun k _ => h2 k)).trans ?_
  simp

end GwPaper.Cr
