-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtBasic

/-!
# Part Yt, package `YtPointwise`: perturbation of the sampled pair transform (finite algebra)

Source: THEOREM.md sect. 2 ("the pointwise error of the pair transform relative to the discrete
B^{-1} ∑ K_ij e(λ·(p(t_i) - p(t_j))) is bounded ... by Cauchy–Schwarz").

Statements.
* `discResponse_eq_phase`: `discResponse t B Kc λ = B⁻¹ ∑ⱼₖ Kc j k e_j conj e_k`, `e_j = ytPhase λ (t j)`.
* `yt_sum_norm_le`: `∑ⱼₖ ‖Kc j k‖ ≤ n · √(∑ⱼₖ ‖Kc j k‖²)` (Cauchy–Schwarz over the `n²` entries).
* `yt_pert_bound`: if `‖e j‖ = 1` and `a j = B^{-1/2} e j (1 + ε_j)` with `‖ε_j‖ ≤ δ`, then
  `‖∑ⱼₖ Kc j k a_j conj a_k - B⁻¹ ∑ⱼₖ Kc j k e_j conj e_k‖ ≤ B⁻¹ (2δ + δ²) n √(∑ ‖Kc‖²)`.

Plan.
* `discResponse_eq_phase`: unfold `discResponse`; `ytPhase_pair` termwise (`Finset.sum_congr`).
* `yt_sum_norm_le`: `Finset.sum_mul_sq_le_sq_mul_sq` (or `inner_mul_le_norm_mul_norm`) on
  `Finset.univ ×ˢ Finset.univ` (`Finset.sum_product'`) with `g = 1` gives `(∑ ‖K‖)² ≤ n² ∑ ‖K‖²`
  (`Finset.card_univ`, `Fintype.card_fin`, `Finset.card_product`); then `Real.le_sqrt`/`Real.sqrt_le_sqrt`,
  `Real.sqrt_mul_self`, `Real.sqrt_mul`. Alternatively `abs_le_of_sq_le_sq'`/`pow_le_pow_left` + `Real.sqrt_sq`.
* `yt_pert_bound`: `choose ε hε using ha`. Termwise
  `a_j conj a_k = B⁻¹ e_j conj e_k (1 + ε_j)(1 + conj ε_k)` (`map_mul`, `map_inv₀`, `Complex.conj_ofReal`,
  `(√B)⁻¹ * (√B)⁻¹ = B⁻¹` from `Complex.ofReal_mul`, `Real.mul_self_sqrt hB.le`; `ring`).
  Difference of the two sums `= B⁻¹ ∑ⱼₖ Kc j k e_j conj e_k (ε_j + conj ε_k + ε_j conj ε_k)`
  (`Finset.mul_sum`, `← Finset.sum_sub_distrib`, ring). `norm_sum_le` twice, `norm_mul`, `‖e‖ = 1`,
  `RCLike.norm_conj`, `‖ε_j + conj ε_k + ε_j conj ε_k‖ ≤ 2δ + δ²` (`norm_add₃_le`, `norm_mul`, `mul_le_mul`),
  `Finset.sum_le_sum`, `← Finset.sum_mul`, then `yt_sum_norm_le` and `mul_le_mul_of_nonneg_left`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem discResponse_eq_phase {n : ℕ} (t : Fin n → ℝ) (B : ℝ) (Kc : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℝ × ℝ × ℝ) :
    discResponse t B Kc lam = (B : ℂ)⁻¹ *
      ∑ j, ∑ k, Kc j k * (ytPhase lam (t j) * (starRingEnd ℂ) (ytPhase lam (t k))) := by
  unfold discResponse
  simp only [ytPhase_pair]

theorem yt_sum_norm_le {n : ℕ} (Kc : Matrix (Fin n) (Fin n) ℂ) :
    ∑ j, ∑ k, ‖Kc j k‖ ≤ (n : ℝ) * Real.sqrt (ytFrob Kc) := by
  have hFnn : 0 ≤ ytFrob Kc := by unfold ytFrob; positivity
  have hSnn : 0 ≤ ∑ j, ∑ k, ‖Kc j k‖ := by positivity
  -- Cauchy-Schwarz over the n² entries (indexed by `Fin n × Fin n`) with weight `1`
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun _ => (1 : ℝ)) (fun p => ‖Kc p.1 p.2‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] at hcs
  have hS2 : (∑ j, ∑ k, ‖Kc j k‖) ^ 2 ≤ (n : ℝ) ^ 2 * ytFrob Kc := by
    unfold ytFrob
    push_cast at hcs
    nlinarith [hcs]
  have hrhs : ((n : ℝ) * Real.sqrt (ytFrob Kc)) ^ 2 = (n : ℝ) ^ 2 * ytFrob Kc := by
    rw [mul_pow, Real.sq_sqrt hFnn]
  exact (pow_le_pow_iff_left₀ hSnn (by positivity) two_ne_zero).mp (by rw [hrhs]; exact hS2)

theorem yt_pert_bound {n : ℕ} (Kc : Matrix (Fin n) (Fin n) ℂ) (e a : Fin n → ℂ) {B δ : ℝ}
    (hB : 0 < B) (hδ : 0 ≤ δ) (he : ∀ j, ‖e j‖ = 1)
    (ha : ∀ j, ∃ ε : ℂ, ‖ε‖ ≤ δ ∧ a j = ((Real.sqrt B : ℂ))⁻¹ * e j * (1 + ε)) :
    ‖∑ j, ∑ k, Kc j k * a j * (starRingEnd ℂ) (a k) -
        (B : ℂ)⁻¹ * ∑ j, ∑ k, Kc j k * (e j * (starRingEnd ℂ) (e k))‖ ≤
      B⁻¹ * (2 * δ + δ ^ 2) * n * Real.sqrt (ytFrob Kc) := by
  choose ε hε using ha
  set s : ℝ := Real.sqrt B with hs_def
  have hss : (s : ℂ) * (s : ℂ) = (B : ℂ) := by
    rw [← Complex.ofReal_mul, hs_def, Real.mul_self_sqrt hB.le]
  have hcc : ((s : ℂ))⁻¹ * ((s : ℂ))⁻¹ = (B : ℂ)⁻¹ := by
    rw [← mul_inv, hss]
  have hconj : (starRingEnd ℂ) ((s : ℂ))⁻¹ = ((s : ℂ))⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  -- termwise identity: a_j conj a_k - B⁻¹ e_j conj e_k = B⁻¹ e_j conj e_k (ε_j + conj ε_k + ε_j conj ε_k)
  have hterm : ∀ j k, Kc j k * a j * (starRingEnd ℂ) (a k) -
      (B : ℂ)⁻¹ * (Kc j k * (e j * (starRingEnd ℂ) (e k))) =
      (B : ℂ)⁻¹ * (Kc j k * e j * (starRingEnd ℂ) (e k)) *
        (ε j + (starRingEnd ℂ) (ε k) + ε j * (starRingEnd ℂ) (ε k)) := by
    intro j k
    rw [(hε j).2, (hε k).2]
    simp only [map_mul, map_add, map_one, hconj]
    linear_combination (Kc j k * e j * (starRingEnd ℂ) (e k) * (1 + ε j) *
      (1 + (starRingEnd ℂ) (ε k))) * hcc
  have hsum : ∑ j, ∑ k, Kc j k * a j * (starRingEnd ℂ) (a k) -
      (B : ℂ)⁻¹ * ∑ j, ∑ k, Kc j k * (e j * (starRingEnd ℂ) (e k)) =
      ∑ j, ∑ k, (B : ℂ)⁻¹ * (Kc j k * e j * (starRingEnd ℂ) (e k)) *
        (ε j + (starRingEnd ℂ) (ε k) + ε j * (starRingEnd ℂ) (ε k)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hterm j k
  have hBn : ‖(B : ℂ)⁻¹‖ = B⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  have hc0 : 0 ≤ B⁻¹ * (2 * δ + δ ^ 2) := mul_nonneg (inv_nonneg.mpr hB.le) (by nlinarith)
  have hterm_bound : ∀ j k, ‖(B : ℂ)⁻¹ * (Kc j k * e j * (starRingEnd ℂ) (e k)) *
      (ε j + (starRingEnd ℂ) (ε k) + ε j * (starRingEnd ℂ) (ε k))‖ ≤
      B⁻¹ * (2 * δ + δ ^ 2) * ‖Kc j k‖ := by
    intro j k
    have h3 : ‖ε j + (starRingEnd ℂ) (ε k) + ε j * (starRingEnd ℂ) (ε k)‖ ≤ 2 * δ + δ ^ 2 := by
      refine norm_add₃_le.trans ?_
      simp only [norm_mul, Complex.norm_conj]
      nlinarith [(hε j).1, (hε k).1, norm_nonneg (ε j), norm_nonneg (ε k)]
    have hnorm : ‖(B : ℂ)⁻¹ * (Kc j k * e j * (starRingEnd ℂ) (e k))‖ = B⁻¹ * ‖Kc j k‖ := by
      simp only [norm_mul, Complex.norm_conj, he j, he k, hBn, mul_one]
    rw [norm_mul, hnorm]
    have hK : 0 ≤ B⁻¹ * ‖Kc j k‖ := mul_nonneg (inv_nonneg.mpr hB.le) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h3 hK]
  calc ‖∑ j, ∑ k, Kc j k * a j * (starRingEnd ℂ) (a k) -
        (B : ℂ)⁻¹ * ∑ j, ∑ k, Kc j k * (e j * (starRingEnd ℂ) (e k))‖
      = ‖∑ j, ∑ k, (B : ℂ)⁻¹ * (Kc j k * e j * (starRingEnd ℂ) (e k)) *
        (ε j + (starRingEnd ℂ) (ε k) + ε j * (starRingEnd ℂ) (ε k))‖ := by rw [hsum]
    _ ≤ ∑ j, ‖∑ k, (B : ℂ)⁻¹ * (Kc j k * e j * (starRingEnd ℂ) (e k)) *
        (ε j + (starRingEnd ℂ) (ε k) + ε j * (starRingEnd ℂ) (ε k))‖ := norm_sum_le _ _
    _ ≤ ∑ j, ∑ k, ‖(B : ℂ)⁻¹ * (Kc j k * e j * (starRingEnd ℂ) (e k)) *
        (ε j + (starRingEnd ℂ) (ε k) + ε j * (starRingEnd ℂ) (ε k))‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ ≤ ∑ j, ∑ k, B⁻¹ * (2 * δ + δ ^ 2) * ‖Kc j k‖ :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm_bound j k
    _ = B⁻¹ * (2 * δ + δ ^ 2) * ∑ j, ∑ k, ‖Kc j k‖ := by
        simp only [Finset.mul_sum]
    _ ≤ B⁻¹ * (2 * δ + δ ^ 2) * ((n : ℝ) * Real.sqrt (ytFrob Kc)) :=
        mul_le_mul_of_nonneg_left (yt_sum_norm_le Kc) hc0
    _ = B⁻¹ * (2 * δ + δ ^ 2) * n * Real.sqrt (ytFrob Kc) := by ring

end GwExponent.Algebra
