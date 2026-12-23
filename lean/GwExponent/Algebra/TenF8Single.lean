-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenDefs
import GwExponent.Algebra.ValTensorPow
import GwExponent.Algebra.SymWords
import GwExponent.Algebra.Walsh
import GwExponent.Algebra.LevMarkov

/-!
# Sixteenth moment of one response from the frame bound (package `TenF8Single`)

Let `f` have degree `≤ k0` (`DegLe k0 f`) and let `FrameBound μ (8k) (Kf k)`, `Kf k ≥ 0`, for `k = 1, …, k0`. Then
  `E_θ u_f(θ)¹⁶ ≤ k0¹⁵ · (Var₀ f)⁸ · ∑_{k=1}^{k0} Kf k / (k!)⁸`.
(DETQ Lemma F8, the per-function step: `u = ∑_k f_k(μ)`, power mean, `E f_k(μ)¹⁶ ≤ Kf k (‖f_k‖²/k!)⁸` from the frame
bound at length `8k` applied to the eighth tensor power of the symmetrised coefficient tensor.)
For the chirp `Kf k = 729 Cbox8 h^{16k}/m⁶` and the bound is `≤ (729 Cbox8/m⁶) k0¹⁶ H⁸ (Var₀ f)⁸`.
Source: DETQ.md sect. 1, Lemma F8 and proof.

Proof plan.
1. `shift μ f θ = ∑_{k ∈ Icc 1 k0} degPart f k (μ θ)`: `shift_eq_sum_degPart` (Walsh) sums over `Icc 1 (card ι)`;
   terms with `k > k0` vanish (`degPart` unfolds to a sum of `walsh f S · …` over `|S| = k`, and `walsh f S = 0` by
   `hf` (contrapositive), cf. the private `lev_degPart_zero_out` in LevFrameWin), terms with `k > card ι` vanish
   (`degPart_eq_zero_of_gt`); use `Finset.sum_subset` both ways (or copy `lev_win_sum`, LevFrameWin, private).
2. Power mean: `(∑_{k ∈ Icc 1 k0} a_k)¹⁶ ≤ k0¹⁵ ∑ a_k¹⁶`: `|∑ a| ≤ ∑ |a|` (`Finset.abs_sum_le_sum_abs`), then
   `pow_sum_div_card_le_sum_pow` (Mathlib, Algebra/Order/Chebyshev) with `n = 15` on `|a_k|`, `card (Icc 1 k0) = k0`
   (`Nat.card_Icc`), `|a|¹⁶ = a¹⁶` (`Even.pow_abs`). If `k0 = 0` both sides are `0` (empty sum).
3. Per degree: `degPart f k (μ θ) = ∑_w symCoef f k w ∏_t μ θ (w t)` (`degPart_eq_symWords`), so `frame_pow`
   (ValTensorPow) with `q = 8`, `j = k` and `hF k` (`FrameBound μ (8 * k) (Kf k)`) gives
   `eθ (degPart¹⁶) ≤ Kf k (∑_w symCoef²)⁸ = Kf k (degNormSq f k / k!)⁸` (`symCoef_normSq`; `2 * 8 = 16`).
4. `degNormSq f k ≤ nullVar f` for `k ≥ 1` (`degNormSq_le_nullVar`), `0 ≤ degNormSq` (sum of squares), so
   `(degNormSq/k!)⁸ ≤ (nullVar f)⁸/(k!)⁸` (`pow_le_pow_left₀`, `div_pow`).
5. Average: `eθ` is linear and monotone (`lev_eθ_sum`, `lev_eθ_mono` of LevMarkov, or unfold `eθ` and use
   `Finset.sum_le_sum`, `Finset.sum_div`); combine with `Finset.sum_le_sum`, `Finset.mul_sum`, `hK0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- A degree part of degree above `k0` vanishes when `DegLe k0 f` (every Walsh coefficient of size `k` is zero). -/
private lemma tf8_degPart_zero_of_gt {k0 : ℕ} {f : (ι → Bool) → ℝ} (hf : DegLe k0 f) {k : ℕ}
    (hk : k0 < k) (y : ι → ℝ) : degPart f k y = 0 := by
  unfold degPart
  refine Finset.sum_eq_zero fun S hS => ?_
  have hcard : S.card = k := (Finset.mem_powersetCard.1 hS).2
  have hw : walsh f S = 0 := by
    by_contra h
    have := hf S h
    omega
  rw [hw, zero_mul]

omit [DecidableEq ι] in
/-- Window reduction: a degree sum over `Icc 1 (card ι)` whose terms vanish outside `Icc 1 k0` equals the
sum over `Icc 1 k0`. -/
private lemma tf8_win_sum (g : ℕ → ℝ) {k0 : ℕ}
    (hg : ∀ j, 1 ≤ j → (k0 < j ∨ Fintype.card ι < j) → g j = 0) :
    ∑ j ∈ Icc 1 (Fintype.card ι), g j = ∑ j ∈ Icc 1 k0, g j := by
  have h1 : ∑ j ∈ Icc 1 (Fintype.card ι), g j
      = ∑ j ∈ Icc 1 (Fintype.card ι) ∪ Icc 1 k0, g j :=
    Finset.sum_subset Finset.subset_union_left fun x hxU hxn => by
      simp only [Finset.mem_union, Finset.mem_Icc] at hxU hxn
      exact hg x (by omega) (Or.inr (by omega))
  have h2 : ∑ j ∈ Icc 1 k0, g j = ∑ j ∈ Icc 1 (Fintype.card ι) ∪ Icc 1 k0, g j :=
    Finset.sum_subset Finset.subset_union_right fun x hxU hxn => by
      simp only [Finset.mem_union, Finset.mem_Icc] at hxU hxn
      exact hg x (by omega) (Or.inl (by omega))
  exact h1.trans h2.symm

/-- The shift is the sum of the degree parts of degree `1, …, k0`. -/
private lemma tf8_shift_eq (μ : Θ → ι → ℝ) {k0 : ℕ} {f : (ι → Bool) → ℝ} (hf : DegLe k0 f) (θ : Θ) :
    shift μ f θ = ∑ k ∈ Icc 1 k0, degPart f k (μ θ) := by
  rw [shift_eq_sum_degPart]
  refine tf8_win_sum (fun j => degPart f j (μ θ)) fun j _ hj => ?_
  rcases hj with h | h
  · exact tf8_degPart_zero_of_gt hf h _
  · exact degPart_eq_zero_of_gt f h _

/-- Power mean (Jensen) over the window: `(∑ a_k)¹⁶ ≤ k0¹⁵ ∑ a_k¹⁶`. -/
private lemma tf8_pow_sum (a : ℕ → ℝ) (k0 : ℕ) :
    (∑ k ∈ Icc 1 k0, a k) ^ 16 ≤ (k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, a k ^ 16 := by
  have h16 : Even (16 : ℕ) := by decide
  have hcard : ((Icc 1 k0).card : ℝ) = (k0 : ℝ) := by simp
  have s1 : |∑ k ∈ Icc 1 k0, a k| ^ 16 = (∑ k ∈ Icc 1 k0, a k) ^ 16 := Even.pow_abs h16 _
  have s2 : (∑ k ∈ Icc 1 k0, |a k|) ^ 16 ≤ ((Icc 1 k0).card : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, |a k| ^ 16 :=
    pow_sum_le_card_mul_sum_pow (fun k _ => abs_nonneg (a k)) 15
  have s3 : |∑ k ∈ Icc 1 k0, a k| ^ 16 ≤ (∑ k ∈ Icc 1 k0, |a k|) ^ 16 :=
    pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 16
  have s4 : ∑ k ∈ Icc 1 k0, |a k| ^ 16 = ∑ k ∈ Icc 1 k0, a k ^ 16 :=
    Finset.sum_congr rfl fun k _ => Even.pow_abs h16 (a k)
  rw [hcard, s4] at s2
  linarith

/-- Per-degree bound: `E_θ (F_k(μ_θ))¹⁶ ≤ Kf k (‖f_k‖²/k!)⁸` from the frame bound at length `8k`. -/
private lemma tf8_degree (μ : Θ → ι → ℝ) {k : ℕ} {K : ℝ} (hK : FrameBound μ (8 * k) K)
    (f : (ι → Bool) → ℝ) :
    eθ (fun θ => degPart f k (μ θ) ^ 16) ≤ K * (degNormSq f k / (k.factorial : ℝ)) ^ 8 := by
  have h := frame_pow μ (q := 8) (j := k) hK (symCoef f k)
  rw [symCoef_normSq] at h
  have hfun : (fun θ => degPart f k (μ θ) ^ 16)
      = fun θ => (∑ w : Fin k → ι, symCoef f k w * ∏ t, μ θ (w t)) ^ (2 * 8) := by
    funext θ
    rw [degPart_eq_symWords]
  rw [hfun]
  exact h

theorem ten_f8_single (μ : Θ → ι → ℝ) {k0 : ℕ} {Kf : ℕ → ℝ}
    (hF : ∀ k ∈ Icc 1 k0, FrameBound μ (8 * k) (Kf k)) (hK0 : ∀ k ∈ Icc 1 k0, 0 ≤ Kf k)
    {f : (ι → Bool) → ℝ} (hf : DegLe k0 f) :
    eθ (fun θ => shift μ f θ ^ 16) ≤
      (k0 : ℝ) ^ 15 * nullVar f ^ 8 * ∑ k ∈ Icc 1 k0, Kf k / (k.factorial : ℝ) ^ 8 := by
  classical
  have hshift : (fun θ => shift μ f θ ^ 16)
      = fun θ => (∑ k ∈ Icc 1 k0, degPart f k (μ θ)) ^ 16 := by
    funext θ
    rw [tf8_shift_eq μ hf θ]
  rw [hshift]
  -- pointwise power mean, then linearity of the average
  have hpm : ∀ θ, (∑ k ∈ Icc 1 k0, degPart f k (μ θ)) ^ 16
      ≤ (k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, degPart f k (μ θ) ^ 16 :=
    fun θ => tf8_pow_sum (fun k => degPart f k (μ θ)) k0
  have hsum : eθ (fun θ => (k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, degPart f k (μ θ) ^ 16)
      = (k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, eθ (fun θ => degPart f k (μ θ) ^ 16) := by
    rw [lev_eθ_smul, lev_eθ_sum]
  -- per-degree bound, with the null variance in place of the degree norms
  have hdeg : ∀ k ∈ Icc 1 k0,
      eθ (fun θ => degPart f k (μ θ) ^ 16) ≤ Kf k * (nullVar f ^ 8 / (k.factorial : ℝ) ^ 8) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    refine (tf8_degree μ (hF k hk) f).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (hK0 k hk)
    rw [← div_pow]
    refine pow_le_pow_left₀ (div_nonneg (degNormSq_nonneg f k) (by positivity)) ?_ 8
    exact div_le_div_of_nonneg_right (degNormSq_le_nullVar f hk1) (by positivity)
  have hmono := lev_eθ_mono (φ := fun θ => (∑ k ∈ Icc 1 k0, degPart f k (μ θ)) ^ 16)
    (ψ := fun θ => (k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, degPart f k (μ θ) ^ 16) hpm
  refine hmono.trans ((le_of_eq hsum).trans ?_)
  calc (k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, eθ (fun θ => degPart f k (μ θ) ^ 16)
      ≤ (k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, Kf k * (nullVar f ^ 8 / (k.factorial : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdeg) (by positivity)
    _ = (k0 : ℝ) ^ 15 * nullVar f ^ 8 * ∑ k ∈ Icc 1 k0, Kf k / (k.factorial : ℝ) ^ 8 := by
        have hs : ∑ k ∈ Icc 1 k0, Kf k * (nullVar f ^ 8 / (k.factorial : ℝ) ^ 8)
            = nullVar f ^ 8 * ∑ k ∈ Icc 1 k0, Kf k / (k.factorial : ℝ) ^ 8 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [hs]
        ring

end GwExponent.Algebra
