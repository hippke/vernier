-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxRealLabel
import GwPaper.YxGuess
import GwPaper.YxThrStat

/-!
# Yx: power of the digital GW test near a good lattice label (package)

At a real label `labelR θ + δ` (`δ ∈ [0,1)³`): if `Bc` accepts at the lattice label `θ` (sign amplitude `h`) with
probability at least `τ + yoLabelErr h (1/S)` and `T < R τ`, the digital test accepts with probability at least
`1 - R/(4(Rτ - T)²) - yxErr`; at every real label it accepts with probability at least `-yxErr` (trivial lower bound
used for the other labels).

Proof plan.
* `yx_dAcc_lower`: `yx_dAcc_approx` and `yx_combAcc_nonneg` (the `P_k` are expectations of `[0,1]` functions under
  probability vectors: `yw_accR_mem`, `prodLaw ≥ 0` for `|μ| ≤ 1/2`: `yo_chirpR_abs_le_half`, `yo_prodLaw_sum`).
* `yx_lat_power`: `yx_guess_cover` gives the block `g`. For `k` in the block, the label of copy `k` is
  `labelR θ + (δ + guessOff S R k)`, at sup-distance `≤ 1/S` from `labelR θ`, so `yo_main_label_tv` (`h ≤ √n/2` from `hh`:
  `√2 2^q ≥ 1`) and `yo_main_grid_eq` (`chirpMean m h θ = chirpMeanR m h (labelR θ)`) give `P_k ≥ τ`.
  `yx_thr_alt` (`J = S³`, `p = P`, `hp` as above) gives `combAcc ≥ 1 - yxCheb R (Rτ - T)`; subtract `yxErr`
  (`yx_dAcc_approx`, `abs_sub_le_iff`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private theorem yxlp_expect_mem {m : ℕ} (a : CIdx m → ℝ) (ha : ∀ j, |a j| ≤ 1 / 2) (f : (CIdx m → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ expect (prodLaw a) f ∧ expect (prodLaw a) f ≤ 1 := by
  have hpos : ∀ x, 0 < prodLaw a x := fun x =>
    yo_prodLaw_pos a (fun j => lt_of_le_of_lt (ha j) (by norm_num)) x
  unfold expect
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hpos x).le (hf x).1
  · calc ∑ x, prodLaw a x * f x ≤ ∑ x, prodLaw a x :=
          Finset.sum_le_sum fun x _ => by nlinarith [hpos x, (hf x).2]
      _ = 1 := yo_prodLaw_sum a

private theorem yxlp_h_le {m q : ℕ} {h : ℝ} (h0 : 0 ≤ h)
    (hh : Real.sqrt 2 * 2 ^ q * h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 * 2 ^ q := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    nlinarith
  nlinarith

private theorem yxlp_p_mem (m q S R : ℕ) (Bc : RCirc) {h : ℝ} (h0 : 0 ≤ h)
    (hh : Real.sqrt 2 * 2 ^ q * h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) (θ : ℝ × ℝ × ℝ) (k : Fin (S ^ 3 * R)) :
    0 ≤ expect (prodLaw (chirpMeanR m h (θ + guessOff S R k))) (fun w => accR Bc (bBits w)) ∧
      expect (prodLaw (chirpMeanR m h (θ + guessOff S R k))) (fun w => accR Bc (bBits w)) ≤ 1 :=
  yxlp_expect_mem _ (fun j => yo_chirpR_abs_le_half m h0 (yxlp_h_le h0 hh) _ j) _ (fun w => yw_accR_mem Bc _)

theorem yx_dAcc_lower (m b q S R T r : ℕ) (hm : 1 ≤ m) (hK : S ^ 3 * R ≤ 2 ^ q) (Bc : RCirc)
    (hB : Bc.N = 2 * m ^ 3) {h : ℝ} (h0 : 0 ≤ h) (hh : Real.sqrt 2 * 2 ^ q * h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (θ : ℝ × ℝ × ℝ) :
    -yxErr m q S R r h ≤ dAcc m b (Real.sqrt Real.pi * 2 ^ q * h) (yxTest m b q S R T r Bc) θ := by
  have h1 := yx_dAcc_approx m b q S R T r hm hK Bc hB h0 hh θ
  have h2 := yx_combAcc_nonneg (K := S ^ 3 * R) (thrOr (S ^ 3) R T)
    (fun k => expect (prodLaw (chirpMeanR m h (θ + guessOff S R k))) (fun w => accR Bc (bBits w)))
    (yxlp_p_mem m q S R Bc h0 hh θ)
  have := (abs_sub_le_iff.mp h1).2
  linarith

theorem yx_lat_power (m b q S R T r : ℕ) (hm : 1 ≤ m) (hS : 1 ≤ S) (hK : S ^ 3 * R ≤ 2 ^ q) (Bc : RCirc)
    (hB : Bc.N = 2 * m ^ 3) {h : ℝ} (h0 : 0 ≤ h) (hh : Real.sqrt 2 * 2 ^ q * h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (θ : Label m) (δ : ℝ × ℝ × ℝ) (hδ : δ ∈ cell) {τ : ℝ}
    (hτ : τ ≤ expect (prodLaw (chirpMean m h θ)) (fun w => accR Bc (bBits w)) - yoLabelErr h (1 / (S : ℝ)))
    (hT : (T : ℝ) < R * τ) :
    1 - yxCheb R (R * τ - T) - yxErr m q S R r h ≤
      dAcc m b (Real.sqrt Real.pi * 2 ^ q * h) (yxTest m b q S R T r Bc) (labelR θ + δ) := by
  have hh' := yxlp_h_le h0 hh
  have h1 := yx_dAcc_approx m b q S R T r hm hK Bc hB h0 hh (labelR θ + δ)
  obtain ⟨g, hg, hcov⟩ := yx_guess_cover S R hS δ hδ
  have hthr := yx_thr_alt (S ^ 3) R T
    (fun k => expect (prodLaw (chirpMeanR m h (labelR θ + δ + guessOff S R k))) (fun w => accR Bc (bBits w)))
    (yxlp_p_mem m q S R Bc h0 hh (labelR θ + δ)) g hg (τ := τ) ?_ hT
  · have := (abs_sub_le_iff.mp h1).2
    linarith
  · intro k hk
    have hn : ‖(labelR θ) - (labelR θ + δ + guessOff S R k)‖ ≤ 1 / (S : ℝ) := by
      have : labelR θ - (labelR θ + δ + guessOff S R k) = -(δ + guessOff S R k) := by abel
      rw [this, norm_neg]
      exact hcov k hk
    have htv := yo_main_label_tv m h0 hh' (labelR θ) (labelR θ + δ + guessOff S R k) hn
      (fun w => accR Bc (bBits w)) (fun w => yw_accR_mem Bc _)
    rw [← yo_main_grid_eq] at htv
    have := (abs_le.mp htv).1
    linarith

end GwPaper.Yw
