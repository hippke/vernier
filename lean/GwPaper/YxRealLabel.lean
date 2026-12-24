-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxSignReal
import GwPaper.YxPipeAlt
import GwPaper.YxPipeNull

/-!
# Yx: the digital GW test at a real label, and its null acceptance (package)

With copy amplitude `h` (record sign amplitude `hS = √2 2^q h`, Gaussian amplitude `hG = √π 2^q h`, condition
`hS ≤ √n/2`): (1) `dNull (yxTest ..) = combAcc thrOr (const boolNull Bc)` EXACTLY; (2) at every real label `θ`,
`dAcc (yxTest ..) θ` is within `yxErr m q S R r h` of `combAcc thrOr (k ↦ P_k)`, `P_k` = acceptance of `Bc` on
independent signs with means `chirpMeanR m h (θ + guessOff S R k)` (the label shifted by the guess of copy `k`).

Proof plan.
* `yx_test_null`: `yx_test_sign_null` (`(yxPipe ..).N = 2n`: `yx_pipe_size`) and `yx_pipe_null`.
* `yx_dAcc_approx`: `√(π/2) · hS = √π 2^q h` (`Real.sqrt_mul_self`-type: `√(π/2) √2 = √π`, `Real.sqrt_mul`,
  `Real.sqrt_div`); `yx_test_sign_real` with `h := hS` (first error `yoChirpErr2 m hS`); `yx_pipe_alt` with
  `a = chirpMeanR m hS θ` (`|a| ≤ 1/2`: `yo_chirpR_abs_le_half`). Identify the means: `a j / 2^q = chirpMeanR m (√2 h) θ j`
  (`chirpMeanR`, `field_simp`) and `rotMeanIdeal m δ 1 (chirpMeanR m (√2 h) θ) = chirpMeanR m (1 · √2 h/√2) (θ + δ)`
  (`yw_rotMean_chirp`) `= chirpMeanR m h (θ + δ)`. Errors: `∑ a⁴ ≤ hS⁴/n` (`yw_chirpR_sum_four`) gives `≤ yxThinErr m q hS`
  (`Finset.sum_div`, `Real.exp_le_exp`, `Real.sqrt_le_sqrt`); `∑ (a/2^q)² ≤ 2h²` (`yw_chirpR_sum_sq`) and the pair sum
  `≤ (√2h)⁴/n` (`yw_chirpR_pairs`) give `≤ ywChirpErrRot m (√2 h) r` (unfold; monotone). Combine with `abs_sub_le`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

theorem yx_test_null (m b q S R T r : ℕ) (hm : 1 ≤ m) (hK : S ^ 3 * R ≤ 2 ^ q) (Bc : RCirc)
    (hB : Bc.N = 2 * m ^ 3) :
    dNull m b (yxTest m b q S R T r Bc) = combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T) (fun _ => boolNull (m := m) Bc) := by
  have h1 := yx_test_sign_null m b (yxPipe m q S R T r Bc) (yx_pipe_size m q S R T r Bc).1
  have h2 := yx_pipe_null m q S R T r hm hK Bc hB
  unfold yxTest
  rw [h1]
  exact h2

theorem yx_dAcc_approx (m b q S R T r : ℕ) (hm : 1 ≤ m) (hK : S ^ 3 * R ≤ 2 ^ q) (Bc : RCirc)
    (hB : Bc.N = 2 * m ^ 3) {h : ℝ} (h0 : 0 ≤ h) (hh : Real.sqrt 2 * 2 ^ q * h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (θ : ℝ × ℝ × ℝ) :
    |dAcc m b (Real.sqrt Real.pi * 2 ^ q * h) (yxTest m b q S R T r Bc) θ -
        combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T)
          (fun k => expect (prodLaw (chirpMeanR m h (θ + guessOff S R k))) (fun w => accR Bc (bBits w)))| ≤
      yxErr m q S R r h := by
  set hS : ℝ := Real.sqrt 2 * 2 ^ q * h with hSdef
  have hS0 : 0 ≤ hS := by positivity
  have hG : Real.sqrt Real.pi * 2 ^ q * h = Real.sqrt (Real.pi / 2) * hS := by
    rw [hSdef, Real.sqrt_div (by positivity : (0 : ℝ) ≤ Real.pi)]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  have hN := (yx_pipe_size m q S R T r Bc).1
  have e1 := yx_test_sign_real m b (yxPipe m q S R T r Bc) hN hS0 hh θ
  have ha : ∀ j, |chirpMeanR m hS θ j| ≤ 1 / 2 := fun j => yo_chirpR_abs_le_half m hS0 hh θ j
  have e2 := yx_pipe_alt m q S R T r hm hK Bc hB (chirpMeanR m hS θ) ha
  have hdiv : (fun j => chirpMeanR m hS θ j / 2 ^ q) = chirpMeanR m (Real.sqrt 2 * h) θ := by
    funext j
    have : hS = 2 ^ q * (Real.sqrt 2 * h) := by rw [hSdef]; ring
    rw [this, ← yw_chirpR_scale m (L := 2 ^ q) (by positivity) (2 ^ q * (Real.sqrt 2 * h)) θ j]
    field_simp
  have hrot : ∀ k : Fin (S ^ 3 * R), rotMeanIdeal m (guessOff S R k) 1 (fun j => chirpMeanR m hS θ j / 2 ^ q) =
      chirpMeanR m h (θ + guessOff S R k) := by
    intro k
    rw [hdiv, yw_rotMean_chirp]
    congr 1
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  simp only [hrot] at e2
  have eT : 1 / 2 * Real.sqrt (Real.exp (2 * ∑ j, chirpMeanR m hS θ j ^ 4 / 4 ^ q) - 1) ≤ yxThinErr m q hS := by
    unfold yxThinErr
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    have h4 := yw_chirpR_sum_four m hS θ
    have : 2 * ∑ j, chirpMeanR m hS θ j ^ 4 / 4 ^ q ≤ 2 * hS ^ 4 / ((m : ℝ) ^ 3 * 4 ^ q) := by
      rw [← Finset.sum_div, mul_div_assoc, ← div_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 (by positivity)) (by norm_num)
    have := Real.exp_le_exp.2 this
    linarith
  have eR : 1 / 2 * Real.sqrt (Real.exp (64 / 4 ^ r * ∑ j, (chirpMeanR m hS θ j / 2 ^ q) ^ 2 +
          4 * ∑ l : Fin (m ^ 3), ((chirpMeanR m hS θ (l, 0) / 2 ^ q) ^ 2 + (chirpMeanR m hS θ (l, 1) / 2 ^ q) ^ 2) ^ 2) - 1)
      ≤ ywChirpErrRot m (Real.sqrt 2 * h) r := by
    have hd : ∀ j, chirpMeanR m hS θ j / 2 ^ q = chirpMeanR m (Real.sqrt 2 * h) θ j := fun j => by
      rw [← hdiv]
    simp only [hd]
    unfold ywChirpErrRot
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    have s2 := yw_chirpR_sum_sq m (Real.sqrt 2 * h) θ
    have p4 := yw_chirpR_pairs m (Real.sqrt 2 * h) θ
    have : 64 / 4 ^ r * ∑ j, chirpMeanR m (Real.sqrt 2 * h) θ j ^ 2 +
        4 * ∑ l : Fin (m ^ 3), (chirpMeanR m (Real.sqrt 2 * h) θ (l, 0) ^ 2 + chirpMeanR m (Real.sqrt 2 * h) θ (l, 1) ^ 2) ^ 2
        ≤ 64 / 4 ^ r * (Real.sqrt 2 * h) ^ 2 + 4 * (Real.sqrt 2 * h) ^ 4 / (m : ℝ) ^ 3 := by
      have a1 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 64 / 4 ^ r)
      have a2 := mul_le_mul_of_nonneg_left p4 (by norm_num : (0 : ℝ) ≤ 4)
      have e : 4 * ((Real.sqrt 2 * h) ^ 4 / (m : ℝ) ^ 3) = 4 * (Real.sqrt 2 * h) ^ 4 / (m : ℝ) ^ 3 := by ring
      linarith
    have := Real.exp_le_exp.2 this
    linarith
  have e3 : yxErr m q S R r h = yoChirpErr2 m hS + yxThinErr m q hS +
      ((S ^ 3 * R : ℕ) : ℝ) * ywChirpErrRot m (Real.sqrt 2 * h) r := rfl
  rw [hG]
  have e1' : |dAcc m b (Real.sqrt (Real.pi / 2) * hS) (yxTest m b q S R T r Bc) θ -
      expect (prodLaw (chirpMeanR m hS θ)) (fun x => accR (yxPipe m q S R T r Bc) (bBits x))| ≤ yoChirpErr2 m hS := e1
  have key := abs_sub_le (dAcc m b (Real.sqrt (Real.pi / 2) * hS) (yxTest m b q S R T r Bc) θ)
    (expect (prodLaw (chirpMeanR m hS θ)) (fun x => accR (yxPipe m q S R T r Bc) (bBits x)))
    (combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T)
          (fun k => expect (prodLaw (chirpMeanR m h (θ + guessOff S R k))) (fun w => accR Bc (bBits w))))
  have hKnn : (0 : ℝ) ≤ ((S ^ 3 * R : ℕ) : ℝ) := by positivity
  have eR' := mul_le_mul_of_nonneg_left eR hKnn
  rw [e3]
  refine key.trans ?_
  have e2' := e2
  nlinarith [e1', e2', eT, eR']

end GwPaper.Yw
