-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwTrunc
import GwPaper.YwCircSubst
import GwPaper.YwChirpR
import GwExponent.Algebra.YoMain

/-!
# Yx: a sign test read off digital data, at a REAL label (package)

For a Boolean test `Tst` on `2n` signs, the digital test reading only the sign bits (`rewire`, no gate) has the same
null acceptance, and at every real label `θ` its acceptance at Gaussian amplitude `√(π/2) h` is within
`yoChirpErr2 m h` of the acceptance of `Tst` on independent signs with the chirp means `chirpMeanR m h θ`
(`0 ≤ h ≤ √n/2`). Also: `∑_j chirpMeanR⁶ ≤ h⁶/m⁶` (real labels; Yo has it for lattice labels).

Proof plan.
* `yx_chirpR_sum_six`: each pair `l` has `μ_{l0}² + μ_{l1}² = h²/n` and `μ_{l0}⁶ + μ_{l1}⁶ ≤ (h²/n)³`
  (`c⁶ + s⁶ ≤ (c² + s²)³`, `Real.cos_sq_add_sin_sq`); `Fintype.sum_prod_type`, `Fin.sum_univ_two`, `Finset.sum_const`,
  `Finset.card_fin`; `n · (h²/n)³ = h⁶/n² = h⁶/m⁶` (`m = 0`: empty sum). As in `yo_chirp_sum_six` / `yw_chirpR_sum_four`.
* `yx_rewire_signs`: by `yw_rewire_acc` (`dIdx b e 0 < (b+1) 2n` for `e < 2n`) and `yw_accR_congr` with
  `yw_dBits_signVec`: `accR (Tst.rewire ..) (dBits (digitVec b y)) = accR Tst (bBits (signVec y))` for every `y`.
* `yx_test_sign_null`: `dNull` unfolds to `∫ accR Tst (bBits (signVec y)) d gNull`; `yo_main_gauss_to_sign` (null part)
  with `f = accR Tst ∘ bBits` (`yw_accR_mem`); `boolNull`.
* `yx_test_sign_real`: `dAcc` unfolds to `∫ .. d gShift (chirpMeanR m (√(π/2) h) θ)`; `chirpMeanR m (√(π/2) h) θ j =
  √(π/2) · chirpMeanR m h θ j` (`chirpMeanR`, `ring`); `yo_main_gauss_to_sign` with `μ = chirpMeanR m h θ`
  (`|μ_j| ≤ 1/2`: `yo_chirpR_abs_le_half`); `yoErr2 μ ≤ yoChirpErr2 m h` by `yx_chirpR_sum_six`, monotonicity of
  `Real.exp`, `Real.sqrt` (`Real.exp_le_exp`, `Real.sqrt_le_sqrt`, `div` by `m⁶`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

/-- Acceptance depends only on the data bits below `A.N` (local copy of `yw_accR_congr`). -/
private lemma yx_accR_congr (A : RCirc) (z z' : ℕ → Bool) (h : ∀ i < A.N, z i = z' i) :
    accR A z = accR A z' := by
  have : ∀ ω : ℕ → Bool, joinIn A.N z ω = joinIn A.N z' ω := by
    intro ω
    funext i
    unfold joinIn
    by_cases hi : i < A.N
    · simp [hi, h i hi]
    · simp [hi]
  unfold accR
  simp only [this]

private lemma yx_idx_lt {m b : ℕ} (e : ℕ) (he : e < 2 * m ^ 3) :
    dIdx b e 0 < (b + 1) * (2 * m ^ 3) := by
  unfold dIdx
  rw [add_zero]
  exact Nat.mul_lt_mul_of_pos_left he (Nat.succ_pos b)

private lemma yx_sqrt_sq (m : ℕ) : Real.sqrt ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 3 :=
  Real.sq_sqrt (by positivity)

private lemma yx_cs_six (φ : ℝ) : Real.cos φ ^ 6 + Real.sin φ ^ 6 ≤ 1 := by
  have hc := Real.cos_sq_add_sin_sq φ
  have e : Real.cos φ ^ 6 + Real.sin φ ^ 6 =
      (Real.cos φ ^ 2 + Real.sin φ ^ 2) ^ 3 - 3 * (Real.cos φ ^ 2 * Real.sin φ ^ 2) *
        (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
  rw [e, hc]
  nlinarith [mul_nonneg (sq_nonneg (Real.cos φ)) (sq_nonneg (Real.sin φ))]

theorem yx_chirpR_sum_six (m : ℕ) (h : ℝ) (θ : ℝ × ℝ × ℝ) :
    ∑ j, chirpMeanR m h θ j ^ 6 ≤ h ^ 6 / (m : ℝ) ^ 6 := by
  set A : ℝ := h / Real.sqrt ((m : ℝ) ^ 3) with hA
  have hA0 : 0 ≤ A ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hsplit : ∑ j, chirpMeanR m h θ j ^ 6 =
      ∑ l : Fin (m ^ 3), A ^ 6 * (Real.cos (cphaseR m θ l) ^ 6 + Real.sin (cphaseR m θ l) ^ 6) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fin.sum_univ_two]
    have e0 : chirpMeanR m h θ (l, 0) = A * Real.cos (cphaseR m θ l) := by simp [chirpMeanR, hA]
    have e1 : chirpMeanR m h θ (l, 1) = A * Real.sin (cphaseR m θ l) := by simp [chirpMeanR, hA]
    rw [e0, e1, mul_pow, mul_pow]
    ring
  rw [hsplit]
  refine (Finset.sum_le_sum fun l _ => mul_le_of_le_one_right hA0 (yx_cs_six (cphaseR m θ l))).trans
    (le_of_eq ?_)
  have hq : A ^ 2 = h ^ 2 / (m : ℝ) ^ 3 := by rw [hA, div_pow, yx_sqrt_sq]
  have h6 : A ^ 6 = (h ^ 2 / (m : ℝ) ^ 3) ^ 3 := by rw [← hq]; ring
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, h6]
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp

private lemma yx_rew_pt {m b : ℕ} (Tst : RCirc) (hT : Tst.N = 2 * m ^ 3) (y : CIdx m → ℝ) :
    accR (Tst.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))) (dBits (digitVec b y)) =
      accR Tst (bBits (signVec y)) := by
  have hπ : ∀ i < Tst.N, (fun e => dIdx b e 0) i < (b + 1) * (2 * m ^ 3) := by
    intro i hi
    exact yx_idx_lt i (by rw [← hT]; exact hi)
  rw [(yw_rewire_acc Tst (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3)) hπ _).1]
  apply yx_accR_congr
  intro i hi
  exact yw_dBits_signVec b y i (by rw [← hT]; exact hi)

theorem yx_rewire_signs (m b : ℕ) (Tst : RCirc) (hT : Tst.N = 2 * m ^ 3) (y : CIdx m → ℝ) :
    accR (Tst.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))) (dBits (digitVec b y)) =
      accR Tst (bBits (signVec y)) := by
  exact yx_rew_pt Tst hT y

theorem yx_test_sign_null (m b : ℕ) (Tst : RCirc) (hT : Tst.N = 2 * m ^ 3) :
    dNull m b (Tst.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))) = boolNull (m := m) Tst := by
  unfold dNull boolNull
  simp only [yx_rew_pt (m := m) (b := b) Tst hT]
  exact (yo_main_gauss_to_sign (fun x => accR Tst (bBits x)) (fun x => yw_accR_mem Tst _)).2.2.1

theorem yx_test_sign_real (m b : ℕ) (Tst : RCirc) (hT : Tst.N = 2 * m ^ 3) {h : ℝ} (h0 : 0 ≤ h)
    (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) (θ : ℝ × ℝ × ℝ) :
    |dAcc m b (Real.sqrt (Real.pi / 2) * h) (Tst.rewire (fun e => dIdx b e 0) ((b + 1) * (2 * m ^ 3))) θ -
        expect (prodLaw (chirpMeanR m h θ)) (fun x => accR Tst (bBits x))| ≤ yoChirpErr2 m h := by
  have hc : chirpMeanR m (Real.sqrt (Real.pi / 2) * h) θ =
      fun j => Real.sqrt (Real.pi / 2) * chirpMeanR m h θ j := by
    funext j
    unfold chirpMeanR
    split_ifs <;> ring
  have key := (yo_main_gauss_to_sign (fun x => accR Tst (bBits x)) (fun x => yw_accR_mem Tst _)).2.2.2
    (chirpMeanR m h θ) (fun j => yo_chirpR_abs_le_half m h0 hh θ j)
  unfold dAcc
  rw [hc]
  simp only [yx_rew_pt (m := m) (b := b) Tst hT]
  refine key.trans ?_
  unfold yoErr2 yoChirpErr2
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  have := mul_le_mul_of_nonneg_left (yx_chirpR_sum_six m h θ) (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 108)
  have e : Real.pi ^ 2 / 108 * (h ^ 6 / (m : ℝ) ^ 6) = Real.pi ^ 2 / 108 * h ^ 6 / (m : ℝ) ^ 6 := by ring
  have := Real.exp_le_exp.2 (this.trans e.le)
  linarith

end GwPaper.Yw
