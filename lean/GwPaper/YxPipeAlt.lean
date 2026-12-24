-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxPipeAcc
import GwPaper.YxThinLaw
import GwPaper.YxThinChi
import GwPaper.YxCombLip
import GwPaper.YwRotTV
import GwExponent.Algebra.CellSplit

/-!
# Yx: the pipeline on signs with means `a` versus independent ideal copies (package)

For sign means `|a_j| ≤ 1/2` the pipeline accepts within
`½√(exp(2∑a⁴/4^q) - 1) + K · ½√(exp(64·4^{-r} ∑(a/2^q)² + 4 ∑_l ((a_{l0}/2^q)² + (a_{l1}/2^q)²)²) - 1)` of the
threshold-OR on INDEPENDENT copy decisions with the acceptance probabilities of `Bc` on the ideal rotated copy means
`rotMeanIdeal m (guessOff S R k) 1 (a / 2^q)`.

Proof plan. `yx_pipe_acc`; `yx_thinAvg_law`: the acceptance is `∑_v thinLaw a v · G v` with
`G v = combAcc thrOr (k ↦ ψ_k (v k))`, `ψ_k = rotAvg m (guessOff S R k) 1 r (accR Bc ∘ bBits)`;
`ψ_k ∈ [0,1]` (`ψ_k w = accR (rotCopy ..) (bBits w)` by `yw_rot_acc`, then `yw_accR_mem`), so `G ∈ [0,1]`
(`yx_combAcc_nonneg`, `yx_combAcc_le_one`). Step 1 (thinning): `yx_thin_tv` replaces `thinLaw a` by
`copyLaw (k ↦ a/2^q)` with the first error. Step 2: `yx_combAcc_expect` (`Q k = prodLaw (a/2^q)`, `yo_prodLaw_sum`)
gives `combAcc thrOr (k ↦ expect (prodLaw (a/2^q)) ψ_k)`. Step 3: `yx_combAcc_lip` against
`p'_k = expect (prodLaw (rotMeanIdeal ..)) (accR Bc ∘ bBits)` (both in `[0,1]`: expectations of `[0,1]` functions under
probability vectors; `prodLaw` nonnegative for means `≤ 1` in absolute value: `|a/2^q| ≤ 1/2`, and
`|rotMeanIdeal| ≤ 1` from `ρ₀ = 1`, `|cos|,|sin| ≤ 1`, `(|a₀| + |a₁|)/√2 ≤ 1/√2`), each `|p_k - p'_k|` bounded by
`yw_rot_tv` (`ρ₀ = 1`, means `a/2^q` with `|a/2^q| ≤ 1/2`); `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`;
`abs_sub_le` to chain.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private theorem yxpa_expect_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (P f : (ι → Bool) → ℝ) (hP : ∀ x, 0 ≤ P x)
    (hs : ∑ x, P x = 1) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ expect P f ∧ expect P f ≤ 1 := by
  unfold expect
  constructor
  · exact Finset.sum_nonneg (fun x _ => mul_nonneg (hP x) (hf x).1)
  · calc ∑ x, P x * f x ≤ ∑ x, P x := Finset.sum_le_sum (fun x _ => mul_le_of_le_one_right (hP x) (hf x).2)
      _ = 1 := hs

private theorem yxpa_ideal_abs (m : ℕ) (δ : ℝ × ℝ × ℝ) (a : CIdx m → ℝ) (ha : ∀ j, |a j| ≤ 1 / 2) (j : CIdx m) :
    |rotMeanIdeal m δ 1 a j| ≤ 1 := by
  obtain ⟨l, c⟩ := j
  have h0 := ha (l, 0)
  have h1 := ha (l, 1)
  have hcs := Real.sin_sq_add_cos_sq (cphaseR m δ l)
  set cc := Real.cos (cphaseR m δ l)
  set ss := Real.sin (cphaseR m δ l)
  have ha0 : a (l, 0) ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
    nlinarith [sq_abs (a (l, 0))]
  have ha1 : a (l, 1) ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    nlinarith [sq_abs (a (l, 1))]
  have hr : (1 / Real.sqrt 2) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsq : (if c = 0 then cc * a (l, 0) - ss * a (l, 1) else ss * a (l, 0) + cc * a (l, 1)) ^ 2
      ≤ 1 / 2 := by
    have e1 : (cc * a (l, 0) - ss * a (l, 1)) ^ 2 + (ss * a (l, 0) + cc * a (l, 1)) ^ 2
        = (ss ^ 2 + cc ^ 2) * (a (l, 0) ^ 2 + a (l, 1) ^ 2) := by ring
    rw [hcs, one_mul] at e1
    split_ifs <;> nlinarith [sq_nonneg (cc * a (l, 0) - ss * a (l, 1)), sq_nonneg (ss * a (l, 0) + cc * a (l, 1))]
  have hm2 : rotMeanIdeal m δ 1 a (l, c) ^ 2 ≤ 1 ^ 2 := by
    simp only [rotMeanIdeal]
    rw [mul_pow]
    have := mul_le_mul hr hsq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith [this]
  exact abs_le_of_sq_le_sq hm2 (by norm_num)

theorem yx_pipe_alt (m q S R T r : ℕ) (hm : 1 ≤ m) (hK : S ^ 3 * R ≤ 2 ^ q) (Bc : RCirc) (hB : Bc.N = 2 * m ^ 3)
    (a : CIdx m → ℝ) (ha : ∀ j, |a j| ≤ 1 / 2) :
    |expect (prodLaw a) (fun x => accR (yxPipe m q S R T r Bc) (bBits x)) -
        combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T) (fun k => expect (prodLaw (rotMeanIdeal m (guessOff S R k) 1
          (fun j => a j / 2 ^ q))) (fun w => accR Bc (bBits w)))| ≤
      1 / 2 * Real.sqrt (Real.exp (2 * ∑ j, a j ^ 4 / 4 ^ q) - 1) +
        ((S ^ 3 * R : ℕ) : ℝ) * (1 / 2 * Real.sqrt (Real.exp (64 / 4 ^ r * ∑ j, (a j / 2 ^ q) ^ 2 +
          4 * ∑ l : Fin (m ^ 3), ((a (l, 0) / 2 ^ q) ^ 2 + (a (l, 1) / 2 ^ q) ^ 2) ^ 2) - 1)) := by
  classical
  set K := S ^ 3 * R with hKdef
  set ψ : Fin K → (CIdx m → Bool) → ℝ := fun k => rotAvg m (guessOff S R k) 1 r (fun w => accR Bc (bBits w)) with hψ
  set G : (Fin K → CIdx m → Bool) → ℝ := fun v => combAcc (K := K) (thrOr (S ^ 3) R T) (fun k => ψ k (v k)) with hG
  have hψ01 : ∀ k w, 0 ≤ ψ k w ∧ ψ k w ≤ 1 := by
    intro k w
    have e : ψ k w = accR (rotCopy m Bc S R r k) (bBits w) := by
      unfold rotCopy
      exact (yw_rot_acc m (guessOff S R k) 1 r hm Bc hB w).symm
    rw [e]
    exact yw_accR_mem _ _
  have hG01 : ∀ v, 0 ≤ G v ∧ G v ≤ 1 := fun v =>
    ⟨yx_combAcc_nonneg _ _ (fun k => hψ01 k (v k)), yx_combAcc_le_one _ _ (fun k => hψ01 k (v k))⟩
  have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have ha' : ∀ j, |a j / 2 ^ q| ≤ 1 / 2 := by
    intro j
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q), div_le_iff₀ (by positivity)]
    nlinarith [ha j, abs_nonneg (a j)]
  have hLHS : expect (prodLaw a) (fun x => accR (yxPipe m q S R T r Bc) (bBits x)) = ∑ v, thinLaw m q K a v * G v := by
    have hfun : (fun x => accR (yxPipe m q S R T r Bc) (bBits x)) = thinAvg m q K G := by
      funext x
      exact yx_pipe_acc m q S R T r hm hK Bc hB x
    rw [hfun]
    exact yx_thinAvg_law m q K hK a G
  have hstep1 := yx_thin_tv m q K hK a ha G hG01
  have hstep2 : ∑ v, copyLaw (fun (_ : Fin K) j => a j / 2 ^ q) v * G v =
      combAcc (K := K) (thrOr (S ^ 3) R T) (fun k => expect (prodLaw (fun j => a j / 2 ^ q)) (ψ k)) := by
    have := yx_combAcc_expect (K := K) (X := CIdx m → Bool) (thrOr (S ^ 3) R T)
      (fun _ => prodLaw (fun j => a j / 2 ^ q)) (fun _ => yo_prodLaw_sum _) ψ
    exact this
  set p : Fin K → ℝ := fun k => expect (prodLaw (fun j => a j / 2 ^ q)) (ψ k) with hp
  set p' : Fin K → ℝ := fun k => expect (prodLaw (rotMeanIdeal m (guessOff S R k) 1 (fun j => a j / 2 ^ q)))
    (fun w => accR Bc (bBits w)) with hp'
  have hp01 : ∀ k, 0 ≤ p k ∧ p k ≤ 1 := fun k =>
    yxpa_expect_mem _ _ (fun x => cell_prodLaw_nonneg _ (fun j => (ha' j).trans (by norm_num)) x)
      (yo_prodLaw_sum _) (hψ01 k)
  have hp'01 : ∀ k, 0 ≤ p' k ∧ p' k ≤ 1 := fun k =>
    yxpa_expect_mem _ _ (fun x => cell_prodLaw_nonneg _ (yxpa_ideal_abs m _ _ ha') x)
      (yo_prodLaw_sum _) (fun w => yw_accR_mem _ _)
  set E : ℝ := 1 / 2 * Real.sqrt (Real.exp (64 / 4 ^ r * ∑ j, (a j / 2 ^ q) ^ 2 +
          4 * ∑ l : Fin (m ^ 3), ((a (l, 0) / 2 ^ q) ^ 2 + (a (l, 1) / 2 ^ q) ^ 2) ^ 2) - 1) with hE
  have hk : ∀ k, |p k - p' k| ≤ E := by
    intro k
    exact yw_rot_tv m (guessOff S R k) (by norm_num) le_rfl r (fun j => a j / 2 ^ q) ha'
      (fun w => accR Bc (bBits w)) (fun w => yw_accR_mem _ _)
  have hstep3 : |combAcc (K := K) (thrOr (S ^ 3) R T) p - combAcc (K := K) (thrOr (S ^ 3) R T) p'| ≤ (K : ℝ) * E := by
    refine (yx_combAcc_lip _ p p' hp01 hp'01).trans ?_
    calc ∑ k, |p k - p' k| ≤ ∑ _k : Fin K, E := Finset.sum_le_sum (fun k _ => hk k)
      _ = (K : ℝ) * E := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hLHS]
  have h1 : |∑ v, thinLaw m q K a v * G v - combAcc (K := K) (thrOr (S ^ 3) R T) p| ≤
      1 / 2 * Real.sqrt (Real.exp (2 * ∑ j, a j ^ 4 / 4 ^ q) - 1) := by
    rw [← hstep2]; exact hstep1
  calc |∑ v, thinLaw m q K a v * G v - combAcc (K := K) (thrOr (S ^ 3) R T) p'|
      = |(∑ v, thinLaw m q K a v * G v - combAcc (K := K) (thrOr (S ^ 3) R T) p) +
          (combAcc (K := K) (thrOr (S ^ 3) R T) p - combAcc (K := K) (thrOr (S ^ 3) R T) p')| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 hstep3)

end GwPaper.Yw
