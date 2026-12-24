-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwRotLaw
import GwPaper.YwRotPair
import GwPaper.YwFinProd

/-!
# Yw: statistical accuracy of the sign rotation (package)

Null: the rotated fair signs are fair (`yw_rot_null`, exact). Alternative: for means `|aⱼ| ≤ 1/2`,
`0 ≤ ρ₀ ≤ 1`, the rotated signs are within `½√(exp(64·4^{-r} ∑ a² + 4 ∑_l (a_{l0}² + a_{l1}²)²) - 1)` of the product
sign law with the ideal rotated means `rotMeanIdeal m δ ρ₀ a`, for every test with values in `[0,1]`.

Proof plan. `yw_rotAvg_law`; reindex `CIdx m → Bool` as `Fin (m³) → Bool × Bool` (`Equiv.curry`-type, as in
YwRotLaw) so that `prodLaw (rotMeanIdeal ..)` becomes the product over pairs of the pair product laws
(`prodLaw`, `Fintype.prod_prod_type`, `Fin 2` cases `rotMeanIdeal` at `(l,0)`, `(l,1)`). Null: `yw_qRot_null` and
`nullLaw x = ∏_l 1/4`. TV: `yw_prod_test_le` (ι = `Fin (m³)`, α = `Bool × Bool`; positivity of the ideal pair law
from `|mⱼ| ≤ 1/2`; `yw_qRot_nonneg`, `yw_qRot_sum`) and `yw_qRot_chi` summed over `l`
(`∑_l (a_{l0}² + a_{l1}²) = ∑ⱼ aⱼ²`, `Fintype.sum_prod_type`); `Real.exp_le_exp`, `Real.sqrt_le_sqrt`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

/-- Reindexing of the sign vectors as a vector of pairs. -/
private def ywrt_e (m : ℕ) : (CIdx m → Bool) ≃ (Fin (m ^ 3) → Bool × Bool) :=
  { toFun := fun x l => (x (l, 0), x (l, 1))
    invFun := fun y j => if j.2 = 0 then (y j.1).1 else (y j.1).2
    left_inv := by
      intro x; funext ⟨l, c⟩; fin_cases c <;> simp
    right_inv := by
      intro y; funext l; ext <;> simp }

private lemma ywrt_prodLaw (m : ℕ) (a : CIdx m → ℝ) (x : CIdx m → Bool) :
    prodLaw a x = ∏ l : Fin (m ^ 3),
      ((1 + a (l, 0) * sgn (ywrt_e m x l).1) / 2 * ((1 + a (l, 1) * sgn (ywrt_e m x l).2) / 2)) := by
  unfold prodLaw
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun l _ => ?_)
  simp [Fin.prod_univ_two, ywrt_e]
  ring

theorem yw_rot_null (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) (f : (CIdx m → Bool) → ℝ) :
    expect nullLaw (rotAvg m δ ρ₀ r f) = expect nullLaw f := by
  have h := yw_rotAvg_law m δ ρ₀ r (fun _ => 0) f
  have hn : (nullLaw : (CIdx m → Bool) → ℝ) = prodLaw (fun _ : CIdx m => (0 : ℝ)) := rfl
  rw [hn, h]
  have hq : ∀ (l : Fin (m ^ 3)) (v : Bool × Bool),
      qRot (rotTauP m δ r l) (rotTauK m δ ρ₀ r l) r (negB (Real.cos (cphaseR m δ l)))
        (negB (Real.sin (cphaseR m δ l))) 0 0 v = 1 / 4 := fun l v => yw_qRot_null _ _ _ _ _ v
  have h2 : ∀ x : CIdx m → Bool, prodLaw (fun _ : CIdx m => (0 : ℝ)) x = (1 / 4 : ℝ) ^ (m ^ 3) := by
    intro x
    rw [ywrt_prodLaw]
    simp only [zero_mul, add_zero]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  unfold expect
  simp_rw [h2, hq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  ring

private lemma ywrt_sum_sq (m : ℕ) (a : CIdx m → ℝ) :
    ∑ j, a j ^ 2 = ∑ l : Fin (m ^ 3), (a (l, 0) ^ 2 + a (l, 1) ^ 2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp [Fin.sum_univ_two]

theorem yw_rot_tv (m : ℕ) (δ : ℝ × ℝ × ℝ) {ρ₀ : ℝ} (hρ0 : 0 ≤ ρ₀) (hρ1 : ρ₀ ≤ 1) (r : ℕ) (a : CIdx m → ℝ)
    (ha : ∀ j, |a j| ≤ 1 / 2) (f : (CIdx m → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |expect (prodLaw a) (rotAvg m δ ρ₀ r f) - expect (prodLaw (rotMeanIdeal m δ ρ₀ a)) f| ≤
      1 / 2 * Real.sqrt (Real.exp (64 / 4 ^ r * ∑ j, a j ^ 2 +
        4 * ∑ l : Fin (m ^ 3), (a (l, 0) ^ 2 + a (l, 1) ^ 2) ^ 2) - 1) := by
  classical
  set mI := rotMeanIdeal m δ ρ₀ a with hmI
  -- bound on ideal means
  have hmb : ∀ j, |mI j| ≤ 1 / 2 := by
    intro j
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
    have hr : (ρ₀ / Real.sqrt 2) ^ 2 ≤ 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    have hr0 : 0 ≤ (ρ₀ / Real.sqrt 2) ^ 2 := sq_nonneg _
    have hsq : (if c = 0 then cc * a (l, 0) - ss * a (l, 1) else ss * a (l, 0) + cc * a (l, 1)) ^ 2
        ≤ 1 / 2 := by
      have e1 : (cc * a (l, 0) - ss * a (l, 1)) ^ 2 + (ss * a (l, 0) + cc * a (l, 1)) ^ 2
          = (ss ^ 2 + cc ^ 2) * (a (l, 0) ^ 2 + a (l, 1) ^ 2) := by ring
      rw [hcs, one_mul] at e1
      split_ifs <;> nlinarith [sq_nonneg (cc * a (l, 0) - ss * a (l, 1)), sq_nonneg (ss * a (l, 0) + cc * a (l, 1))]
    have hm2 : mI (l, c) ^ 2 ≤ (1 / 2) ^ 2 := by
      simp only [hmI, rotMeanIdeal]
      rw [mul_pow]
      have := mul_le_mul hr hsq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith [this]
    exact abs_le_of_sq_le_sq hm2 (by norm_num)
  have hmI0 : ∀ l : Fin (m ^ 3), mI (l, 0) =
      ρ₀ / Real.sqrt 2 * (Real.cos (cphaseR m δ l) * a (l, 0) - Real.sin (cphaseR m δ l) * a (l, 1)) := by
    intro l; simp [hmI, rotMeanIdeal]
  have hmI1 : ∀ l : Fin (m ^ 3), mI (l, 1) =
      ρ₀ / Real.sqrt 2 * (Real.sin (cphaseR m δ l) * a (l, 0) + Real.cos (cphaseR m δ l) * a (l, 1)) := by
    intro l; simp [hmI, rotMeanIdeal]
  -- pair laws
  let p : Fin (m ^ 3) → Bool × Bool → ℝ := fun l v =>
    qRot (rotTauP m δ r l) (rotTauK m δ ρ₀ r l) r (negB (Real.cos (cphaseR m δ l)))
      (negB (Real.sin (cphaseR m δ l))) (a (l, 0)) (a (l, 1)) v
  let q : Fin (m ^ 3) → Bool × Bool → ℝ := fun l v =>
    (1 + mI (l, 0) * sgn v.1) / 2 * ((1 + mI (l, 1) * sgn v.2) / 2)
  have hq : ∀ l v, 0 < q l v := by
    intro l v
    have g : ∀ (x : ℝ) (b : Bool), |x| ≤ 1 / 2 → 0 < (1 + x * sgn b) / 2 := by
      intro x b hx
      have := abs_le.mp hx
      cases b <;> simp [sgn] <;> linarith
    exact mul_pos (g _ _ (hmb _)) (g _ _ (hmb _))
  have hp0 : ∀ l v, 0 ≤ p l v := fun l v =>
    yw_qRot_nonneg _ _ _ _ _ (by linarith [ha (l, 0)]) (by linarith [ha (l, 1)]) v
  have hp1 : ∀ l, ∑ v, p l v = 1 := fun l => yw_qRot_sum _ _ _ _ _ _ _
  have hq1 : ∀ l, ∑ v, q l v = 1 := by
    intro l
    simp [q, Fintype.sum_prod_type, sgn]
    ring
  let f' : (Fin (m ^ 3) → Bool × Bool) → ℝ := fun y => f ((ywrt_e m).symm y)
  have hT := yw_prod_test_le p q hq hp0 hp1 hq1 f' (fun y => hf _)
  -- identify the two expectations
  have hE1 : expect (prodLaw a) (rotAvg m δ ρ₀ r f) = ∑ x, (∏ l, p l (x l)) * f' x := by
    rw [yw_rotAvg_law]
    show ∑ v, f v * ∏ l, p l ((ywrt_e m) v l) = _
    rw [← Equiv.sum_comp (ywrt_e m).symm (fun v => f v * ∏ l, p l ((ywrt_e m) v l))]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [f']
    have : ywrt_e m ((ywrt_e m).symm y) = y := Equiv.apply_symm_apply _ _
    rw [this, mul_comm]
  have hE2 : expect (prodLaw mI) f = ∑ x, (∏ l, q l (x l)) * f' x := by
    unfold expect
    rw [← Equiv.sum_comp (ywrt_e m).symm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [f']
    have : ywrt_e m ((ywrt_e m).symm y) = y := Equiv.apply_symm_apply _ _
    rw [ywrt_prodLaw, this]
  rw [hE1, hE2]
  refine le_trans hT ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  have hchi : ∀ l : Fin (m ^ 3), ∑ v, p l v ^ 2 / q l v - 1 ≤
      64 / 4 ^ r * (a (l, 0) ^ 2 + a (l, 1) ^ 2) + 4 * (a (l, 0) ^ 2 + a (l, 1) ^ 2) ^ 2 := by
    intro l
    have := yw_qRot_chi m δ hρ0 hρ1 r l (ha (l, 0)) (ha (l, 1))
    simp only [p, q, hmI0, hmI1]
    exact this
  have hs : ∑ l : Fin (m ^ 3), (∑ v, p l v ^ 2 / q l v - 1) ≤
      64 / 4 ^ r * ∑ j, a j ^ 2 + 4 * ∑ l : Fin (m ^ 3), (a (l, 0) ^ 2 + a (l, 1) ^ 2) ^ 2 := by
    calc ∑ l : Fin (m ^ 3), (∑ v, p l v ^ 2 / q l v - 1)
        ≤ ∑ l : Fin (m ^ 3), (64 / 4 ^ r * (a (l, 0) ^ 2 + a (l, 1) ^ 2) +
            4 * (a (l, 0) ^ 2 + a (l, 1) ^ 2) ^ 2) := Finset.sum_le_sum (fun l _ => hchi l)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ywrt_sum_sq]
  linarith [Real.exp_le_exp.mpr hs]

end GwPaper.Yw
